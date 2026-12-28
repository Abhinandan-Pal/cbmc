// Author: Diffblue Ltd.

/// \file
/// Unit tests for smt2_convt

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/cmdline.h>
#include <util/config.h>
#include <util/ieee_float.h>
#include <util/invariant.h>
#include <util/mathematical_expr.h>
#include <util/mathematical_types.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <solvers/smt2/smt2_conv.h>
#include <solvers/smt2/smt2_dec.h>
#include <testing-utils/use_catch.h>

#include <functional>
#include <map>
#include <set>

TEST_CASE(
  "smt2_convt::convert_identifier character escaping.",
  "[core][solvers][smt2]")
{
  const std::string no_escaping_characters =
    "abcdefghijklmnopqrstuvwxyz0123456789$";
  CHECK(
    smt2_convt::convert_identifier(no_escaping_characters) ==
    no_escaping_characters);
  CHECK(smt2_convt::convert_identifier("\\") == "|&92;|");
  CHECK(smt2_convt::convert_identifier("|") == "|&124;|");
  CHECK(smt2_convt::convert_identifier("&") == "&");
}

/// Helper: extract the "(assert ...)" line from SMT2 output of set_to
static std::string get_assert(const exprt &red_expr)
{
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out);
  conv.set_to(red_expr, true);
  std::string result = out.str();
  auto pos = result.find("(assert ");
  REQUIRE(pos != std::string::npos);
  // strip trailing newline
  auto end = result.find_last_not_of('\n');
  return result.substr(pos, end - pos + 1);
}

TEST_CASE("smt2_convt reduction operators", "[core][solvers][smt2]")
{
  unsignedbv_typet u2(2);
  symbol_exprt sym("x", u2);

  SECTION("reduction_and")
  {
    REQUIRE(get_assert(reduction_and_exprt{sym}) == "(assert (= x (_ bv3 2)))");
  }

  SECTION("reduction_nand")
  {
    REQUIRE(
      get_assert(reduction_nand_exprt{sym}) ==
      "(assert (not (= x (_ bv3 2))))");
  }

  SECTION("reduction_or")
  {
    REQUIRE(
      get_assert(reduction_or_exprt{sym}) == "(assert (not (= x (_ bv0 2))))");
  }

  SECTION("reduction_nor")
  {
    REQUIRE(get_assert(reduction_nor_exprt{sym}) == "(assert (= x (_ bv0 2)))");
  }

  SECTION("reduction_xor")
  {
    REQUIRE(
      get_assert(reduction_xor_exprt{sym}) ==
      "(assert (let ((?rop x)) "
      "(= (bvxor ((_ extract 0 0) ?rop) ((_ extract 1 1) ?rop)) #b1)))");
  }

  SECTION("reduction_xnor")
  {
    REQUIRE(
      get_assert(reduction_xnor_exprt{sym}) ==
      "(assert (not (let ((?rop x)) "
      "(= (bvxor ((_ extract 0 0) ?rop) ((_ extract 1 1) ?rop)) #b1))))");
  }

  SECTION("reduction_xor 1-bit")
  {
    symbol_exprt sym1("y", unsignedbv_typet(1));
    REQUIRE(get_assert(reduction_xor_exprt{sym1}) == "(assert (= y #b1))");
  }

  SECTION("reduction_and 1-bit")
  {
    symbol_exprt sym1("y", unsignedbv_typet(1));
    REQUIRE(
      get_assert(reduction_and_exprt{sym1}) == "(assert (= y (_ bv1 1)))");
  }

  SECTION("reduction_or 1-bit")
  {
    symbol_exprt sym1("y", unsignedbv_typet(1));
    REQUIRE(
      get_assert(reduction_or_exprt{sym1}) == "(assert (not (= y (_ bv0 1))))");
  }
}

TEST_CASE(
  "smt2_convt no unary concat for zero-width operand",
  "[core][solvers][smt2]")
{
  unsignedbv_typet u8{8};
  unsignedbv_typet u0{0};
  symbol_exprt x{"x", u8};
  symbol_exprt z{"z", u0};

  // concat of a zero-width and a non-zero-width operand should emit
  // the non-zero-width operand directly, not (concat x)
  concatenation_exprt concat{{z, x}, u8};
  REQUIRE(get_assert(equal_exprt{concat, x}) == "(assert (= x x))");
}

TEST_CASE("smt2_convt range encoding", "[core][solvers][smt2]")
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  null_message_handlert message_handler;
  smt2_dect smt2_dec(
    ns,
    "unit test",
    "",
    "QF_AUFBV",
    smt2_dect::solvert::Z3,
    "",
    message_handler);

  GIVEN("An unsatisfiable formula over range-typed variables")
  {
    integer_range_typet range_type{0, 2}; // {0,...,2}
    symbol_exprt a{"a", range_type};
    smt2_dec << notequal_exprt{a, from_integer(0, range_type)};
    smt2_dec << notequal_exprt{a, from_integer(1, range_type)};
    smt2_dec << notequal_exprt{a, from_integer(2, range_type)};

    THEN("the SMT2 solver says it's UNSAT")
    {
      REQUIRE(smt2_dec() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }
}

TEST_CASE(
  "smt2_convt::flatten2bv FPA-encoded float constant",
  "[core][solvers][smt2]")
{
  // Drive `flatten2bv` on a `floatbv` constant under a solver that
  // enables the SMT-LIB FloatingPoint theory (use_FPA_theory == true).
  // This pins the constant branch of the new flatten2bv handler:
  // the constant's IEEE-754 interchange bit pattern is emitted as a
  // bit-vector literal.  Without the fix, the back-end aborts here
  // with `INVARIANT(!use_FPA_theory, ...)`.
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  // CPROVER_SMT2 sets use_FPA_theory = true at construction time.
  smt2_convt conv{
    ns, "test", "", "QF_AUFBV", smt2_convt::solvert::CPROVER_SMT2, out};

  // double 1.0 -> 0x3FF0000000000000 = 4607182418800017408.
  ieee_float_valuet f{ieee_float_spect::double_precision()};
  f.from_double(1.0);
  const constant_exprt fp_const = f.to_expr();

  // Place the constant in a single-member union so that the back-end
  // takes a flat-of-float path:
  //   convert_typecast(union -> bv64)
  //     -> convert_expr(union_exprt)
  //     -> convert_union
  //     -> flatten2bv(float)  <- exercises the new code
  const union_typet u_type{
    {struct_union_typet::componentt{"d", fp_const.type()}}};
  const union_exprt u_expr{"d", fp_const, u_type};

  const unsignedbv_typet u64{64};
  const constant_exprt expected =
    from_integer(mp_integer{"4607182418800017408"}, u64);

  conv.set_to(equal_exprt{typecast_exprt{u_expr, u64}, expected}, true);

  REQUIRE(out.str().find("(_ bv4607182418800017408 64)") != std::string::npos);
}

/// Helper: build an application of a CPROVER string/regex built-in function
/// over the given SMT-LIB-native operands.
static function_application_exprt string_builtin_app(
  const irep_idt &fn,
  std::vector<exprt> args,
  const typet &codomain)
{
  std::vector<typet> domain;
  for(const auto &a : args)
    domain.push_back(a.type());
  return function_application_exprt{
    symbol_exprt{fn, mathematical_function_typet{domain, codomain}},
    std::move(args)};
}

TEST_CASE(
  "smt2_convt string and regex operator lowering",
  "[core][solvers][smt2]")
{
  const typet string_type{ID_string};
  const typet regex_type{ID_regex};
  const symbol_exprt s1{"s1", string_type};
  const symbol_exprt s2{"s2", string_type};

  SECTION("string literal escapes only the double quote")
  {
    // value is: a " b \ c  -- the backslash must stay literal. Wrap in a
    // boolean op so set_to does not attempt a (width-based) equality split.
    const constant_exprt c{"a\"b\\c", string_type};
    const auto contains_c = string_builtin_app(
      ID_cprover_string_contains_func, {s1, c}, bool_typet{});
    REQUIRE(
      get_assert(contains_c) == "(assert (str.contains s1 \"a\"\"b\\c\"))");
  }

  SECTION("concat lowers to str.++")
  {
    const auto concat =
      string_builtin_app(ID_cprover_string_concat_func, {s1, s2}, string_type);
    const auto contains_concat = string_builtin_app(
      ID_cprover_string_contains_func, {concat, s1}, bool_typet{});
    REQUIRE(
      get_assert(contains_concat) ==
      "(assert (str.contains (str.++ s1 s2) s1))");
  }

  SECTION("contains lowers to str.contains")
  {
    const auto contains = string_builtin_app(
      ID_cprover_string_contains_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(contains) == "(assert (str.contains s1 s2))");
  }

  SECTION("is_prefix lowers to str.prefixof")
  {
    const auto pref = string_builtin_app(
      ID_cprover_string_is_prefix_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(pref) == "(assert (str.prefixof s1 s2))");
  }

  SECTION("in_regex/to_regex lower to str.in_re/str.to_re")
  {
    const auto re =
      string_builtin_app(ID_cprover_string_to_regex_func, {s2}, regex_type);
    const auto in = string_builtin_app(
      ID_cprover_string_in_regex_func, {s1, re}, bool_typet{});
    REQUIRE(get_assert(in) == "(assert (str.in_re s1 (str.to_re s2)))");
  }

  SECTION("regex star lowers to re.*")
  {
    const auto re =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto star =
      string_builtin_app(ID_cprover_regex_star_func, {re}, regex_type);
    const auto in = string_builtin_app(
      ID_cprover_string_in_regex_func, {s2, star}, bool_typet{});
    REQUIRE(get_assert(in) == "(assert (str.in_re s2 (re.* (str.to_re s1))))");
  }

  SECTION("startswith/endswith swap operands to prefixof/suffixof")
  {
    const auto sw = string_builtin_app(
      ID_cprover_string_startswith_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(sw) == "(assert (str.prefixof s2 s1))");
    const auto ew = string_builtin_app(
      ID_cprover_string_endswith_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(ew) == "(assert (str.suffixof s2 s1))");
  }

  SECTION("is_empty lowers to equality with the empty string")
  {
    const auto empty =
      string_builtin_app(ID_cprover_string_is_empty_func, {s1}, bool_typet{});
    REQUIRE(get_assert(empty) == "(assert (= s1 \"\"))");
  }

  SECTION("index_of defaults the start offset to 0 / passes it through")
  {
    const typet int_type{ID_integer};
    // 2-arg form: offset padded with 0; wrapped so set_to sees a boolean.
    const auto idx2 =
      string_builtin_app(ID_cprover_string_index_of_func, {s1, s2}, int_type);
    const auto at2 =
      string_builtin_app(ID_cprover_string_char_at_func, {s1, idx2}, s1.type());
    const auto c2 = string_builtin_app(
      ID_cprover_string_contains_func, {at2, s1}, bool_typet{});
    REQUIRE(
      get_assert(c2) ==
      "(assert (str.contains (str.at s1 (str.indexof s1 s2 0)) s1))");
    // 3-arg form: explicit offset (here str.len s2) passed through.
    const auto len =
      string_builtin_app(ID_cprover_string_length_func, {s2}, int_type);
    const auto idx3 = string_builtin_app(
      ID_cprover_string_index_of_func, {s1, s2, len}, int_type);
    const auto at3 =
      string_builtin_app(ID_cprover_string_char_at_func, {s1, idx3}, s1.type());
    const auto c3 = string_builtin_app(
      ID_cprover_string_contains_func, {at3, s1}, bool_typet{});
    REQUIRE(
      get_assert(c3) ==
      "(assert (str.contains (str.at s1 (str.indexof s1 s2 (str.len s2))) "
      "s1))");
  }

  SECTION("regex opt/diff lower to re.opt/re.diff")
  {
    const auto re1 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto re2 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s2}, regex_type);
    const auto opt =
      string_builtin_app(ID_cprover_regex_opt_func, {re1}, regex_type);
    const auto in_opt = string_builtin_app(
      ID_cprover_string_in_regex_func, {s2, opt}, bool_typet{});
    REQUIRE(
      get_assert(in_opt) == "(assert (str.in_re s2 (re.opt (str.to_re s1))))");
    const auto diff =
      string_builtin_app(ID_cprover_regex_diff_func, {re1, re2}, regex_type);
    const auto in_diff = string_builtin_app(
      ID_cprover_string_in_regex_func, {s1, diff}, bool_typet{});
    REQUIRE(
      get_assert(in_diff) ==
      "(assert (str.in_re s1 (re.diff (str.to_re s1) (str.to_re s2))))");
  }

  SECTION("string operators substring/char_at/replace/length/equal")
  {
    const typet int_type{ID_integer};
    const exprt c0 = from_integer(0, int_type);
    const exprt c3 = from_integer(3, int_type);
    const auto substr = string_builtin_app(
      ID_cprover_string_substring_func, {s1, c0, c3}, string_type);
    const auto c_sub = string_builtin_app(
      ID_cprover_string_contains_func, {substr, s1}, bool_typet{});
    REQUIRE(
      get_assert(c_sub) == "(assert (str.contains (str.substr s1 0 3) s1))");

    const auto at =
      string_builtin_app(ID_cprover_string_char_at_func, {s1, c0}, string_type);
    const auto c_at = string_builtin_app(
      ID_cprover_string_contains_func, {at, s1}, bool_typet{});
    REQUIRE(get_assert(c_at) == "(assert (str.contains (str.at s1 0) s1))");

    const auto repl = string_builtin_app(
      ID_cprover_string_replace_func, {s1, s2, s1}, string_type);
    const auto c_repl = string_builtin_app(
      ID_cprover_string_contains_func, {repl, s2}, bool_typet{});
    REQUIRE(
      get_assert(c_repl) ==
      "(assert (str.contains (str.replace s1 s2 s1) s2))");

    const auto len =
      string_builtin_app(ID_cprover_string_length_func, {s2}, int_type);
    const auto at_len = string_builtin_app(
      ID_cprover_string_char_at_func, {s1, len}, string_type);
    const auto c_len = string_builtin_app(
      ID_cprover_string_contains_func, {at_len, s1}, bool_typet{});
    REQUIRE(
      get_assert(c_len) ==
      "(assert (str.contains (str.at s1 (str.len s2)) s1))");

    const auto eq =
      string_builtin_app(ID_cprover_string_equal_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(eq) == "(assert (= s1 s2))");
  }

  SECTION("regex range/concat/plus/union/inter/comp operators")
  {
    const auto re1 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto re2 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s2}, regex_type);
    auto in = [&](const exprt &re)
    {
      return string_builtin_app(
        ID_cprover_string_in_regex_func, {s1, re}, bool_typet{});
    };
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_range_func, {s1, s2}, regex_type))) ==
      "(assert (str.in_re s1 (re.range s1 s2)))");
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_concat_func, {re1, re2}, regex_type))) ==
      "(assert (str.in_re s1 (re.++ (str.to_re s1) (str.to_re s2))))");
    REQUIRE(
      get_assert(in(
        string_builtin_app(ID_cprover_regex_plus_func, {re1}, regex_type))) ==
      "(assert (str.in_re s1 (re.+ (str.to_re s1))))");
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_union_func, {re1, re2}, regex_type))) ==
      "(assert (str.in_re s1 (re.union (str.to_re s1) (str.to_re s2))))");
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_inter_func, {re1, re2}, regex_type))) ==
      "(assert (str.in_re s1 (re.inter (str.to_re s1) (str.to_re s2))))");
    REQUIRE(
      get_assert(in(
        string_builtin_app(ID_cprover_regex_comp_func, {re1}, regex_type))) ==
      "(assert (str.in_re s1 (re.comp (str.to_re s1))))");
  }

  SECTION("nullary regex operators all/allchar/none")
  {
    auto in = [&](const irep_idt &id)
    {
      return string_builtin_app(
        ID_cprover_string_in_regex_func,
        {s1, string_builtin_app(id, {}, regex_type)},
        bool_typet{});
    };
    REQUIRE(
      get_assert(in(ID_cprover_regex_all_func)) ==
      "(assert (str.in_re s1 re.all))");
    REQUIRE(
      get_assert(in(ID_cprover_regex_allchar_func)) ==
      "(assert (str.in_re s1 re.allchar))");
    REQUIRE(
      get_assert(in(ID_cprover_regex_none_func)) ==
      "(assert (str.in_re s1 re.none))");
  }

  SECTION("re.loop lowers to the indexed ((_ re.loop lo hi) r) operator")
  {
    const typet int_type{ID_integer};
    const auto re1 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto loop = string_builtin_app(
      ID_cprover_regex_loop_func,
      {re1, from_integer(2, int_type), from_integer(5, int_type)},
      regex_type);
    const auto in = string_builtin_app(
      ID_cprover_string_in_regex_func, {s1, loop}, bool_typet{});
    REQUIRE(
      get_assert(in) ==
      "(assert (str.in_re s1 ((_ re.loop 2 5) (str.to_re s1))))");
  }

  SECTION("refined-string (array) operand is rejected by the soundness guard")
  {
    // An application carrying the refined-string (char-array) representation
    // must not be lowered natively here -- it requires --refine-strings.
    const array_typet char_array{
      unsignedbv_typet{8}, from_integer(4, size_type())};
    const symbol_exprt arr{"arr", char_array};
    const auto contains = string_builtin_app(
      ID_cprover_string_contains_func, {arr, s2}, bool_typet{});
    REQUIRE_THROWS(get_assert(contains));
  }
}

TEST_CASE(
  "smt2_convt mathematical integer div/mod truncate toward zero",
  "[core][solvers][smt2]")
{
  const typet string_type{ID_string};
  const typet int_type{ID_integer};
  const symbol_exprt s1{"s1", string_type};

  // Wrap the (Int-returning) div/mod inside a boolean str.contains so set_to
  // emits a plain assertion we can pin exactly.
  auto in_str = [&](const exprt &idx)
  {
    const auto at = string_builtin_app(
      ID_cprover_string_char_at_func, {s1, idx}, string_type);
    return string_builtin_app(
      ID_cprover_string_contains_func, {at, s1}, bool_typet{});
  };

  SECTION("integer div truncates toward zero ((-3) div 2 is -1, not -2)")
  {
    const div_exprt d{from_integer(-3, int_type), from_integer(2, int_type)};
    REQUIRE(
      get_assert(in_str(d)) ==
      "(assert (str.contains (str.at s1 (let ((?da (- 3)) (?db 2)) (let ((?dq "
      "(div (ite (< ?da 0) (- ?da) ?da) (ite (< ?db 0) (- ?db) ?db)))) (ite (= "
      "(< ?da 0) (< ?db 0)) ?dq (- ?dq))))) s1))");
  }

  SECTION("integer mod takes the sign of the dividend ((-3) mod 2 is -1)")
  {
    const mod_exprt m{from_integer(-3, int_type), from_integer(2, int_type)};
    REQUIRE(
      get_assert(in_str(m)) ==
      "(assert (str.contains (str.at s1 (let ((?ma (- 3)) (?mb 2)) (let ((?mr "
      "(mod (ite (< ?ma 0) (- ?ma) ?ma) (ite (< ?mb 0) (- ?mb) ?mb)))) (ite (< "
      "?ma 0) (- ?mr) ?mr)))) s1))");
  }

  SECTION("natural div/mod use plain SMT-LIB div/mod")
  {
    const typet nat_type{ID_natural};
    const div_exprt d{from_integer(7, nat_type), from_integer(3, nat_type)};
    REQUIRE(
      get_assert(in_str(d)) ==
      "(assert (str.contains (str.at s1 (div 7 3)) s1))");
    const mod_exprt m{from_integer(7, nat_type), from_integer(3, nat_type)};
    REQUIRE(
      get_assert(in_str(m)) ==
      "(assert (str.contains (str.at s1 (mod 7 3)) s1))");
  }
}

TEST_CASE(
  "smt2_convt declares a regex-typed value with the RegLan sort",
  "[core][solvers][smt2]")
{
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out);
  const symbol_exprt s{"s", typet{ID_string}};
  const symbol_exprt re{"re", typet{ID_regex}};
  const auto in =
    string_builtin_app(ID_cprover_string_in_regex_func, {s, re}, bool_typet{});
  conv.set_to(in, true);
  REQUIRE(out.str().find("RegLan") != std::string::npos);
}

/// Subclass exposing the protected \ref smt2_convt::walk_array_tree method so
/// the array-model parse direction can be exercised directly.
class array_tree_smt2_convt : public smt2_convt
{
public:
  using smt2_convt::smt2_convt;
  using smt2_convt::walk_array_tree;
};

/// Helper: build an irept node carrying just an id.
static irept smt_node(const irep_idt &id)
{
  irept node;
  node.id(id);
  return node;
}

TEST_CASE(
  "smt2_convt::walk_array_tree skips non-constant store indices",
  "[core][solvers][smt2]")
{
  // A solver may return an array model whose store term carries a
  // non-constant index (e.g. for unbounded or non-integer-keyed arrays).
  // walk_array_tree must skip such an entry rather than abort in
  // to_constant_expr, while still collecting the well-formed entries.
  //
  // Put invariants into throwing mode: without the is_constant() guard,
  // to_constant_expr fails via an INVARIANT that aborts the unit binary by
  // default; throwing mode turns that into an exception REQUIRE_NOTHROW can
  // report as a clean test failure.
  const cbmc_invariants_should_throwt invariants_throw;

  // The index is parsed against type.size().type(); a bool-typed size makes
  // a plain symbol index parse to a non-constant (nil) expression, which is
  // the case the guard handles. (parse_rec coerces arithmetic index types to
  // constants, so a non-constant index can only arise from a non-arithmetic
  // index type.)
  const signedbv_typet element_type{32};
  const array_typet array_type{element_type, symbol_exprt{"n", bool_typet{}}};

  // (as const <type> 0): a well-formed default entry, collected at index -1
  // without going through index parsing.
  irept as_const_header;
  as_const_header.get_sub().push_back(smt_node("as"));
  as_const_header.get_sub().push_back(smt_node("const"));
  as_const_header.get_sub().push_back(irept{}); // type info, unused here
  irept as_const_node;
  as_const_node.get_sub().push_back(as_const_header);
  as_const_node.get_sub().push_back(smt_node("0")); // default value 0

  // (store (as const <type> 0) x 7): the index "x" is a plain symbol, so it
  // parses to a non-constant under the bool-typed index type and must be
  // dropped.
  irept store_node;
  store_node.get_sub().push_back(smt_node("store"));
  store_node.get_sub().push_back(as_const_node);
  store_node.get_sub().push_back(smt_node("x")); // non-constant index
  store_node.get_sub().push_back(smt_node("7")); // value, must not survive

  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  array_tree_smt2_convt conv{
    ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out};

  std::unordered_map<int64_t, exprt> operands_map;
  REQUIRE_NOTHROW(conv.walk_array_tree(&operands_map, store_node, array_type));

  // The non-constant store was dropped; only the well-formed default remains.
  REQUIRE(operands_map.size() == 1);
  REQUIRE(operands_map.count(-1) == 1);
}

TEST_CASE(
  "smt2_convt::set_to of a self-referential equality",
  "[core][solvers][smt2]")
{
  // x == (x & y): a constraint on x, not a definition of x
  unsignedbv_typet u2(2);
  symbol_exprt x("x", u2), y("y", u2);

  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out);
  conv.set_to(equal_exprt{x, bitand_exprt{x, y}}, true);
  std::string result = out.str();

  // x must be declared, not defined in terms of itself
  REQUIRE(result.find("(define-fun x ") == std::string::npos);
  REQUIRE(result.find("(declare-fun x () (_ BitVec 2))") != std::string::npos);
  REQUIRE(result.find("(assert (= x (bvand x y)))") != std::string::npos);

  SECTION("an equality without self-reference is still a definition")
  {
    std::ostringstream out2;
    smt2_convt conv2(
      ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out2);
    symbol_exprt z("z", u2);
    conv2.set_to(equal_exprt{z, bitand_exprt{x, y}}, true);
    REQUIRE(
      out2.str().find("(define-fun z () (_ BitVec 2) (bvand x y))") !=
      std::string::npos);
  }
}

/// Count the occurrences of \p needle in \p haystack.
static std::size_t
count_occurrences(const std::string &haystack, const std::string &needle)
{
  std::size_t count = 0;
  for(auto pos = haystack.find(needle); pos != std::string::npos;
      pos = haystack.find(needle, pos + needle.size()))
  {
    ++count;
  }
  return count;
}

/// Subclass exposing the protected
/// \ref smt2_convt::prepare_for_convert_expr method so that it can be tested
/// without printing.
class prepare_smt2_convt : public smt2_convt
{
public:
  using smt2_convt::prepare_for_convert_expr;
  using smt2_convt::smt2_convt;
};

TEST_CASE(
  "smt2_convt prepares an expression that shares nodes in linear time",
  "[core][solvers][smt2]")
{
  // e_{k+1} = e_k + e_k has k + 2 distinct nodes, but 2^(k+2) - 1 nodes as a
  // tree. Preparing it must visit each node once.
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  prepare_smt2_convt conv{
    ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out};

  const unsignedbv_typet u8{8};
  exprt e = symbol_exprt{"x", u8};
  for(int k = 0; k < 64; ++k)
    e = plus_exprt{e, e};
  const equal_exprt equal{e, symbol_exprt{"y", u8}};

  const exprt prepared = conv.prepare_for_convert_expr(equal);
  REQUIRE(prepared == equal);
  // and once more, with the nodes known from the first call
  REQUIRE(conv.prepare_for_convert_expr(not_exprt{equal}) == not_exprt{equal});
  REQUIRE(count_occurrences(out.str(), "(declare-fun x ") == 1);
  REQUIRE(count_occurrences(out.str(), "(declare-fun y ") == 1);
}

TEST_CASE(
  "smt2_convt declares the symbols of a node shared under and outside a "
  "quantifier",
  "[core][solvers][smt2]")
{
  // find_symbols skips a node that it has scanned before. Under a quantifier,
  // what it declares depends on which symbols are bound, so a node scanned
  // there must still be scanned when it is met outside of the quantifier.
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  smt2_convt conv{ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out};

  const unsignedbv_typet u8{8};
  const symbol_exprt x{"x", u8};
  const symbol_exprt y{"y", u8};
  const equal_exprt shared{plus_exprt{x, y}, from_integer(0, u8)};

  SECTION("first under the quantifier, then outside")
  {
    conv.set_to(forall_exprt{x, shared}, true);
    REQUIRE(count_occurrences(out.str(), "(declare-fun x ") == 0);
    conv.set_to(shared, true);
  }

  SECTION("first outside, then under the quantifier")
  {
    conv.set_to(shared, true);
    conv.set_to(forall_exprt{x, shared}, true);
  }

  REQUIRE(count_occurrences(out.str(), "(declare-fun x ") == 1);
  REQUIRE(count_occurrences(out.str(), "(declare-fun y ") == 1);
}

TEST_CASE(
  "smt2_convt lowers byte operators in nodes shared across commands",
  "[core][solvers][smt2]")
{
  // prepare_for_convert_expr remembers the shared nodes that need no
  // lowering. A node that contains a byte operator must be lowered in every
  // command that uses it, including when it shares nodes that need none.
  cmdlinet cmdline;
  config.set(cmdline);
  const cbmc_invariants_should_throwt invariants_throw;

  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  prepare_smt2_convt conv{
    ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out};

  const unsignedbv_typet u8{8};
  const unsignedbv_typet u16{16};
  const symbol_exprt x{"x", u16};
  const symbol_exprt y{"y", u8};
  const plus_exprt sum{y, y};
  const byte_extract_exprt low_byte{
    ID_byte_extract_little_endian,
    x,
    from_integer(0, c_index_type()),
    config.ansi_c.char_width,
    u8};
  const equal_exprt with_byte_operator{sum, low_byte};

  // needs no lowering, and shares sum with the expressions below
  const equal_exprt without{sum, from_integer(1, u8)};
  REQUIRE(conv.prepare_for_convert_expr(without) == without);
  // shares sum, and contains a byte operator
  REQUIRE(
    !has_byte_operator(conv.prepare_for_convert_expr(with_byte_operator)));
  // shares a node that contains a byte operator
  REQUIRE(!has_byte_operator(
    conv.prepare_for_convert_expr(not_exprt{with_byte_operator})));
  REQUIRE_NOTHROW(conv.set_to(not_exprt{with_byte_operator}, true));
}

/// Write each `share.<k>` in \p text back as the term it stands for, and drop
/// the definitions of these names. Each definition is a line of its own.
static std::string expand_shared_names(const std::string &text)
{
  std::map<std::string, std::string> terms;

  const auto expand = [&terms](const std::string &line)
  {
    std::string result;
    for(std::size_t i = 0; i < line.size();)
    {
      const bool at_token_start =
        i == 0 || line[i - 1] == ' ' || line[i - 1] == '(';
      if(at_token_start && line.compare(i, 6, "share.") == 0)
      {
        std::size_t end = i + 6;
        while(end < line.size() && isdigit(line[end]))
          ++end;
        const auto found = terms.find(line.substr(i, end - i));
        if(
          found != terms.end() &&
          (end == line.size() || line[end] == ' ' || line[end] == ')'))
        {
          result += found->second;
          i = end;
          continue;
        }
      }
      result += line[i++];
    }
    return result;
  };

  std::istringstream in{text};
  std::string result;
  for(std::string line; std::getline(in, line);)
  {
    const std::string prefix = "(define-fun share.";
    if(line.compare(0, prefix.size(), prefix) == 0)
    {
      const auto name_end = line.find(' ', 12);
      const std::string name = line.substr(12, name_end - 12);
      // skip "() ", then the sort
      std::size_t pos = name_end + 4;
      if(line[pos] == '(')
      {
        int depth = 0;
        do
        {
          depth += line[pos] == '(' ? 1 : line[pos] == ')' ? -1 : 0;
          ++pos;
        } while(depth != 0);
      }
      else
        pos = line.find(' ', pos);
      const std::string body = line.substr(pos + 1, line.size() - pos - 2);
      terms[name] = expand(body);
    }
    else
      result += expand(line) + '\n';
  }
  return result;
}

/// The SMT-LIB text that \p commands give, with share_subterms set or not.
static std::string smt2_text(
  bool share_subterms,
  const std::function<void(smt2_convt &)> &commands)
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  smt2_convt conv{ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out};
  conv.share_subterms = share_subterms;
  commands(conv);
  return out.str();
}

TEST_CASE(
  "smt2_convt::share_subterms names a subterm met a second time",
  "[core][solvers][smt2]")
{
  const unsignedbv_typet u8{8};

  SECTION("an expression that shares nodes is printed in linear size")
  {
    // e_{k+1} = e_k + e_k has 2^(k+2) - 1 nodes as a tree
    exprt e = symbol_exprt{"x", u8};
    for(int k = 0; k < 64; ++k)
      e = plus_exprt{e, e};
    const std::string text = smt2_text(
      true,
      [&e, &u8](smt2_convt &conv)
      { conv.set_to(equal_exprt{e, symbol_exprt{"y", u8}}, true); });
    REQUIRE(text.size() < 20000);
    REQUIRE(count_occurrences(text, "(define-fun share.") == 62);
  }

  SECTION("the names stand for the terms that are printed without them")
  {
    exprt e = symbol_exprt{"x", u8};
    for(int k = 0; k < 8; ++k)
      e = plus_exprt{e, mult_exprt{e, symbol_exprt{"z", u8}}};
    const auto commands = [&e, &u8](smt2_convt &conv)
    {
      conv.set_to(equal_exprt{symbol_exprt{"y", u8}, e}, true);
      conv.set_to(equal_exprt{e, from_integer(1, u8)}, false);
      conv.set_to(
        equal_exprt{to_plus_expr(e).op0(), symbol_exprt{"w", u8}}, true);
    };
    const std::string with = smt2_text(true, commands);
    const std::string without = smt2_text(false, commands);
    REQUIRE(count_occurrences(without, "share.") == 0);
    REQUIRE(count_occurrences(with, "(define-fun share.") > 0);
    REQUIRE(with.size() < without.size());
    REQUIRE(expand_shared_names(with) == without);
  }

  SECTION("a term printed by an earlier command is named when met again")
  {
    const symbol_exprt x{"x", u8}, y{"y", u8}, z{"z", u8};
    const plus_exprt term{plus_exprt{x, y}, z};
    const std::string text = smt2_text(
      true,
      [&](smt2_convt &conv)
      {
        conv.set_to(equal_exprt{term, from_integer(1, u8)}, true);
        conv.set_to(equal_exprt{term, from_integer(2, u8)}, true);
      });
    // printed by the first command, and once more in the definition
    REQUIRE(count_occurrences(text, "(bvadd (bvadd x y) z)") == 2);
    REQUIRE(
      count_occurrences(text, "(define-fun share.0 () (_ BitVec 8) ") == 1);
    REQUIRE(count_occurrences(text, "(= share.0 (_ bv2 8))") == 1);
  }
}

TEST_CASE(
  "smt2_convt::share_subterms does not count the elements of an array that "
  "is printed by its name",
  "[core][solvers][smt2]")
{
  // find_symbols defines an array constructor as array.<k> and prints its
  // elements once. A later command prints array.<k>, not the elements, so
  // these are not printed again and get no names. Neither does the select
  // from array.<k>, which is not longer than a name.
  cmdlinet cmdline;
  config.set(cmdline);
  const unsignedbv_typet u8{8};
  const symbol_exprt x{"x", u8}, y{"y", u8}, z{"z", u8};
  const array_exprt array{
    {mult_exprt{plus_exprt{x, y}, z}, mult_exprt{plus_exprt{y, z}, x}},
    array_typet{u8, from_integer(2, c_index_type())}};
  const auto first = [&](smt2_convt &conv)
  {
    conv.set_to(
      equal_exprt{index_exprt{array, from_integer(0, c_index_type())}, x},
      true);
  };
  const std::string once = smt2_text(true, first);
  const std::string twice = smt2_text(
    true,
    [&](smt2_convt &conv)
    {
      first(conv);
      conv.set_to(
        equal_exprt{index_exprt{array, from_integer(0, c_index_type())}, y},
        true);
    });

  REQUIRE(count_occurrences(once, "array.0") > 0);
  REQUIRE(count_occurrences(once, "(define-fun share.") == 0);
  REQUIRE(count_occurrences(twice, "(define-fun share.") == 0);
}

TEST_CASE(
  "smt2_convt::share_subterms names nothing under a binder",
  "[core][solvers][smt2]")
{
  const unsignedbv_typet u8{8};
  const symbol_exprt x{"x", u8}, y{"y", u8}, z{"z", u8};
  // the same term, with x free and with x bound
  const plus_exprt term{plus_exprt{x, y}, z};
  const equal_exprt twice{mult_exprt{term, term}, from_integer(0, u8)};

  const std::string text = smt2_text(
    true,
    [&](smt2_convt &conv)
    {
      conv.set_to(twice, true);
      conv.set_to(forall_exprt{x, twice}, true);
      conv.set_to(exists_exprt{x, not_exprt{twice}}, true);
      conv.set_to(not_exprt{twice}, true);
    });

  // (x + y) + z, for the first command; the product and the equality that
  // the first command printed, for the last. None for the commands with a
  // binder.
  REQUIRE(count_occurrences(text, "(define-fun share.") == 3);
  REQUIRE(count_occurrences(text, "(define-fun share.0 ") == 1);
  std::istringstream in{text};
  for(std::string line; std::getline(in, line);)
  {
    if(
      line.find("(forall") != std::string::npos ||
      line.find("(exists") != std::string::npos)
    {
      REQUIRE(line.find("share.") == std::string::npos);
    }
  }
  // in the first command, and in the definition for the last
  REQUIRE(count_occurrences(text, "(bvmul share.0 share.0)") == 2);
  REQUIRE(count_occurrences(text, "(assert (not share.2))") == 1);
  REQUIRE(text.find("(define-fun share.1 ") > text.find("(exists"));
  REQUIRE(
    count_occurrences(
      text, "(bvmul (bvadd (bvadd x y) z) (bvadd (bvadd x y) z))") == 2);
}

TEST_CASE(
  "smt2_convt::share_subterms skips names that are identifiers",
  "[core][solvers][smt2]")
{
  const unsignedbv_typet u8{8};
  const symbol_exprt taken{"share.0", u8};
  const plus_exprt term{plus_exprt{taken, taken}, taken};

  const std::string text = smt2_text(
    true,
    [&](smt2_convt &conv)
    { conv.set_to(equal_exprt{mult_exprt{term, term}, taken}, true); });

  REQUIRE(count_occurrences(text, "(declare-fun share.0 ") == 1);
  REQUIRE(count_occurrences(text, "(define-fun share.0 ") == 0);
  REQUIRE(count_occurrences(text, "(define-fun share.1 ") == 1);
}

/// Subclass exposing the hash of the subterms in the maps of
/// \ref smt2_convt::share_subterms.
class subterm_hash_smt2_convt : public smt2_convt
{
public:
  using smt2_convt::smt2_convt;

  std::size_t subterm_hash(const exprt &expr)
  {
    return subterm_hasht{subterm_hashes}(expr);
  }
};

TEST_CASE(
  "smt2_convt::share_subterms hashes subterms that irep_hash does not tell "
  "apart",
  "[core][solvers][smt2]")
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  subterm_hash_smt2_convt conv{
    ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out};

  // !a[k] && !k[0] for the constants k. The constant occurs on two paths
  // that irep_hash rotates by the same amount, so that its hash cancels out:
  // irep_hash gives all of these terms the same hash.
  const unsignedbv_typet u8{8};
  const array_typet array_type{bool_typet{}, from_integer(16, u8)};
  const symbol_exprt a{"a", array_type};
  const auto term = [&a, &u8](int k)
  {
    const auto c = from_integer(k, u8);
    return and_exprt{
      not_exprt{index_exprt{a, c}}, not_exprt{extractbit_exprt{c, 0}}};
  };

  std::set<std::size_t> hashes;
  for(int k = 0; k < 16; ++k)
    hashes.insert(conv.subterm_hash(term(k)));
  REQUIRE(hashes.size() == 16);

  // equal terms that are distinct nodes have the same hash
  const exprt t1 = term(3), t2 = term(3);
  REQUIRE(&t1.read() != &t2.read());
  REQUIRE(conv.subterm_hash(t1) == conv.subterm_hash(t2));
}

/// Subclass exposing \ref smt2_convt::use_array_theory.
class use_array_theory_smt2_convt : public smt2_convt
{
public:
  using smt2_convt::smt2_convt;
  using smt2_convt::use_array_theory;
};

TEST_CASE(
  "smt2_convt::use_array_theory on chains of with-expressions and DAGs of "
  "if-expressions",
  "[core][solvers][smt2]")
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  use_array_theory_smt2_convt conv{
    ns, "test", "", "QF_AUFBV", smt2_convt::solvert::GENERIC, out};

  const unsignedbv_typet u8{8};
  const array_typet array_type{u8, from_integer(16, u8)};
  const symbol_exprt a{"a", array_type};

  // an array that is the member of a struct is flattened, as GENERIC has
  // no datatypes
  const struct_typet struct_type{{struct_typet::componentt{"m", array_type}}};
  const member_exprt m{symbol_exprt{"s", struct_type}, "m", array_type};

  SECTION("a chain of stores into an array")
  {
    exprt chain = a;
    for(int k = 0; k < 10000; ++k)
      chain = with_exprt{chain, from_integer(k % 16, u8), from_integer(k, u8)};
    REQUIRE(conv.use_array_theory(chain));
    REQUIRE(conv.use_array_theory(to_with_expr(chain).old()));
  }

  SECTION("a chain of stores into a member of a struct")
  {
    exprt chain = m;
    for(int k = 0; k < 10000; ++k)
      chain = with_exprt{chain, from_integer(k % 16, u8), from_integer(k, u8)};
    REQUIRE_FALSE(conv.use_array_theory(chain));
  }

  SECTION("a DAG of if-expressions")
  {
    // Each if-expression has the previous one as both branches. As a tree,
    // the expression has 2^64 leaves, and each branch is asked for, since
    // neither uses array theory.
    exprt dag = m;
    for(int k = 0; k < 64; ++k)
      dag =
        if_exprt{symbol_exprt{"c" + std::to_string(k), bool_typet{}}, dag, dag};
    REQUIRE_FALSE(conv.use_array_theory(dag));

    const if_exprt with_array{symbol_exprt{"d", bool_typet{}}, dag, a};
    REQUIRE(conv.use_array_theory(with_array));
  }
}

TEST_CASE(
  "smt2_convt stores a Boolean into an array of Booleans as an element of "
  "that array",
  "[core][solvers][smt2]")
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};

  const unsignedbv_typet u8{8};
  array_typet array_type{bool_typet{}, from_integer(4, u8)};
  array_type.index_type_nonconst() = u8;
  const symbol_exprt a{"a", array_type};
  const symbol_exprt a2{"a2", array_type};
  const symbol_exprt b{"b", bool_typet{}};
  const equal_exprt equal{a2, with_exprt{a, from_integer(1, u8), b}};

  SECTION("elements that are bit vectors of width one")
  {
    std::ostringstream out;
    smt2_convt conv{
      ns, "test", "", "QF_AUFBV", smt2_convt::solvert::GENERIC, out};
    conv.set_to(equal, true);
    REQUIRE(
      count_occurrences(
        out.str(), "(declare-fun a () (Array (_ BitVec 8) (_ BitVec 1)))") ==
      1);
    REQUIRE(
      count_occurrences(out.str(), "(store a (_ bv1 8) (ite b #b1 #b0))") == 1);
  }

  SECTION("elements that are Booleans")
  {
    std::ostringstream out;
    smt2_convt conv{ns, "test", "", "QF_AUFBV", smt2_convt::solvert::CVC5, out};
    conv.set_to(equal, true);
    REQUIRE(
      count_occurrences(
        out.str(), "(declare-fun a () (Array (_ BitVec 8) Bool))") == 1);
    REQUIRE(count_occurrences(out.str(), "(store a (_ bv1 8) b)") == 1);
  }
}
