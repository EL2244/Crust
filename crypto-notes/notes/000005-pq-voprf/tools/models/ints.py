"""The integer probes: one small Rust function for each operation and each type, or pair of types."""

U = ["u8", "u16", "u32", "u64", "u128", "usize"]
I = ["i8", "i16", "i32", "i64", "i128", "isize"]
BITS = {"8": 8, "16": 16, "32": 32, "64": 64, "128": 128, "size": 16}  # every usize has 16 bits at least
# Models that disagree with Rust. Their probes must differ, and what they mention does not count as tested.
WRONG = {f"{t}_{op}" for t in I for op in ("rem", "rem_assign")}


def probes(t):
    out, u, n = [], t in U, BITS[t[1:]]

    def p(name, args, ret, body):
        name = f"{t}_{name}"
        out.append(f"pub fn {'control_' * (name in WRONG)}{name}({args}) -> {ret} {{ {body} }}")

    ab, a = f"a: {t}, b: {t}", f"a: {t}"
    for name, op in dict(add="+", sub="-", mul="*", div="/", rem="%", bitand="&", bitor="|", bitxor="^").items():
        p(name, ab, t, f"a {op} b")
        p(name + "_assign", f"mut {ab}", t, f"a {op}= b; a")
    for name, op in dict(lt="<", le="<=", gt=">", ge=">=", eq="==", ne="!=").items():
        p(name, ab, "bool", f"a {op} b")
        p("if_" + name, ab, t, f"if a {op} b {{ 1 }} else {{ 2 }}")
        p("ref_" + name, ab, "bool", f"&a {op} &b")
        p("trait_" + name, ab, "bool", f"g_{name}(&a, &b)")
        out.append(f"fn g_{name}<T: PartialOrd>(a: &T, b: &T) -> bool {{ a.{name}(b) }}")
    p("not", a, t, "!a")
    if not u:
        p("neg", a, t, "-a")
        for m in ("abs", "wrapping_abs", "signum"):
            p(m, a, t, f"a.{m}()")
        p("unsigned_abs", a, "u" + t[1:], "a.unsigned_abs()")
        p("is_negative", a, "bool", "a.is_negative()")
        p("rem_euclid", ab, t, "a.rem_euclid(b)")
        p("cast_unsigned", a, "u" + t[1:], "a.cast_unsigned()")
    else:
        p("cast_signed", a, "i" + t[1:], "a.cast_signed()")
        p("is_multiple_of", ab, "bool", "a.is_multiple_of(b)")
        p("is_power_of_two", a, "bool", "a.is_power_of_two()")
        p("div_ceil", ab, t, "a.div_ceil(b)")
        p("abs_diff", ab, t, "a.abs_diff(b)")
    p("wrapping_neg", a, t, "a.wrapping_neg()")
    p("clone", a, t, "a.clone()")
    p("trait_clone", a, t, "g_clone(&a)")
    out.append("fn g_clone<T: Clone>(a: &T) -> T { a.clone() }")
    p("trait_copy", a, f"({t}, {t})", "g_copy(&a)")
    out.append("fn g_copy<T: Copy>(a: &T) -> (T, T) { (*a, a.clone()) }")
    p("default", "", t, f"{t}::default()")
    for m in ("leading_zeros", "trailing_zeros", "count_ones", "ilog2"):
        p(m, a, "u32", f"a.{m}()")
    for m in ("swap_bytes", "reverse_bits"):
        p(m, a, t, f"a.{m}()")
    for s in U + I:
        p("as_" + s, a, s, f"a as {s}")
        p("shl_" + s, f"a: {t}, s: Sh<{s}>", t, "a << s")
        p("shr_" + s, f"a: {t}, s: Sh<{s}>", t, "a >> s")
        p("try_" + s, a, f"Option<{s}>", f"match {s}::try_from(a) {{ Ok(v) => Some(v), Err(_) => None }}")
        m = BITS[s[1:]]
        if s == t or "size" not in t and (m > n and (u or s in I) or m == n == 16 and s == t[0] + "size"):
            p("from_" + s, a, s, f"{s}::from(a)")
            p("into_" + s, a, s, "a.into()")
    p("shl_assign", f"mut a: {t}, s: Sh<u32>", t, "a <<= s; a")
    p("shr_assign", f"mut a: {t}, s: Sh<u32>", t, "a >>= s; a")
    p("bool_as", "a: bool", t, f"a as {t}")
    p("bool_from", "a: bool", t, f"{t}::from(a)")
    for op in ("add", "sub", "mul", "div", "rem"):
        p("wrapping_" + op, ab, t, f"a.wrapping_{op}(b)")
        p("overflowing_" + op, ab, f"({t}, bool)", f"a.overflowing_{op}(b)")
        if u or op != "rem":
            p("checked_" + op, ab, f"Option<{t}>", f"a.checked_{op}(b)")
        if op != "rem":
            p("saturating_" + op, ab, t, f"a.saturating_{op}(b)")
    for m in ("wrapping_shl", "wrapping_shr", "rotate_left", "rotate_right", "pow", "wrapping_pow"):
        # The model of pow computes the exact power first, so its exponent stays small.
        p(m, f"a: {t}, s: {'Sz' if 'pow' in m else 'Sh'}<u32>", t, f"a.{m}(s)")
    for m in ("checked_shl", "checked_shr"):
        p(m, f"a: {t}, s: Sh<u32>", f"Option<{t}>", f"a.{m}(s)")
    for m in ("min", "max"):
        p(m, ab, t, f"a.{m}(b)")
        p("cmp_" + m, ab, t, f"core::cmp::{m}(a, b)")
    p("clamp", f"{ab}, c: {t}", t, "c.clamp(a, b)")
    p("cmp", ab, "u8", "match a.cmp(&b) { Ordering::Less => 1, Ordering::Equal => 2, Ordering::Greater => 3 }")
    p("partial_cmp", ab, "u8", "match a.partial_cmp(&b) { Some(Ordering::Less) => 1, Some(Ordering::Equal) => 2, Some(_) => 3, None => 4 }")
    p("trait_cmp", ab, "bool", "matches!(g_cmp(&a, &b), Ordering::Less)")
    out.append("fn g_cmp<T: Ord>(a: &T, b: &T) -> Ordering { a.cmp(b) }")
    for c in ("MAX", "MIN"):
        p("const_" + c.lower(), "", t, f"{t}::{c}")
    p("const_bits", "", "u32", f"{t}::BITS")
    w = 32 if "size" in t else n
    lo, hi = (0, 2**w - 1) if u else (-2**(w - 1), 2**(w - 1) - 1)
    p("literals", "", f"({t}, {t}, {t})", f"({lo}, {hi}, 7)")
    p("match", a, "u8", f"match a {{ {lo} => 1, 1 | 3 => 2, {hi} => 3, 7 => 4, _ => 5 }}")
    p("match_range", a, "u8", "match a { 0..=3 => 1, 7..=64 => 2, _ => 3 }")
    if "size" not in t and u:
        for e in ("le", "be"):
            p(f"to_{e}_bytes", a, f"[u8; {n // 8}]", f"a.to_{e}_bytes()")
            p(f"from_{e}_bytes", f"a: [u8; {n // 8}]", t, f"{t}::from_{e}_bytes(a)")
    # Ranges run from a to a bound near it; at most 9 values are taken.
    for name, r in dict(range="a..b", range_inclusive="a..=b", range_rev="(a..b).rev()", range_step="(a..b).step_by(s)").items():
        if name == "range_rev" and not u:
            continue
        out.append(f"pub fn {t}_{name}(a: {t}, b: Near<{t}>, s: Sz<usize>) -> Vec<{t}> "
                   f"{{ let mut v = Vec::new(); for i in {r} {{ if v.len() == 9 {{ break; }} v.push(i); }} v }}")
    p("vec", f"{ab}, n: Sz<usize>", f"Vec<{t}>", "let mut v = alloc::vec![a; n]; v.resize(n + 2, b); let mut w = v.clone(); w.extend_from_slice(&v.to_vec()); w")
    p("slice_eq", ab, "(bool, bool)", "([a, b] == [b, a], [a, b][..1] != [b, a][..1])")
    p("copy_fill", ab, f"[{t}; 3]", "let mut v = [a; 3]; v[..1].copy_from_slice(&[b]); v[2..].fill(b); v.clone()")
    p("enum", a, t, "(if a == 0 { R::A } else if a == 1 { R::B } else { R::C }) as _")
    out.append(f"#[repr({t})] pub enum R {{ A = 3, B = {min(hi, 2**61)}, C = {max(lo, -2**61)} }}")
    return out


def bools():
    out = [f"pub fn bool_{n}(a: bool, b: bool) -> bool {{ a {op} b }}" for n, op in
           dict(bitand="&", bitor="|", bitxor="^", eq="==", ne="!=", lt="<", and_="&&", or_="||").items()]
    return out + ["pub fn bool_not(a: bool) -> bool { !a }", "pub fn bool_clone(a: bool) -> bool { a.clone() }",
                  "pub fn bool_vec(a: bool, n: Sz<usize>) -> Vec<bool> { alloc::vec![a; n].clone() }",
                  "pub fn bool_match(a: bool, b: bool) -> u8 { match (a, b) { (true, false) => 1, (_, true) => 2, _ => 3 } }"]
