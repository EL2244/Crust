// Booleans, unit types, precedence, keywords, dead code.
//# bools
fn g(a: u32, b: u32, c: bool) -> u32 { ((a < b) == c) as u32 + 2 * ((a < b) != (b < a)) as u32 + 4 * ((a == b) ^ c) as u32 + 8 * (!(a == b) & c) as u32 + 16 * ((a == b) == (b == a)) as u32 + 32 * (!(!c)) as u32 }
pub fn p() -> u32 { g(1, 2, true) * 100 + g(2, 2, false) }
//# bool_lt
fn g(a: u32, b: u32, c: bool) -> u32 { ((a > b) < c) as u32 + 2 * (c <= (a > b)) as u32 }
pub fn p() -> u32 { g(1, 2, true) }
//# not_prec
fn g(a: bool, b: bool) -> u32 { (!a == b) as u32 + 2 * (!a | b) as u32 + 4 * (!(a | b)) as u32 + 8 * (!a & !b) as u32 + 16 * (a | b & !a) as u32 }
pub fn p() -> u32 { g(true, false) * 10000 + g(false, false) * 100 + g(false, true) }
//# bit_prec
fn g(a: u32, b: u32, c: u32) -> u32 { (a | b & c) + (a ^ b | c) * 100 + ((a | b) & c) * 10000 + (!a & b ^ c) * 1000000 }
pub fn p() -> u32 { g(1, 6, 3) }
//# neg_args
fn g(a: i32, b: i32) -> i32 { a - -1 - b * -2 + (-a) / -1 }
pub fn p() -> u32 { (g(-3, -4) + 50) as u32 }
//# match_neg_small
fn g(a: i8) -> u32 { match a { -1 => 1, 0 => 3, _ => 4 } }
pub fn p() -> u32 { g(-1) * 10 + g(1) }
//# match_u128
fn h(a: u128) -> u32 { match a { 18446744073709551616 => 2, 0 => 3, _ => 4 } }
pub fn p() -> u32 { h(1 << 64) * 10 + h(0) }
//# match_usize
fn h(a: usize) -> u32 { match a { 4294967295 => 2, 0 => 3, _ => 4 } }
pub fn p() -> u32 { h(u32::MAX as usize) * 10 + h(1) }
//# unit_param
fn g(a: (), x: &mut u32) -> () { *x += 1; a }
fn h<T>(t: T, x: &mut u32) -> T { *x += 1; t }
pub fn p() -> u32 { let mut x = 0; g((), &mut x); h((), &mut x); let (a, b) = h((1u32, 2u32), &mut x); x * 100 + a * 10 + b }
//# unit_mut
fn g(a: &mut (), x: &mut u32) { *x += 1; }
fn h<T>(t: &mut T, x: &mut u32) { *x += 1; }
pub fn p() -> u32 { let mut x = 0; g(&mut (), &mut x); h(&mut (), &mut x); let mut t = (1u32, 2u32); h(&mut t, &mut x); x * 100 + t.0 * 10 + t.1 }
//# unit_struct_mut
struct Z; fn g(a: &mut Z, x: &mut u32) -> Z { *x += 1; Z }
trait T { fn f(&mut self, x: &mut (u32, u32)); } impl T for Z { fn f(&mut self, x: &mut (u32, u32)) { x.0 = 5; } }
fn k<X: T>(z: &mut X) -> u32 { let mut t = (1, 2); z.f(&mut t); t.0 * 10 + t.1 }
pub fn p() -> u32 { let mut x = 0; g(&mut Z, &mut x); k(&mut Z) * 10 + x }
//# tuple_nest
fn g(x: (u32, (u32, u32))) -> (u32, u32, u32) { (x.1.1, x.1.0, x.0) }
fn h(x: ((u32, u32), u32), y: &mut (u32, u32)) -> (u32, u32) { y.0 = x.1; (x.0.1, y.1) }
pub fn p() -> u32 { let (a, b, c) = g((1, (2, 3))); let mut y = (4, 5); let (d, e) = h(((6, 7), 8), &mut y); a * 1000000 + b * 100000 + c * 10000 + d * 1000 + e * 100 + y.0 * 10 + y.1 }
//# one_tuple
fn g(x: (u32,)) -> (u32,) { (x.0 + 1,) }
pub fn p() -> u32 { g((1,)).0 }
//# opt_vec_unit
pub fn p() -> u32 { let mut v: Vec<Option<()>> = Vec::new(); v.push(None); let a: [Option<()>; 2] = [None, Some(())]; v[0].is_some() as u32 * 10 + a[0].is_some() as u32 + a[1].is_some() as u32 * 100 }
//# enum_unitlike
enum E { A(()), B } fn g(e: &E) -> u32 { match e { E::A(_) => 1, E::B => 2 } }
pub fn p() -> u32 { g(&E::B) * 10 + g(&E::A(())) }
//# keyword_names
struct S { end: u32, from: u32, at: u32, val: u32, fun: u32 }
fn g(then: u32, show: u32, by: u32, s: &S) -> u32 { then * 100 + show * 10 + by + s.end + s.from + s.at + s.val + s.fun }
pub fn p() -> u32 { g(1, 2, 3, &S { end: 1000, from: 0, at: 0, val: 20000, fun: 0 }) }
//# local_named_type
struct S { a: u32 } fn S2() -> u32 { 4 }
fn g(S: u32) -> u32 { let s = crate::S { a: S }; s.a }
pub fn p() -> u32 { g(3) + S2() }
//# enum_ctor_fn
enum E { A, B } impl E { const C: E = E::B; fn A2() -> E { E::B } }
fn g(e: E) -> u32 { match e { E::A => 1, E::B => 2 } }
pub fn p() -> u32 { g(E::A) * 100 + g(E::C) * 10 + g(E::A2()) }
//# variant_none
enum E { none, some(u32) } fn g(o: Option<u32>, e: E) -> u32 { (match o { None => 1, Some(x) => x }) * 10 + match e { E::none => 3, E::some(y) => y } }
pub fn p() -> u32 { g(None, E::some(4)) }
//# var_none
fn g(none: Option<u32>, o: Option<u32>) -> u32 { match o { None => match none { Some(x) => x, None => 1 }, Some(_) => 2 } }
fn h(none: Option<u32>) -> Option<u32> { None }
pub fn p() -> u32 { g(Some(5), None) * 10 + h(Some(1)).is_some() as u32 }
//# const_none
const none: Option<u32> = Some(3);
fn h() -> Option<u32> { None }
pub fn p() -> u32 { h().is_some() as u32 + none.is_some() as u32 * 10 }
//# cg_true
fn g<const false_: bool, const ok: u32, const none: u32>() -> Option<u32> { if false_ { Some(ok + none) } else { None } }
pub fn p() -> u32 { g::<false, 1, 2>().is_some() as u32 }
//# tparam_named
fn g<Result, Slice, Option>(a: Result, b: &[u32]) -> u32 { b[0] }
pub fn p() -> u32 { g::<u8, u8, u8>(1, &[4]) }
//# assert_like
fn g(a: &[u32], i: usize) -> u32 { if !(i < a.len()) { panic!() } 1 }
fn h(a: u32, b: u32) -> u32 { if b == 0 { panic!() } a }
pub fn p() -> u32 { h(1, 1) + g(&[1], 3) }
//# assert_div
fn h(a: u32, b: u32) -> u32 { if b == 0 { panic!() } a }
pub fn p() -> u32 { h(1, 0) }
//# checked_ops
fn g(a: u8, b: u8) -> u32 { let (x, o) = a.overflowing_add(b); x as u32 + o as u32 * 1000 }
pub fn p() -> u32 { g(200, 100) }
//# arr_len_side
fn mk(x: &mut u32) -> [u32; 2] { *x += 1; [1, 2] }
pub fn p() -> u32 { let mut x = 0; let n = mk(&mut x).len(); let _ = mk(&mut x); mk(&mut x)[0]; x * 10 + n as u32 }
//# dead_after_loop
fn g(a: u32) -> u32 { let mut i = 0u32; while i != a { i = i.wrapping_add(2); if i > 10 { panic!() } } 1 }
pub fn p() -> u32 { g(3) }
//# dead_call
fn bad(a: u32) -> u32 { a - 5 } fn unit(a: u32) { let _ = a - 5; }
pub fn p() -> u32 { unit(7); let _x = bad(1); 1 }
//# const_dead
const C: u32 = 1; const fn k(a: u32) -> u32 { a - 5 }
pub fn p() -> u32 { let _ = k(C); 2 }
//# shl_usize
fn g(a: usize, b: u32) -> u32 { (a << b >> b) as u32 }
pub fn p() -> u32 { g(1, 40) }
//# copy_within_2d
fn g(a: &mut [[u32; 2]; 2]) { let t = a[0]; a[0] = a[1]; a[1] = t; a[0][1] = a[1][0]; let r = &mut a[1]; r[0] = r[1]; }
pub fn p() -> u32 { let mut a = [[1, 2], [3, 4]]; g(&mut a); a[0][0] * 1000 + a[0][1] * 100 + a[1][0] * 10 + a[1][1] }
//# disjoint_elem
pub fn p() -> u32 { let mut a = [(0u32, 0u32), (0, 0)]; let r = &mut a[0].0; a[1].1 = 3; *r = 7; a[0].0 * 10 + a[1].1 }
//# disjoint_elem2
pub fn p() -> u32 { let mut a = [(0u32, 0u32)]; let r = &mut a[0].0; let s = &mut a[0].1; *r = 1; *s = 2; a[0].0 * 10 + a[0].1 }
//# disjoint_elem3
fn g(a: &mut [(u32, u32)]) -> u32 { let r = &mut a[0].0; let v = a[0].1; a[0].1 = 9; *r = v; 0 }
pub fn p() -> u32 { let mut a = [(0u32, 4u32)]; g(&mut a); a[0].0 * 10 + a[0].1 }
//# box_disjoint
struct S { a: u32, b: u32 }
pub fn p() -> u32 { let mut x = Box::new(S { a: 1, b: 2 }); let r = &mut x.a; let s = &mut x.b; *r += 1; *s += *r; x.a * 10 + x.b }
