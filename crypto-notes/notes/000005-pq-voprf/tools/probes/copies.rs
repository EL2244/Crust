// Copies of a value that then change apart; references into their own tuple; arrays and vectors.
//# copy_bool_loop
fn flip(a: &mut bool) { *a = !*a; }
fn f1(s: &mut bool, n: u32) { let mut a = *s; let mut i = 0; while i < n { flip(&mut a); i += 1; } *s = a; }
pub fn p() -> u32 { let mut s = false; f1(&mut s, 3); s as u32 }
//# copy_int_loop
fn inc(a: &mut u32) { *a += 1; }
fn f2(s: &mut u32, n: u32) { let mut a = *s; let mut i = 0; while i < n { inc(&mut a); i += 1; } *s = a; }
pub fn p() -> u32 { let mut s = 5; f2(&mut s, 3); s }
//# copy_cond_loop
fn inc(a: &mut u32) { *a += 1; }
fn f3(s: &mut u32) { let mut a = *s; while a < 9 { inc(&mut a); } *s = a; }
pub fn p() -> u32 { let mut s = 5; f3(&mut s); s }
//# copy_and_source
fn inc(a: &mut u32) { *a += 1; }
fn f4(s: &mut u32) -> u32 { let a = *s; let mut b = a; while b < 9 { inc(&mut b); inc(s); } a * 10000 + b * 100 + *s }
pub fn p() -> u32 { let mut s = 5; f4(&mut s) }
//# copy_two_vars
fn f5(x: u32) -> u32 { let mut a = x; let mut b = x; let mut i = 0; while i < 3 { a += 1; b += 2; i += 1; } a * 100 + b + x * 10000 }
pub fn p() -> u32 { f5(4) }
//# copy_two_swap
fn f6(x: u32) -> u32 { let mut a = x; let mut b = x; let mut i = 0; while i < 3 { let t = a; a = b + 1; b = t; i += 1; } a * 100 + b }
pub fn p() -> u32 { f6(4) }
//# copy_array
fn f7(s: &mut [u32; 2]) -> u32 { let mut a = *s; let mut i = 0; while i < 2 { a[i] += s[1 - i]; s[i] += 1; i += 1; } a[0] * 1000 + a[1] * 100 + s[0] * 10 + s[1] }
pub fn p() -> u32 { let mut s = [1, 2]; f7(&mut s) }
//# copy_struct
#[derive(Clone, Copy)] pub struct P { pub a: u32, pub b: u32 }
fn f8(p: &mut P) -> u32 { let q = *p; let mut r = q; while r.a < 5 { r.a += 1; p.b += 1; } *p = P { a: r.a, b: p.b + q.b }; p.a * 100 + p.b }
pub fn p() -> u32 { let mut p = P { a: 2, b: 3 }; f8(&mut p) }
//# copy_option
fn f9(o: Option<u32>) -> u32 { let c = o; let mut d = o; let mut i = 0; while i < 2 { d = match d { Some(x) => Some(x + 1), None => Some(0) }; i += 1; } match (c, d) { (Some(x), Some(y)) => x * 10 + y, (None, Some(y)) => 100 + y, _ => 0 } }
pub fn p() -> u32 { f9(Some(3)) * 1000 + f9(None) }
//# copy_flag
fn g1(b: bool) -> u32 { let mut c = b; let mut i = 0; let mut s = 0; while i < 3 { if c { s += 1; } else { s += 10; } if b { s += 100; } c = !c; i += 1; } s }
pub fn p() -> u32 { g1(true) * 1000 + g1(false) }
//# copy_branch
fn inc(a: &mut u32) { *a += 1; }
fn g2(s: &mut u32, c: bool) -> u32 { let mut a = *s; if c { inc(&mut a); } else { inc(s); } a * 10 + *s }
pub fn p() -> u32 { let mut s = 1; let x = g2(&mut s, true); let y = g2(&mut s, false); x * 100 + y }
//# copy_lo_hi
fn g3(x: u32, n: u32) -> u32 { let mut lo = x; let mut hi = x; let mut i = 0; while i < n { if i % 2 == 0 { lo = i; } else { hi = lo; } i += 1; } lo * 10 + hi }
pub fn p() -> u32 { g3(7, 0) * 10000 + g3(7, 1) * 100 + g3(7, 4) }
//# copy_nested_loops
fn g4(x: u32) -> u32 { let mut a = x; let mut b = x; let mut i = 0; while i < 2 { let mut j = 0; while j < 2 { a += b; j += 1; } b = a; i += 1; } a * 100 + b + x }
pub fn p() -> u32 { g4(1) }
//# copy_until
fn flip(a: &mut bool) { *a = !*a; }
fn g5(s: &mut bool) { let mut a = *s; while !a { flip(&mut a); } *s = a; }
pub fn p() -> u32 { let mut s = false; g5(&mut s); s as u32 }
//# shared_bool_field
pub struct SharedBool { pub value: bool }
fn sb(k: &SharedBool, x: u32, y: u32) -> u32 { let f = if k.value { x } else { y }; if x >= f { 1 } else { 0 } }
pub fn p() -> u32 { sb(&SharedBool { value: false }, 1, 2) + 10 * sb(&SharedBool { value: true }, 1, 2) }
//# shared_int_match
fn si(n: &u8, x: u32, y: u32) -> u32 { let m = *n; let f = match m { 0 => x, _ => y }; if x >= f { 1 } else { 0 } }
pub fn p() -> u32 { si(&0, 1, 2) + 10 * si(&3, 1, 2) }
//# copied_condition
fn cp(b: bool, x: u32) -> u32 { let c = b; let mut y = x; if c { y += 1; } if b { y += 10; } else { y += 100; } y }
pub fn p() -> u32 { cp(true, 1) * 1000 + cp(false, 1) }
//# self_ref_tuple
pub fn p() -> u32 { let y = (0u32, 0u32); let mut x = ((1u32, 2u32), &y); x.1 = &x.0; let xr = &x; let r = &(*(*xr).1).1; *r * 10 + xr.1.0 }
//# self_ref_call
fn from_input<'a>(x: &'a ((u32, u32), &'a (u32, u32))) -> &'a u32 { &(*x.1).1 }
pub fn p() -> u32 { let y = (0, 0); let mut x = ((1, 2), &y); x.1 = &x.0; *from_input(&x) }
//# self_ref_twice
pub fn p() -> u32 { let y = (7u32, 8u32); let mut x = ((1u32, 2u32), &y); let a = x.1.1; x.1 = &x.0; let b = x.1.1; a * 10 + b }
//# vec_list
pub fn p() -> u32 { let v = alloc::vec![3u32, 3, 3]; v.len() as u32 * 10 + v[2] }
//# promoted_arrays
const K: [u32; 3] = [4, 5, 6];
pub fn p() -> u32 { let r: &[u32; 3] = &[1, 2, 3]; let s = &K; r[2] * 10 + s[1] }
//# array_rest
fn tail(a: &[u32; 4]) -> u32 { let [x, rest @ ..] = a; *x * 10 + rest.len() as u32 }
pub fn p() -> u32 { tail(&[1, 2, 3, 4]) }
//# slice_ends
fn ends(a: &[u32]) -> u32 { match a { [x, .., y] => *x * 10 + *y, [x] => *x, [] => 0 } }
pub fn p() -> u32 { ends(&[1, 2, 3]) * 100 + ends(&[9]) }
//# or_variants
#[derive(Clone, Copy)] pub enum E { A, B, C }
fn m(e: E) -> u32 { match e { E::A | E::C => 1, E::B => 2 } }
pub fn p() -> u32 { m(E::A) * 100 + m(E::B) * 10 + m(E::C) }
//# vec_in_loop
fn lr(n: u32) -> u32 { let mut i = 0; let mut s = 0; while i < n { let v = alloc::vec![i; 2]; if i == 3 { s += v[0]; } else { s += 1; } i += 1; } s }
pub fn p() -> u32 { lr(5) }
//# nested_return
fn nest(n: u32) -> u32 { let mut i = 0; while i < n { let mut j = 0; while j < n { if i * j == 6 { return i * 10 + j; } j += 1; } i += 1; } 0 }
pub fn p() -> u32 { nest(5) }
//# derive_ord_copy
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)] pub struct F { pub a: u32 }
pub fn p() -> u32 { let (x, y) = (F { a: 1 }, F { a: 1 }); (x <= y) as u32 * 10 + (x > y) as u32 }
//# le_bytes_signed
pub fn p() -> u32 { let b = (-2i16).to_le_bytes(); b[0] as u32 }
//# const_ref_const
const A: u32 = 7; const B: &u32 = &A;
pub fn p() -> u32 { *B + 1 }
//# assoc_const_sum
const A: u32 = 7; const B: &u32 = &A;
pub trait T { const C: u32; } pub struct S; impl T for S { const C: u32 = 3 + A; }
pub fn p() -> u32 { <S as T>::C }
//# box_reborrow
fn bx(b: alloc::boxed::Box<(u32, u32)>) -> u32 { let r = &*b; r.0 * 10 + b.1 }
pub fn p() -> u32 { bx(alloc::boxed::Box::new((1, 2))) }
