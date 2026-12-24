// Places, integers, constants, traits, patterns and jumps.
//# mention_idx
fn g(a: &[u32; 2], i: usize) -> u32 { let _ = a[i]; 1 }
pub fn p() -> u32 { g(&[1, 2], 5) }
//# mention_slice
fn g(a: &[u32], i: usize) -> u32 { let _ = a[i]; 1 }
pub fn p() -> u32 { g(&[1, 2], 5) }
//# match_idx
fn g(a: &[u32], i: usize) -> u32 { match a[i] { _ => 1 } }
pub fn p() -> u32 { g(&[1, 2], 5) }
//# ref_idx
fn g(a: &[u32], i: usize) -> u32 { let _r = &a[i]; 1 }
pub fn p() -> u32 { g(&[1, 2], 5) }
//# underscore_assign
fn g(a: &[u32], i: usize) -> u32 { _ = a[i]; 1 }
pub fn p() -> u32 { g(&[1, 2], 5) }
//# stmt_idx
fn g(a: &[u32], i: usize) -> u32 { a[i]; 1 }
pub fn p() -> u32 { g(&[1, 2], 5) }
//# mention_field
fn g(a: &[(u32, u32)], i: usize) -> u32 { let _ = a[i].0; 1 }
pub fn p() -> u32 { g(&[(1, 2)], 5) }
//# pat_wild_tuple
fn g(a: &[(u32, u32)], i: usize) -> u32 { let (_, _) = a[i]; 1 }
pub fn p() -> u32 { g(&[(1, 2)], 5) }
//# len_of_idx
fn g(a: &[[u32; 3]], i: usize) -> u32 { a[i].len() as u32 }
pub fn p() -> u32 { g(&[[1, 2, 3]], 5) }
//# unit_idx
fn g(a: &[()], i: usize) -> u32 { let u = a[i]; 1 }
pub fn p() -> u32 { g(&[()], 5) }
//# unit_idx_write
fn g(a: &mut [()], i: usize) -> u32 { a[i] = (); 1 }
pub fn p() -> u32 { g(&mut [()], 5) }
//# dead_div
fn g(a: u32, b: u32) -> u32 { let _ = a / b; 1 }
pub fn p() -> u32 { g(1, 0) }
//# dead_add
fn g(a: u32, b: u32) -> u32 { let _ = a + b; 1 }
pub fn p() -> u32 { g(u32::MAX, 1) }
//# dead_shl
fn g(a: u32, b: u32) -> u32 { let _ = a << b; 1 }
pub fn p() -> u32 { g(1, 40) }
//# dead_neg
fn g(a: i32) -> u32 { let _ = -a; 1 }
pub fn p() -> u32 { g(i32::MIN) }
//# shl_neg
fn g(a: u32, b: i32) -> u32 { a << b }
pub fn p() -> u32 { g(1, -1) }
//# shl_u128
fn g(a: u32, b: u128) -> u32 { a << b }
pub fn p() -> u32 { g(1, (1u128 << 64) + 1) }
//# shl_i8
fn g(a: i8, b: u8) -> u32 { (a << b) as u32 }
pub fn p() -> u32 { g(65, 1) }
//# shr_i
fn g(a: i64, b: i64) -> u32 { (a >> b) as u32 }
pub fn p() -> u32 { g(-9, 1) }
//# div_min
fn g(a: i32, b: i32) -> u32 { (a / b) as u32 }
pub fn p() -> u32 { g(i32::MIN, -1) }
//# div_neg
fn g(a: i32, b: i32) -> u32 { (a / b) as u32 }
pub fn p() -> u32 { g(-7, 2) }
//# cast_chain
fn g(a: i8) -> u32 { (a as u64 >> 32) as u32 ^ (a as i128 as u16 as u32) ^ (a as usize as u32 >> 3) }
pub fn p() -> u32 { g(-3) }
//# bool_cast
fn g(a: bool) -> u32 { (a as i8 as u32) + (!a as u32) * 4 + ((a ^ true) as u32) * 8 + ((a > false) as u32) * 16 }
pub fn p() -> u32 { g(true) }
//# not_int
fn g(a: i16, b: u8) -> u32 { (!a) as u32 ^ (!b) as u32 }
pub fn p() -> u32 { g(5, 5) }
//# neg_lit
pub fn p() -> u32 { let a = -128i8; let b = -(-127i8); (a as u32) ^ (b as u32) ^ (i128::MIN >> 100) as u32 }
//# cmp_signed
fn g(a: i32, b: i32) -> u32 { (a < b) as u32 + 2 * (a >= b) as u32 + 4 * ((a & b) < 0) as u32 + 8 * ((a | b) == -1) as u32}
pub fn p() -> u32 { g(-1, -5) }
//# const_eval
const A: u32 = { let mut x = 1u32; let mut i = 0; while i < 5 { x = x * 3 + i; i += 1; } x };
const fn f(x: u32) -> u32 { x.wrapping_mul(0x9e3779b9) }
const B: u32 = f(A);
const N: usize = (B % 7) as usize;
pub fn p() -> u32 { let a = [1u32; N]; A ^ B ^ a.len() as u32 }
//# const_mut
const C: [u32; 2] = [1, 2];
fn put(a: &mut [u32; 2]) -> u32 { a[0] += 5; a[0] }
pub fn p() -> u32 { put(&mut C) * 100 + put(&mut C) * 10 + C[0] }
//# const_assign
struct S { x: u32 }
const C: S = S { x: 1 };
pub fn p() -> u32 { C.x = 7; C.x += 1; C.x }
//# promoted
fn g() -> &'static [u32] { &[1, 2, 3] }
fn h() -> &'static u32 { &(4 + 5) }
pub fn p() -> u32 { g()[2] + *h() }
//# assoc_const
trait T { const C: u32; }
struct A; struct B;
impl T for A { const C: u32 = 3; } impl T for B { const C: u32 = 4; }
fn g<X: T>() -> u32 { X::C }
pub fn p() -> u32 { g::<A>() * 10 + g::<B>() + <A as T>::C * 100 }
//# assoc_default
trait T { const C: u32 = 3; fn f(&self) -> u32 { Self::C } }
struct A; struct B;
impl T for A {} impl T for B { const C: u32 = 4; }
pub fn p() -> u32 { A.f() * 10 + B.f() }
//# lazy_const
struct W<const N: u32>;
impl<const N: u32> W<N> { const K: u32 = 10 / N; fn f(b: bool) -> u32 { if b { Self::K } else { 1 } } }
pub fn p() -> u32 { W::<2>::f(true) }
//# supertrait
trait A { fn f(&self) -> u32; } trait B: A { fn f(&self) -> u32; }
struct S; impl A for S { fn f(&self) -> u32 { 1 } } impl B for S { fn f(&self) -> u32 { 2 } }
fn g<X: B>(x: &X) -> u32 { A::f(x) * 10 + B::f(x) }
pub fn p() -> u32 { g(&S) }
//# two_bounds
trait A<T> { fn f(&self) -> u32; }
struct S; impl A<u8> for S { fn f(&self) -> u32 { 1 } } impl A<u16> for S { fn f(&self) -> u32 { 2 } }
fn g<X: A<u8> + A<u16>>(x: &X) -> u32 { <X as A<u16>>::f(x) * 10 + <X as A<u8>>::f(x) }
pub fn p() -> u32 { g(&S) }
//# inherent_vs_trait
trait A { fn f(&self) -> u32; }
struct S { x: u32 } impl A for S { fn f(&self) -> u32 { 1 } } impl S { fn f(&self) -> u32 { 2 } }
fn g<X: A>(x: &X) -> u32 { x.f() }
pub fn p() -> u32 { let s = S { x: 0 }; g(&s) * 10 + s.f() }
//# ref_impl
trait A { fn f(self) -> u32; }
#[derive(Clone, Copy)] struct S { x: u32 } impl A for S { fn f(self) -> u32 { 1 } } impl A for &S { fn f(self) -> u32 { 2 } }
pub fn p() -> u32 { let s = S { x: 0 }; (&s).f() * 10 + s.f() }
//# blanket
trait A { fn f(&self) -> u32; } trait B { fn f(&self) -> u32; }
struct S { x: u32 } impl A for S { fn f(&self) -> u32 { 1 } } impl<X: A> B for X { fn f(&self) -> u32 { A::f(self) + 5 } }
pub fn p() -> u32 { B::f(&S { x: 0 }) }
//# derive_ord
#[derive(PartialEq, Eq, PartialOrd, Ord)] struct S { a: u8, b: i8 }
pub fn p() -> u32 { (S { a: 1, b: -1 } < S { a: 1, b: 0 }) as u32 + 2 * (S { a: 2, b: -1 } > S { a: 1, b: 0 }) as u32 }
//# derive_default
#[derive(Default)] struct S { a: u32, b: bool, c: [u8; 3] }
pub fn p() -> u32 { let s = S::default(); s.a + s.b as u32 + s.c[2] as u32 + 3 }
//# derive_eq_enum
#[derive(PartialEq, Clone, Copy)] enum E { A(u8), B(u8), C }
pub fn p() -> u32 { (E::A(1) == E::B(1)) as u32 + 2 * (E::C == E::C) as u32 + 4 * (E::A(1) != E::A(2)) as u32 }
//# boxes
fn g(b: &mut Box<u32>) { **b += 1; }
pub fn p() -> u32 { let mut b = Box::new(3u32); g(&mut b); let r = &mut *b; *r *= 2; let c = *b; c }
//# box_move
struct S { a: Vec<u32>, b: u32 }
pub fn p() -> u32 { let b = Box::new(S { a: vec![1; 2], b: 5 }); let s = *b; s.b + s.a.len() as u32 }
//# tuple_struct
struct S(u32, u32); struct U(u32);
pub fn p() -> u32 { let mut s = S(1, 2); s.1 += 5; let U(x) = U(4); s.0 * 100 + s.1 * 10 + x }
//# or_pat
fn g(x: (u8, u8)) -> u32 { match x { (1, y) | (y, 1) => y as u32, _ => 9 } }
pub fn p() -> u32 { g((1, 1)) + g((1, 5)) * 10 + g((6, 1)) * 100 + g((2, 2)) * 1000 }
//# or_guard
fn g(x: (u8, u8)) -> u32 { match x { (y, _) | (_, y) if y > 3 => y as u32, _ => 9 } }
pub fn p() -> u32 { g((1, 5)) + 10 * g((7, 5)) }
//# guard_mut
fn bump(x: &mut u32) -> bool { *x += 1; false }
fn g(a: u8) -> u32 { let mut c = 0; match a { 1 | 2 if bump(&mut c) => 0, 1..=3 if bump(&mut c) => 0, _ => c } }
pub fn p() -> u32 { g(1) * 100 + g(3) * 10 + g(7) }
//# ranges
fn g(a: i8) -> u32 { match a { i8::MIN..=-1 => 1, 0 => 2, 1..10 => 3, 10.. => 4 } }
pub fn p() -> u32 { g(-128) * 1000 + g(9) * 100 + g(10) * 10 + g(0) }
//# bind_at
fn g(a: Option<u32>) -> u32 { match a { x @ Some(y) if y > 2 => y + x.is_some() as u32, Some(y @ (0 | 1)) => y + 20, _ => 7 } }
pub fn p() -> u32 { g(Some(3)) * 100 + g(Some(1)) + g(None) }
//# label_block
fn g(a: u32) -> u32 { let x = 'b: { if a > 2 { break 'b 5; } 6 }; x }
pub fn p() -> u32 { g(3) * 10 + g(1) }
//# break_value
fn g(a: u32) -> u32 { let mut i = 0; let x = loop { i += 1; if i > a { break i * 2; } }; x + i }
pub fn p() -> u32 { g(3) }
//# outer_break
pub fn p() -> u32 { let mut s = 0; let mut i = 0; 'o: while i < 4 { let mut j = 0; while j < 4 { if j == 2 { i += 1; continue 'o; } if i == 3 { break 'o; } s += 1; j += 1; } } s }
//# loop_ret
fn g(a: &mut [u32]) -> u32 { let mut i = 0; while i < a.len() { a[i] += 1; if a[i] > 3 { return i as u32; } i += 1; } 99 }
pub fn p() -> u32 { let mut a = [1, 3, 5]; let r = g(&mut a); r * 1000 + a[0] * 100 + a[1] * 10 + a[2] }
//# zero_arr
fn bump(x: &mut u32) -> u32 { *x += 1; *x }
pub fn p() -> u32 { let mut c = 0; let a = [bump(&mut c); 0]; let b = [bump(&mut c); 1]; c * 10 + a.len() as u32 + b[0] }
//# slice_pat
fn g(a: &[u32]) -> u32 { match a { [] => 0, [x] => *x, [x, .., y] => x * 10 + y } }
pub fn p() -> u32 { g(&[1, 2, 3]) + g(&[4]) * 100 }
//# arr_pat
pub fn p() -> u32 { let [a, b, ..] = [1u32, 2, 3]; let mut t = [4u32, 5]; let [x, y] = &mut t; *x += 1; *y += 2; a + b * 10 + t[0] * 100 + t[1] * 1000 }
//# destructure_assign
pub fn p() -> u32 { let (mut a, mut b) = (1u32, 2u32); (a, b) = (b, a + b); [a, b] = [b, a]; a * 10 + b }
//# for_range
pub fn p() -> u32 { let mut s = 0; for i in 0..4u32 { s = s * 2 + i; } s }
