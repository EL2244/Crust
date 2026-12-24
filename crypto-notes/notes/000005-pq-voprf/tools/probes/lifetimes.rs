// Lifetimes, bounds and const parameters; loops that carry references.
//# lt_order_plain
fn g<'b, 'a>(x: &'a mut u32, y: &'b mut u32) { *x = 1; *y = 2; }
pub fn p() -> u32 { let (mut a, mut b) = (0, 0); g(&mut a, &mut b); a * 10 + b }
//# lt_order_trait
trait T { fn f<'b, 'a>(&self, x: &'a mut u32, y: &'b mut u32); }
struct S { z: u32 } impl T for S { fn f(&self, x: &mut u32, y: &mut u32) { *x = 1; *y = 2; } }
fn g<X: T>(s: &X) -> u32 { let (mut a, mut b) = (0, 0); s.f(&mut a, &mut b); a * 10 + b }
pub fn p() -> u32 { g(&S { z: 0 }) }
//# lt_order_impl
trait T { fn f(&self, x: &mut u32, y: &mut u32); }
struct S { z: u32 } impl T for S { fn f<'c, 'b, 'a>(&'c self, x: &'a mut u32, y: &'b mut u32) { *x = 1; *y = 2; } }
fn g<X: T>(s: &X) -> u32 { let (mut a, mut b) = (0, 0); s.f(&mut a, &mut b); a * 10 + b }
pub fn p() -> u32 { g(&S { z: 0 }) }
//# lt_order_mixed
trait T { fn f<'a>(x: &mut u32, y: &'a mut u32); }
struct S { z: u32 } impl T for S { fn f(x: &mut u32, y: &mut u32) { *x = 1; *y = 2; } }
fn g<X: T>() -> u32 { let (mut a, mut b) = (0, 0); X::f(&mut a, &mut b); a * 10 + b }
pub fn p() -> u32 { g::<S>() }
//# lt_group
trait T { fn f<'a, 'b>(x: &'a mut u32, y: &'b mut u32, z: &'a mut u32); }
struct S { z: u32 } impl T for S { fn f(x: &mut u32, y: &mut u32, z: &mut u32) { *x = 1; *y = 2; *z = 3; } }
fn g<X: T>() -> u32 { let (mut a, mut b, mut c) = (0, 0, 0); X::f(&mut a, &mut b, &mut c); a * 100 + b * 10 + c }
pub fn p() -> u32 { g::<S>() }
//# clause_order_box
trait T<A> { fn f(&self) -> u32; }
struct S { z: u32 } impl T<u8> for S { fn f(&self) -> u32 { 1 } } impl T<Box<u8>> for S { fn f(&self) -> u32 { 2 } }
trait M { fn m<A: T<u8> + T<Box<u8>>>(a: &A) -> u32; }
struct K { z: u32 } impl M for K { fn m<A: T<Box<u8>> + T<u8>>(a: &A) -> u32 { <A as T<u8>>::f(a) } }
fn g<X: M>() -> u32 { X::m(&S { z: 0 }) }
pub fn p() -> u32 { g::<K>() }
//# clause_order_where
trait T { fn f(&self) -> u32; }
struct S { z: u32 } impl T for S { fn f(&self) -> u32 { 1 } } impl T for Box<S> { fn f(&self) -> u32 { 2 } }
trait M { fn m<A>(a: &A) -> u32 where A: T, Box<A>: T; }
struct K { z: u32 } impl M for K { fn m<A>(a: &A) -> u32 where Box<A>: T, A: T { a.f() } }
fn g<X: M>() -> u32 { X::m(&S { z: 0 }) }
pub fn p() -> u32 { g::<K>() }
//# outlives_ret
fn g<'a: 'b, 'b>(x: &'a mut u32, y: &'b mut u32, c: bool) -> &'b mut u32 { if c { x } else { y } }
pub fn p() -> u32 { let (mut a, mut b) = (1, 2); *g(&mut a, &mut b, true) = 7; a * 10 + b }
//# outlives_where
fn g<'a, 'b>(x: &'a mut u32) -> &'b mut u32 where 'a: 'b { x }
pub fn p() -> u32 { let mut a = 1; *g(&mut a) = 7; a }
//# implied
fn g<'a, 'b>(x: &'a mut u32, _w: &'b &'a u32) -> &'b mut u32 { x }
pub fn p() -> u32 { let mut a = 1; let z = 0; let r = &z; *g(&mut a, &r) = 7; a }
//# nested_ret
fn g<'a, 'b>(x: &'b mut &'a mut u32) -> &'b mut u32 { **x += 1; *x }
pub fn p() -> u32 { let mut a = 1; let mut r = &mut a; *g(&mut r) *= 3; *r += 1; a }
//# nested_retarget
fn g<'a>(x: &mut &'a mut u32, y: &'a mut u32) { **x += 1; *x = y; }
pub fn p() -> u32 { let (mut a, mut b) = (1, 2); let mut r = &mut a; g(&mut r, &mut b); *r += 5; a * 10 + b }
//# shared_of_mut
fn g(x: &&mut u32) -> u32 { **x }
pub fn p() -> u32 { let mut a = 1; let r = &mut a; *r += 1; let v = g(&r); *r += 1; v * 10 + a }
//# assoc_mut
trait T<'a> { type O; fn f(x: &'a mut u32) -> Self::O; fn h(o: Self::O); }
struct S { z: u32 } impl<'a> T<'a> for S { type O = &'a mut u32; fn f(x: &'a mut u32) -> &'a mut u32 { x } fn h(o: &'a mut u32) { *o = 7; } }
fn g<'a, X: T<'a>>(x: &'a mut u32) { X::h(X::f(x)) }
pub fn p() -> u32 { let mut a = 1; g::<S>(&mut a); a }
//# opaque_mut
fn mk(x: &mut u32) -> (impl Sized + '_, u32) { (x, 1) }
pub fn p() -> u32 { let mut a = 1; let v = mk(&mut a).1; a * 10 + v }
//# trait_lt_param
trait T<'a> { fn f(x: &'a mut u32); }
struct S { z: u32 } impl<'a> T<'a> for S { fn f(x: &'a mut u32) { *x = 7; } }
fn g<'a, X: T<'a>>(x: &'a mut u32) { X::f(x) }
pub fn p() -> u32 { let mut a = 1; g::<S>(&mut a); a }
//# trait_hrtb
trait T<'a> { fn f(x: &'a mut u32); }
struct S { z: u32 } impl<'a> T<'a> for S { fn f(x: &'a mut u32) { *x += 7; } }
fn g<X: for<'a> T<'a>>(x: &mut u32) { X::f(x); X::f(x); }
pub fn p() -> u32 { let mut a = 1; g::<S>(&mut a); a }
//# impl_lt_param
struct S<'a> { r: &'a u32 } impl<'a> S<'a> { fn f(&self, x: &'a mut u32) { *x = *self.r; } }
pub fn p() -> u32 { let z = 5; let mut a = 1; S { r: &z }.f(&mut a); a }
//# static_mut_arg
fn g(x: &'static mut [u32]) -> u32 { x.len() as u32 }
pub fn p() -> u32 { g(&mut []) }
//# refine_ret
trait T { fn f<'a>(x: &'a mut u32, y: &'a mut u32) -> &'a mut u32; }
struct S { z: u32 } impl T for S { fn f<'a>(x: &'a mut u32, y: &'a mut u32) -> &'a mut u32 { *x = 3; y } }
fn g<X: T>() -> u32 { let (mut a, mut b) = (0, 0); *X::f(&mut a, &mut b) = 4; a * 10 + b }
pub fn p() -> u32 { g::<S>() }
//# alias_mut
type M<'a> = &'a mut u32;
struct H<'a> { m: M<'a>, k: u32 }
fn g(h: H) -> u32 { *h.m = 7; h.k }
pub fn p() -> u32 { let mut a = 1; let v = g(H { m: &mut a, k: 2 }); a * 10 + v }
//# mem_replace_ref
pub fn p() -> u32 { let a = 1u32; let b = 2u32; let mut r = &a; let o = core::mem::replace(&mut r, &b); *o * 10 + *r }
//# default_override
trait T { fn f(&self) -> u32 { self.g() + 1 } fn g(&self) -> u32 { 1 } }
struct S { z: u32 } impl T for S { fn g(&self) -> u32 { 5 } } struct R { z: u32 } impl T for R { fn f(&self) -> u32 { 9 } }
fn k<X: T>(x: &X) -> u32 { x.f() * 10 + x.g() }
pub fn p() -> u32 { k(&S { z: 0 }) * 100 + k(&R { z: 0 }) }
//# ne_override
#[derive(PartialEq)] struct S { a: u8 }
fn k<X: PartialEq>(x: &X, y: &X) -> u32 { (x != y) as u32 * 10 + (x == y) as u32 }
pub fn p() -> u32 { k(&S { a: 1 }, &S { a: 2 }) * 100 + k(&3u8, &3u8) }
//# diamond
trait A { fn f(&self) -> u32; } trait B: A {} trait C: A {}
struct S { z: u32 } impl A for S { fn f(&self) -> u32 { 4 } } impl B for S {} impl C for S {}
fn g<X: B + C>(x: &X) -> u32 { x.f() }
pub fn p() -> u32 { g(&S { z: 0 }) }
//# env_shadows_impl
trait A<T> { fn f(&self) -> u32; } struct S { z: u32 }
impl A<u8> for S { fn f(&self) -> u32 { 1 } } impl A<u16> for S { fn f(&self) -> u32 { 2 } }
fn g<T>(x: &S) -> u32 where S: A<T> { <S as A<_>>::f(x) * 10 + <S as A<u8>>::f(x) }
pub fn p() -> u32 { g::<u16>(&S { z: 0 }) }
//# const_generic_order
fn g<const A: u32, T: Copy, const B: u32>(x: T) -> u32 { A * 10 + B }
struct S<const A: u32, const B: u32> { z: u32 } impl<const B: u32, const A: u32> S<A, B> { fn f(&self) -> u32 { A * 10 + B } }
pub fn p() -> u32 { g::<1, u8, 2>(0) * 100 + S::<3, 4> { z: 0 }.f() }
//# impl_param_order
trait T { fn f(&self) -> u32; } struct S<const A: u32, const B: u32> { z: u32 }
impl<const B: u32, const A: u32> T for S<A, B> { fn f(&self) -> u32 { A * 10 + B } }
fn g<X: T>(x: &X) -> u32 { x.f() }
pub fn p() -> u32 { g(&S::<3, 4> { z: 0 }) }
//# const_bool_generic
fn g<const B: bool>() -> u32 { if B { 1 } else { 2 } }
pub fn p() -> u32 { g::<true>() * 10 + g::<{ 1 > 2 }>() }
//# inline_const
fn g<const N: u32>() -> u32 { const { N + 1 } }
pub fn p() -> u32 { g::<2>() + const { 3 * 4 } }
//# const_ref
const A: &[u32] = &[1, 2, 3]; const B: &u32 = &A[1]; const C: (u32, Option<u32>) = (4, Some(5));
pub fn p() -> u32 { match C { (x, Some(y)) => A[2] + *B * 10 + x * 100 + y * 1000, _ => 0 } }
//# const_pat
const K: (u8, bool) = (1, true); const O: Option<u8> = Some(2);
fn g(x: (u8, bool), o: Option<u8>) -> u32 { (match x { K => 1, _ => 2 }) * 10 + match o { O => 1, _ => 2 } }
pub fn p() -> u32 { g((1, true), Some(3)) * 100 + g((1, false), Some(2)) }
//# repeat_const_vec
const E: Vec<u32> = Vec::new();
pub fn p() -> u32 { let mut a = [E; 2]; a[0].push(1); a[0].len() as u32 * 10 + a[1].len() as u32 }
//# drop_order_move
pub fn p() -> u32 { let mut v = vec![1u32; 2]; let w = v; v = vec![2u32; 3]; let t = (w, v); let (a, b) = t; a.len() as u32 * 10 + b[0] }
//# partial_move
struct S { a: Vec<u32>, b: Vec<u32> }
pub fn p() -> u32 { let mut s = S { a: vec![1; 1], b: vec![2; 2] }; let x = s.a; s.a = vec![3; 3]; s.b[0] = x[0]; s.a.len() as u32 * 10 + s.b[0] }
//# bool_match
fn g(a: bool, b: bool) -> u32 { match (a, b) { (true, false) | (false, true) => 1, (true, _) => 2, _ => 3 } }
pub fn p() -> u32 { g(true, false) * 1000 + g(false, true) * 100 + g(true, true) * 10 + g(false, false) }
//# deep_if_join
fn g(a: u32) -> u32 { let mut x = 0; let mut y = 1; if a > 1 { if a > 2 { x = 1; } else { y = 2; } if a > 3 { return 77; } } else if a == 1 { y = x; x = 4; } x * 10 + y }
pub fn p() -> u32 { g(0) * 1000000 + g(1) * 10000 + g(2) * 100 + g(3) + g(4) }
//# loop_in_if_join
fn g(a: &mut [u32], c: bool) -> u32 { let mut s = 0; let r = &mut a[0]; if c { let mut i = 0; while i < 2 { *r += 1; s += *r; i += 1; } } *r += 10; s }
pub fn p() -> u32 { let mut a = [1]; let v = g(&mut a, true); v * 100 + a[0] }
//# loop_inv_copy
pub fn p() -> u32 { let mut a = 1u32; let mut b = a; let mut i = 0; while i < 3 { a += 1; if i == 1 { b += 10; } i += 1; } a * 100 + b }
//# loop_same_init
pub fn p() -> u32 { let z = 2u32; let mut a = z; let mut b = z; let mut i = 0; while i < 3 { let t = a; a = b + 1; b = t * 2; i += 1; } a * 100 + b + z }
//# loop_shared_same
fn g(x: &u32, y: &u32) -> u32 { let mut a = x; let mut b = x; let mut i = 0; while i < 2 { a = b; b = y; i += 1; } *a * 10 + *b }
pub fn p() -> u32 { g(&1, &2) }
//# loop_shared_once
fn g(x: &u32, y: &u32) -> u32 { let mut a = x; let mut s = 0; let mut i = 0; while i < 3 { s = s * 10 + *a; a = y; i += 1; } s }
pub fn p() -> u32 { g(&1, &2) }
//# loop_shared_struct
struct C<'a> { s: &'a [u32], i: usize }
fn g(a: &[u32], b: &[u32]) -> u32 { let mut c = C { s: a, i: 0 }; let mut t = 0; while c.i < 3 { t = t * 10 + c.s[0]; c.s = b; c.i += 1; } t }
pub fn p() -> u32 { g(&[1], &[2]) }
//# loop_enum_state
enum E { A, B(u32) }
pub fn p() -> u32 { let mut e = E::A; let mut i = 0; let mut s = 0; while i < 3 { s = s * 10 + match e { E::A => 1, E::B(x) => x }; e = E::B(i + 5); i += 1; } s }
//# loop_tuple_state
pub fn p() -> u32 { let mut t = (1u32, 2u32); let mut i = 0; while i < 3 { t = (t.1, t.0 + t.1); i += 1; } t.0 * 100 + t.1 }
