// Mutable and shared borrows, order of evaluation, shadowed names, enums.
//# nested_mut
fn g(x: &mut &mut u32) { **x += 1; }
pub fn p() -> u32 { let mut a = 1; let mut r = &mut a; g(&mut r); *r += 10; a }
//# nested_swap
fn g<'a>(x: &mut &'a u32, y: &'a u32) { *x = y; }
pub fn p() -> u32 { let a = 1; let b = 2; let mut r = &a; g(&mut r, &b); *r }
//# arr_of_mut
pub fn p() -> u32 { let (mut a, mut b) = (1u32, 2u32); let t = [&mut a, &mut b]; *t[1] += 5; *t[0] += 1; a * 10 + b }
//# arr_of_mut_fn
fn g(t: [&mut u32; 2]) { *t[0] = 7; }
pub fn p() -> u32 { let (mut a, mut b) = (1u32, 2u32); g([&mut a, &mut b]); a * 10 + b }
//# slice_of_mut
fn g(t: &mut [&mut u32]) { *t[1] = 7; }
pub fn p() -> u32 { let (mut a, mut b) = (1u32, 2u32); g(&mut [&mut a, &mut b]); a * 10 + b }
//# tuple_mut_arg
fn g(t: (&mut u32, &mut u32)) { *t.1 = 7; *t.0 += 1; }
pub fn p() -> u32 { let (mut a, mut b) = (1u32, 2u32); g((&mut a, &mut b)); a * 10 + b }
//# ret_choose
fn g<'a>(c: bool, x: &'a mut u32, y: &'a mut u32) -> &'a mut u32 { if c { x } else { y } }
pub fn p() -> u32 { let (mut a, mut b) = (1u32, 2u32); *g(false, &mut a, &mut b) = 7; *g(true, &mut a, &mut b) += 1; a * 10 + b }
//# ret_elided
fn g(x: &mut [u32; 3], i: usize) -> &mut u32 { x[0] += 1; &mut x[i] }
pub fn p() -> u32 { let mut a = [1, 2, 3]; let r = g(&mut a, 0); *r *= 3; let _ = g(&mut a, 1); let v = *g(&mut a, 2); a[0] * 100 + a[1] * 10 + v }
//# ret_shared_from_mut
fn g(x: &mut [u32; 3]) -> &u32 { x[1] += 1; &x[1] }
pub fn p() -> u32 { let mut a = [1, 2, 3]; let v = *g(&mut a); let w = *g(&mut a); v * 100 + w * 10 + a[1] }
//# ret_tuple_mut
fn g(x: &mut (u32, u32)) -> (&mut u32, &u32) { x.1 += 1; (&mut x.0, &x.1) }
pub fn p() -> u32 { let mut a = (1, 2); let (r, s) = g(&mut a); *r += *s; a.0 * 10 + a.1 }
//# ret_tuple_swap
fn g(x: &mut (u32, u32)) -> (&mut u32, &mut u32) { (&mut x.1, &mut x.0) }
pub fn p() -> u32 { let mut a = (1, 2); let (r, _) = g(&mut a); *r = 9; let (_, s) = g(&mut a); *s += 3; a.0 * 10 + a.1 }
//# ret_static
fn g(x: &mut u32) -> &'static u32 { *x += 1; &5 }
pub fn p() -> u32 { let mut a = 1; let r = g(&mut a); a += 1; a * 10 + *r }
//# ret_empty_mut
fn g(x: &mut [u32], c: bool) -> &mut [u32] { if c { &mut [] } else { x } }
pub fn p() -> u32 { let mut a = [1, 2]; let n = g(&mut a, true).len(); g(&mut a, false)[0] = 5; n as u32 * 100 + a[0] * 10 + a[1] }
//# reassign_mut
pub fn p() -> u32 { let (mut a, mut b) = (1u32, 2u32); let mut r = &mut a; *r += 1; r = &mut b; *r += 5; a * 10 + b }
//# loop_cursor
fn g(mut s: &mut [u32]) { while s.len() > 1 { s[0] += s[1]; let (_, t) = s.split_at_mut(1); s = t; } }
pub fn p() -> u32 { let mut a = [1, 2, 3]; g(&mut a); a[0] * 100 + a[1] * 10 + a[2] }
//# loop_shared_cursor
fn g(a: &[u32], b: &[u32]) -> u32 { let mut s = a; let mut i = 0; let mut t = 0; while i < 3 { t = t * 10 + s[0]; s = if i % 2 == 0 { b } else { a }; i += 1; } t * 10 + s[0] }
pub fn p() -> u32 { g(&[1], &[2]) }
//# loop_shared_local
pub fn p() -> u32 { let a = 1u32; let b = 2u32; let mut r = &a; let mut q = &b; let mut i = 0; let mut t = 0; while i < 3 { t = t * 10 + *r; let z = r; r = q; q = z; i += 1; } t * 10 + *q }
//# loop_shared_max
fn g(a: &[u32]) -> u32 { let mut best = &a[0]; let mut i = 1; while i < a.len() { if a[i] > *best { best = &a[i]; } i += 1; } *best }
pub fn p() -> u32 { g(&[1, 7, 3]) }
//# loop_mut_swap
pub fn p() -> u32 { let (mut a, mut b) = (1u32, 2u32); let mut r = &mut a; let mut q = &mut b; let mut i = 0; while i < 3 { *r = *r * 10 + i; let z = r; r = q; q = z; i += 1; } a * 1000 + b }
//# loop_mem_swap
pub fn p() -> u32 { let mut a = vec![1u32; 1]; let mut b = vec![2u32; 1]; let mut i = 0; while i < 3 { a[0] = a[0] * 10 + i; core::mem::swap(&mut a, &mut b); i += 1; } a[0] * 1000 + b[0] }
//# join_mut
fn g(c: bool) -> u32 { let (mut a, mut b) = (1u32, 2u32); let r = if c { &mut a } else { &mut b }; *r += 5; a * 10 + b }
pub fn p() -> u32 { g(true) * 100 + g(false) }
//# join_shared
fn g(c: bool) -> u32 { let (mut a, b) = (1u32, 2u32); let r = if c { &a } else { &b }; let v = *r; a += 3; v * 10 + a }
pub fn p() -> u32 { g(true) * 100 + g(false) }
//# join_field
struct S { a: u32, b: u32 }
fn g(s: &mut S, c: u8) { let r = match c { 0 => &mut s.a, 1 => &mut s.b, _ => { s.a = 9; &mut s.b } }; *r += 1; if c > 0 { s.a += 1; } }
pub fn p() -> u32 { let mut s = S { a: 1, b: 1 }; g(&mut s, 0); g(&mut s, 1); let t = s.a * 10 + s.b; g(&mut s, 2); t * 1000 + s.a * 10 + s.b }
//# two_phase
struct S { a: u32 } impl S { fn add(&mut self, x: u32) -> u32 { self.a += x; self.a } fn get(&self) -> u32 { self.a } }
pub fn p() -> u32 { let mut s = S { a: 2 }; let x = s.add(s.get() * 3); let y = s.add(s.a); x * 100 + y }
//# two_phase_vec
pub fn p() -> u32 { let mut v = vec![1u32; 2]; v.push(v[0] + v.len() as u32); let n = v.len(); v[n - 1] += v[0]; v.resize(v.len() + 1, v[2]); v[3] }
//# assignop_self
pub fn p() -> u32 { let mut x = 1u32; x += { x = 5; 2 }; let mut a = [1u32, 2]; let mut i = 0; a[i] += { i = 1; 10 }; x * 10000 + a[0] * 100 + a[1] }
//# assign_idx_order
fn bump(x: &mut usize) -> usize { *x += 1; *x }
pub fn p() -> u32 { let mut a = [0u32; 4]; let mut i = 0; a[bump(&mut i)] = bump(&mut i) as u32; a[1] * 10 + a[2] }
//# vec_idx_order
fn bump(x: &mut usize) -> usize { *x += 1; *x }
pub fn p() -> u32 { let mut a = vec![0u32; 4]; let mut i = 0; a[bump(&mut i)] = bump(&mut i) as u32; a[bump(&mut i)] += bump(&mut i) as u32 - 3; a[1] * 100 + a[2] * 10 + a[3] }
//# nested_idx_mod
pub fn p() -> u32 { let a = [[1u32, 2], [3, 4]]; let mut i = 0; let v = a[i][{ i = 1; 1 }]; v * 10 + i as u32 }
//# nested_idx_write
pub fn p() -> u32 { let mut a = [[1u32, 2], [3, 4]]; let mut i = 0; a[i][{ i = 1; 1 }] = 9; a[0][1] * 10 + a[1][1] }
//# idx_self_write
pub fn p() -> u32 { let mut a = [1u32, 2]; let v = a[{ a[0] = 5; 0 }]; a[{ a[1] = 7; 0 }] += 1; v * 100 + a[0] * 10 + a[1] }
//# struct_base
struct S { a: u32, b: u32, c: u32 }
fn mk(x: &mut u32) -> S { *x += 1; S { a: *x, b: *x, c: *x } }
fn bump(x: &mut u32) -> u32 { *x *= 3; *x }
pub fn p() -> u32 { let mut x = 1; let s = S { c: bump(&mut x), a: bump(&mut x), ..mk(&mut x) }; s.a * 10000 + s.b * 100 + s.c }
//# struct_base_place
#[derive(Clone, Copy)] struct S { a: u32, b: u32 }
pub fn p() -> u32 { let mut s = S { a: 1, b: 2 }; let t = S { a: { s.b = 7; 3 }, ..s }; t.a * 10 + t.b }
//# struct_with
#[derive(Clone, Copy)] struct S { a: u32, b: u32, c: u32 }
fn g(s: S, t: S) -> S { S { a: s.b, b: s.a, c: t.c } }
fn h(s: S, t: S) -> S { S { a: t.a, b: s.b, c: s.c } }
pub fn p() -> u32 { let s = S { a: 1, b: 2, c: 3 }; let t = S { a: 4, b: 5, c: 6 }; let u = g(s, t); let v = h(s, t); u.a * 100000 + u.b * 10000 + u.c * 1000 + v.a * 100 + v.b * 10 + v.c }
//# names_clash
fn g(x: u32, x1: u32, i: u32, i1: u32) -> u32 { let x = x + 1; let i = i + x; let x = x * x1; let i2 = i * i1; let b = x > 3; let b1 = i2 > 100; x * 1000 + x1 * 100 + i + i1 + i2 + b as u32 + b1 as u32 }
pub fn p() -> u32 { g(1, 2, 3, 4) }
//# names_back
fn g(a: &mut [u32], index_mut_back: u32, s: u32) -> u32 { let r = &mut a[0]; *r += index_mut_back; let a1 = s; a[1] = a1; index_mut_back + a1 }
pub fn p() -> u32 { let mut a = [1, 2]; let r = g(&mut a, 3, 4); r * 100 + a[0] * 10 + a[1] }
//# generic_global
const N: usize = 3;
fn h() -> usize { N }
fn g<const N: usize>() -> usize { N * 10 + crate::N + h() * 100 }
pub fn p() -> u32 { g::<2>() as u32 }
//# generic_var
fn g<const n: u32>(m: u32) -> u32 { let k = n; { let n1 = m + 1; k * 10 + n1 } }
pub fn p() -> u32 { g::<2>(5) }
//# var_global
const k: u32 = 4;
fn f() -> u32 { 5 }
fn g(f: u32) -> u32 { crate::f() * 10 + f + crate::k * 100 }
pub fn p() -> u32 { g(1) }
//# inst_name
trait T { fn f(&self) -> u32; } struct S { a: u32 } impl T for S { fn f(&self) -> u32 { 1 } } struct R { a: u32 } impl T for R { fn f(&self) -> u32 { 2 } }
fn g<A: T, B: T>(a: &A, b: &B, TInst: u32) -> u32 { a.f() * 100 + b.f() * 10 + TInst }
pub fn p() -> u32 { g(&R { a: 0 }, &S { a: 0 }, 3) }
//# nested_fns
pub fn p() -> u32 { let a = { fn f() -> u32 { 1 } f() }; let b = { fn f() -> u32 { 2 } f() }; a * 10 + b }
//# nested_consts
pub fn p() -> u32 { let a = { const C: u32 = 1; C }; let b = { const C: u32 = 2; C }; a * 10 + b }
//# inherent_two
struct S<const N: usize> { a: u32 } impl S<1> { fn f(&self) -> u32 { 1 } } impl S<2> { fn f(&self) -> u32 { 2 } }
pub fn p() -> u32 { S::<1> { a: 0 }.f() * 10 + S::<2> { a: 0 }.f() }
//# field_method
struct S { len: u32 } impl S { fn len(&self) -> u32 { 7 } }
pub fn p() -> u32 { let s = S { len: 1 }; s.len() * 10 + s.len }
//# let_chain
fn g(a: Option<u32>, b: Option<u32>) -> u32 { if let Some(x) = a && x > 1 && let Some(y) = b { x + y } else { 9 } }
pub fn p() -> u32 { g(Some(2), Some(3)) * 100 + g(Some(1), Some(3)) * 10 + g(Some(2), None) }
//# match_neg
fn g(a: i64) -> u32 { match a { -1 => 1, i64::MIN => 2, 0 => 3, _ => 4 } }
fn h(a: u128) -> u32 { match a { u128::MAX => 1, 18446744073709551616 => 2, _ => 4 } }
pub fn p() -> u32 { g(-1) * 10000 + g(i64::MIN) * 1000 + g(1) * 100 + h(u128::MAX) * 10 + h(1 << 64) }
//# enum_set
enum E { A(u32, u32), B }
fn g(e: &mut E) { if let E::A(x, y) = e { *x += *y; *y = 0; if *x > 4 { *e = E::B; } } }
pub fn p() -> u32 { let mut e = E::A(1, 2); g(&mut e); let a = match e { E::A(x, y) => x * 10 + y, E::B => 0 }; let mut f = E::A(3, 3); g(&mut f); a + match f { E::B => 100, _ => 0 } }
//# opt_unit
fn g(a: Option<()>) -> u32 { match a { Some(()) => 1, None => 2 } }
fn h(c: bool) -> Option<()> { if c { Some(()) } else { None } }
pub fn p() -> u32 { g(h(true)) * 10 + g(h(false)) + g(None) * 100 }
//# opt_opt
fn g(a: Option<Option<u32>>) -> u32 { match a { Some(None) => 1, None => 2, Some(Some(x)) => x } }
pub fn p() -> u32 { g(None) * 100 + g(Some(None)) * 10 + g(Some(Some(7))) }
//# never_diverge
fn g(c: bool) -> u32 { let x: u32 = if c { 1 } else { unreachable!() }; x }
pub fn p() -> u32 { g(false) }
//# empty_enum
enum V {} fn g(r: Result<u32, V>) -> u32 { let Ok(x) = r; x }
pub fn p() -> u32 { g(Ok(3)) }
//# rec_list
enum L { C(u32, Box<L>), N }
fn last(l: &mut L) -> &mut u32 { match l { L::C(x, t) => if let L::N = **t { x } else { last(t) }, L::N => panic!() } }
pub fn p() -> u32 { let mut l = L::C(1, Box::new(L::C(2, Box::new(L::N)))); *last(&mut l) = 7; match l { L::C(a, t) => match *t { L::C(b, _) => a * 10 + b, _ => 0 }, _ => 0 } }
//# clone_generic
#[derive(Clone)] struct S { a: Vec<u32> }
fn g<T: Clone>(x: &T) -> (T, T) { (x.clone(), x.clone()) }
pub fn p() -> u32 { let (mut a, b) = g(&S { a: vec![1; 1] }); a.a[0] = 5; a.a[0] * 10 + b.a[0] }
//# temp_mut
fn put(a: &mut u32) -> u32 { *a += 1; *a }
pub fn p() -> u32 { let x = 1; let y = put(&mut { x }); let z = put(&mut (x + 1)); x * 100 + y * 10 + z }
//# copy_mut_param
fn g(mut a: [u32; 2]) -> u32 { a[0] = 9; a[0] }
pub fn p() -> u32 { let a = [1, 2]; g(a) * 10 + a[0] }
//# shadow_loop
pub fn p() -> u32 { let mut x = 1u32; let mut i = 0; while i < 3 { let x0 = x; let mut x = x0 + 1; x += i; i += 1; if x > 100 { break; } } let mut j = 0; while j < 2 { x = x * 2 + i; j += 1; } x }
//# loop_cond_effect
fn bump(x: &mut u32) -> bool { *x += 1; *x < 4 }
pub fn p() -> u32 { let mut x = 0; let mut n = 0; while bump(&mut x) && n < 10 { n += x; } x * 100 + n }
//# loop_break_state
pub fn p() -> u32 { let mut a = [0u32; 3]; let mut i = 0; let mut f = 0; loop { let r = &mut a[i]; *r = 1; if i == 1 { f = 5; break; } *r += 1; i += 1; } a[0] * 1000 + a[1] * 100 + a[2] * 10 + f }
//# usize_max
pub fn p() -> u32 { (usize::MAX >> 31 >> 31) as u32 + usize::BITS }
//# assoc_binding
trait T { type O; fn f(&self) -> Self::O; } struct S { a: u32 } impl T for S { type O = u32; fn f(&self) -> u32 { self.a } }
fn g<X: T<O = u32>>(x: &X) -> u32 { x.f() + 1 }
pub fn p() -> u32 { g(&S { a: 4 }) }
//# impl_trait
trait T { fn f(&self) -> u32; } struct S { a: u32 } impl T for S { fn f(&self) -> u32 { self.a } }
fn mk() -> impl T { S { a: 3 } } fn g(x: &impl T) -> u32 { x.f() }
pub fn p() -> u32 { g(&mk()) }
//# op_overload
#[derive(Clone, Copy)] struct S { a: u32 } impl core::ops::Add for S { type Output = S; fn add(self, o: S) -> S { S { a: self.a * 10 + o.a } } }
impl core::ops::AddAssign for S { fn add_assign(&mut self, o: S) { self.a = self.a * 2 + o.a; } }
pub fn p() -> u32 { let mut s = S { a: 1 } + S { a: 2 }; s += s; s.a }
//# user_deref
struct S { a: u32, n: u32 } impl core::ops::Deref for S { type Target = u32; fn deref(&self) -> &u32 { &self.a } }
impl core::ops::DerefMut for S { fn deref_mut(&mut self) -> &mut u32 { self.n += 1; &mut self.a } }
pub fn p() -> u32 { let mut s = S { a: 1, n: 0 }; *s += 1; let v = *s; *s = v + 1; s.a * 10 + s.n }
//# ref_arith
fn g(a: &u32, b: &u32) -> u32 { (a + b) + (a == b) as u32 + (*a < *b) as u32 }
pub fn p() -> u32 { g(&1, &2) }
