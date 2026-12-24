// State that crosses branches, loops and early returns.
//# s_args_elem
fn both(x: &mut u32, y: &mut u32) { *x += 1; *y += 2; }
pub fn p() -> u32 { let mut a = [(0u32, 0u32)]; let (x, y) = a.split_at_mut(1); both(&mut x[0].0, &mut { 3 }); let mut t = ((1, 2), 3); both(&mut t.0.1, &mut t.1); a[0].0 * 1000 + t.0.1 * 10 + t.1 }
//# s_arm_break
enum E { A(u32), B }
pub fn p() -> u32 { let mut e = E::A(0); let mut i = 0; while i < 5 { match &mut e { E::A(x) => { *x += 2; if *x > 3 { break; } } E::B => {} } i += 1; } match e { E::A(x) => x * 10 + i, E::B => 0 } }
//# s_arm_ret
enum E { A(u32, u32), B }
fn g(e: &mut E) -> u32 { match e { E::A(x, y) => { *x += 1; if *x > 1 { *y = 9; return 1; } *y = 5; } E::B => {} } 0 }
pub fn p() -> u32 { let mut e = E::A(1, 0); let r = g(&mut e); match e { E::A(x, y) => r * 100 + x * 10 + y, _ => 0 } }
//# s_loan_loop_lender
pub fn p() -> u32 { let mut x = (1u32, 2u32); let r = &mut x.0; *r = 5; let mut i = 0; while i < 2 { x.1 += i; i += 1; } *r += 1; x.0 * 10 + x.1 }
//# s_loan_branch_field
fn g(c: bool) -> u32 { let mut x = (1u32, 2u32); let r = &mut x; let s = &mut r.0; if c { *s = 4; } r.1 = 7; x.0 * 10 + x.1 }
pub fn p() -> u32 { g(true) * 100 + g(false) }
//# s_try_state
fn h(x: &mut u32) -> Result<u32, u8> { *x += 1; if *x > 1 { Err(3) } else { Ok(*x) } }
fn g(x: &mut u32) -> Result<u32, u8> { let a = h(x)? + h(x)?; *x += 100; Ok(a) }
pub fn p() -> u32 { let mut x = 0; let r = g(&mut x); x * 10 + r.is_ok() as u32 }
//# s_arg_return
fn two(a: &mut u32, b: u32) { *a += b; }
fn g(x: &mut u32, c: bool) -> u32 { let mut y = 1; two(&mut y, if c { *x = 8; return 3 } else { 4 }); *x = y; 0 }
pub fn p() -> u32 { let mut x = 0; let a = g(&mut x, true); let b = x; let c = g(&mut x, false); a * 1000 + b * 100 + c * 10 + x }
//# s_vec_nested
pub fn p() -> u32 { let mut v = vec![vec![1u32; 2]; 2]; v[0][1] = v[1][0] + 4; let r = &mut v[1]; r.push(7); r[0] = r[2]; v[0][1] * 100 + v[1][0] * 10 + v[1].len() as u32 }
//# s_let_else_state
fn g(x: &mut u32, o: Option<u32>) -> u32 { let Some(y) = o else { *x = 4; return 1 }; *x = y; 2 }
pub fn p() -> u32 { let mut x = 0; let a = g(&mut x, None); let b = x; let c = g(&mut x, Some(6)); a * 1000 + b * 100 + c * 10 + x }
//# s_shared_alias_loop
fn g(a: &mut [u32], b: &[u32]) { let mut i = 0; while i < a.len() { let t = &b[i]; a[i] += *t; let u = &a[i]; if *u > 3 { a[0] = *u; } i += 1; } }
pub fn p() -> u32 { let mut a = [1, 2]; g(&mut a, &[1, 3]); a[0] * 10 + a[1] }
//# s_field_method_same
struct S { len: u32 } impl S { fn len(self) -> u32 { self.len } }
pub fn p() -> u32 { let s = S { len: 1 }; s.len() }
//# s_while_let
fn next(x: &mut u32) -> Option<u32> { *x += 1; if *x < 4 { Some(*x) } else { None } }
pub fn p() -> u32 { let mut x = 0; let mut s = 0; while let Some(v) = next(&mut x) { s = s * 10 + v; } s * 10 + x }
//# s_match_tuple_effect
fn bump(x: &mut u32) -> u32 { *x += 1; *x }
pub fn p() -> u32 { let mut x = 0; match (x, bump(&mut x), x) { (0, 1, 1) => 1, _ => 2 } }
