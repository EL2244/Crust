// Impls for a wrapper type, and repeated calls.
//# newtype_impl
trait T { fn f(&self) -> u32; } struct U(u32);
impl T for U { fn f(&self) -> u32 { 1 } } impl T for u32 { fn f(&self) -> u32 { 2 } }
fn g<X: T>(x: &X) -> u32 { x.f() }
pub fn p() -> u32 { let u = U(5); g(&u) * 10 + g(&u.0) }
//# same_call_twice
fn look(t: &[u32; 4], i: usize) -> u32 { t[i & 3] }
fn bump(x: &mut u32) -> u32 { *x += 1; *x }
pub fn p() -> u32 { let mut t = [1, 2, 3, 4]; let a = look(&t, 1); t[1] = 7; let b = look(&t, 1); let mut x = 0; let c = bump(&mut x); let d = bump(&mut x); a * 1000 + b * 100 + c * 10 + d }
//# same_call_branch
fn f(x: u32) -> u32 { 10 / x }
fn g(c: bool, x: u32) -> u32 { let a = if c { f(x) } else { 1 }; if x > 0 { a + f(x) } else { a } }
pub fn p() -> u32 { g(false, 0) * 100 + g(true, 5) }
