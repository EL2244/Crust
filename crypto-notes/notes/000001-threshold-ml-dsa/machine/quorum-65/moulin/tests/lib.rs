//! The printed Rust entries behind the calls of lib.c (entries only). A panic gives zero replies.
use prog::{Io, Work};
use std::ffi::{c_char, CStr};
struct S { commits: u64, replies: u64, out: Vec<u8>, os: Vec<u8>, rev: Vec<u8> }
static mut G: S = S { commits: 0, replies: 0, out: Vec::new(), os: Vec::new(), rev: Vec::new() };
static mut W: Work = Work::new();
struct I;
fn g() -> &'static mut S { unsafe { &mut *(&raw mut G) } }
impl Io for I {
    fn commit(&mut self, _: &mut [u8], _: &[u8]) -> bool { g().commits += 1; true }
    fn reply(&mut self, p: &[u8], s: &[u8]) { g().replies += 1; g().out = p.to_vec(); g().os = s.to_vec(); }
    fn reveal(&mut self, p: &mut [u8]) { g().rev.extend((p.len() as u64).to_le_bytes()); g().rev.extend(p.iter()); }
}
type E = fn(&mut dyn Io, &mut Work, &mut [u8], &mut [u8], &[u8], &[u8], &[u8], &[u8]);
const T: [(&str, E); 15] = [("j_makee", prog::j_makee), ("j_keygene", prog::j_keygene), ("j_batche", prog::j_batche), ("j_leavee", prog::j_leavee),
    ("j_joine", prog::j_joine), ("j_firste", prog::j_firste), ("j_stepe", prog::j_stepe), ("j_begin", prog::j_begin), ("j_phase", prog::j_phase),
    ("j_closee", prog::j_closee), ("j_handede", prog::j_handede), ("j_free", prog::j_free), ("j_assist", prog::j_assist), ("j_hear", prog::j_hear), ("j_asm", prog::j_asm)];
#[no_mangle] pub unsafe extern "C" fn lib_find(n: *const c_char) -> i32 { let n = CStr::from_ptr(n).to_str().unwrap(); T.iter().position(|t| t.0 == n).map_or(-1, |i| i as i32) }
#[no_mangle] pub unsafe extern "C" fn lib_info(_: i32, j: i32, o: *mut i64) -> i32 { for (k, v) in [1, 0, 6, 1, (j < 2) as i64, -1].iter().enumerate() { *o.add(k) = *v; } 0 }
#[no_mangle] pub unsafe extern "C" fn lib_call(i: i32, _: *const u64, a: *const *mut u8, n: *const u64, _p: *mut u8, _s: *mut u8) -> u64 {
    let s = |k: usize| std::slice::from_raw_parts_mut(*a.add(k), *n.add(k) as usize);
    *g() = S { commits: 0, replies: 0, out: vec![], os: vec![], rev: vec![] };
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| T[i as usize].1(&mut I, &mut *(&raw mut W), s(0), s(1), s(2), s(3), s(4), s(5))));
    if r.is_err() { g().replies = 0; } 0 }
#[no_mangle] pub unsafe extern "C" fn lib_got(o: *mut u64) { let s = g();
    for (k, v) in [s.commits, s.replies, s.out.as_ptr() as u64, s.out.len() as u64, s.os.as_ptr() as u64, s.os.len() as u64, s.rev.as_ptr() as u64, s.rev.len() as u64].iter().enumerate() { *o.add(k) = *v; } }
