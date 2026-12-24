//! Binds the printed Rust to the runner. The build puts the names of the entries in place of ENTRIES.
#![no_std]
use core::slice::{from_raw_parts, from_raw_parts_mut};
#[repr(C)]
pub struct Args { work: *mut u8, pub_: *mut u8, pub_len: usize, sec: *mut u8, sec_len: usize, inp: *const u8, inp_len: usize, msg: *const u8, msg_len: usize,
                  priv_: *const u8, priv_len: usize, coins: *const u8, coins_len: usize }
extern "C" {
    fn ct_commit(p: *mut u8, n: u64, s: *const u8, m: u64) -> i32; fn ct_reveal(p: *mut u8, n: u64);
    fn ct_reply(p: *const u8, n: u64, s: *const u8, m: u64); fn prog_fault() -> !;
}
struct Out;
impl prog::Io for Out {
    fn commit(&mut self, p: &mut [u8], s: &[u8]) -> bool { unsafe { ct_commit(p.as_mut_ptr(), p.len() as u64, s.as_ptr(), s.len() as u64) != 0 } }
    fn reveal(&mut self, p: &mut [u8]) { unsafe { ct_reveal(p.as_mut_ptr(), p.len() as u64) } }
    fn reveal32(&mut self, p: &mut [u32]) { unsafe { ct_reveal(p.as_mut_ptr() as *mut u8, 4 * p.len() as u64) } }
    fn reply(&mut self, p: &[u8], s: &[u8]) { unsafe { ct_reply(p.as_ptr(), p.len() as u64, s.as_ptr(), s.len() as u64) } }
}
#[panic_handler] fn panic(_: &core::panic::PanicInfo) -> ! { unsafe { prog_fault() } }
#[no_mangle] pub extern "C" fn rust_eh_personality() {}
#[no_mangle] pub static ct_work_bytes: u64 = core::mem::size_of::<prog::Work>() as u64;
macro_rules! entries { ($($n:literal $e:ident)*) => {
    const NAMES: &[&str] = &[$($n),*];
    #[no_mangle] pub unsafe extern "C" fn ct_call(e: i32, a: &Args) {
        let mut i = 0;
        $( if e == i { prog::$e(&mut Out, &mut *(a.work as *mut prog::Work), from_raw_parts_mut(a.pub_, a.pub_len), from_raw_parts_mut(a.sec, a.sec_len),
                                from_raw_parts(a.inp, a.inp_len), from_raw_parts(a.msg, a.msg_len), from_raw_parts(a.priv_, a.priv_len), from_raw_parts(a.coins, a.coins_len)); }
           i += 1; )*
        let _ = i;
    }
} }
entries!(ENTRIES);
#[no_mangle] pub unsafe extern "C" fn ct_find(s: *const u8) -> i32 {
    let mut n = 0; while *s.add(n) != 0 { n += 1; }
    NAMES.iter().position(|x| x.as_bytes() == from_raw_parts(s, n)).map_or(-1, |i| i as i32)
}
