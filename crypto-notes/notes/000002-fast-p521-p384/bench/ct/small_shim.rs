//! The crate of ../../code/small under the names of its fastp.h, for adapter.c, the probes and ../small.c. A fastp_curve holds pointers
//! to the crate's curve, a fastp_key a pointer to its key, and a peer a header of 128 bytes before its words. fastp_init takes
//! the bits as given, as in C, but keeps DIT, SB and AVX512 if they are detected (not with --cfg exact).
use fastp::*;
use std::slice::from_raw_parts as parts;
use std::slice::from_raw_parts_mut as parts_mut;

#[repr(C)]
pub struct Both(*const P384<'static>, *const P521<'static>);
const _: () = assert!(size_of::<Work>() <= 8928 * 8 + 128 && align_of::<Work>() <= 64); // the smallest room: marked.c
const _: () = assert!(size_of::<Kept<66>>() <= 128 && 128 + 8 * PEER_WORDS <= 10373 * 8 + 256); // ../small.c

#[no_mangle]
pub extern "C" fn fastp_cpu() -> u32 {
    Cpu::detect().bits() & !Cpu::AVX512
}
#[no_mangle]
pub unsafe extern "C" fn fastp_init(c: *mut Both, w: *mut Work, bits: i32, cpu: u32) -> i32 {
    let (words, cpu) = (vec![0; CURVE_WORDS].leak(), Cpu::from_bits(cpu | if cfg!(exact) { 0 } else { Cpu::detect().bits() & (Cpu::DIT | Cpu::SB | Cpu::AVX512) }));
    *c = if bits == 384 { Both(Box::leak(Box::new(P384::new(words, &mut *w, cpu).ok().unwrap())), std::ptr::null()) }
         else { Both(std::ptr::null(), Box::leak(Box::new(P521::new(words, &mut *w, cpu).ok().unwrap()))) };
    0
}
macro_rules! either { ($c:ident, $k:ident, $l:ident, $e:expr) => {
    if (*$c).1.is_null() { const $l: usize = 48; let $k = &*(*$c).0; $e } else { const $l: usize = 66; let $k = &*(*$c).1; $e } } }
// Secret is a wrapper of its bytes: the buffers are taken as they lie.
unsafe fn secret<'a, const L: usize>(p: *const u8) -> &'a Secret<L> { &*(p as *const Secret<L>) }
unsafe fn point<const L: usize>(p: *const u8) -> Point<L> { Point(*(p as *const [[u8; L]; 2])) }
unsafe fn put<const L: usize>(out: *mut u8, r: Result<[[u8; L]; 2], Error>) -> i32 {
    match r { Ok(v) => { parts_mut(out, 2 * L).copy_from_slice(v.as_flattened()); 0 } Err(_) => 1 }
}
type Kept<const L: usize> = Peer<L, &'static mut [u64]>;
#[no_mangle]
pub unsafe extern "C" fn fastp_public_key(c: *const Both, w: *mut Work, out: *mut u8, d: *const u8) -> i32 {
    either!(c, k, L, put(out, k.public_key(&mut *w, secret::<L>(d)).map(|p| p.0)))
}
#[no_mangle]
pub unsafe extern "C" fn fastp_ecdh(c: *const Both, w: *mut Work, out: *mut u8, d: *const u8, q: *const u8, s: *const u8) -> i32 {
    either!(c, k, L, k.ecdh(&mut *w, &mut *(out as *mut Secret<L>), secret::<L>(d), &point(q), secret::<32>(s)).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_sign(c: *const Both, w: *mut Work, out: *mut u8, d: *const u8, n: *const u8, e: *const u8, len: usize) -> i32 {
    either!(c, k, L, put(out, k.sign(&mut *w, secret::<L>(d), secret::<L>(n), parts(e, len)).map(|p| p.0)))
}
#[no_mangle]
pub unsafe extern "C" fn fastp_prepare_peer(c: *const Both, w: *mut Work, p: *mut u8, q: *const u8, s: *const u8) -> i32 {
    either!(c, k, L, match k.prepare_peer(&mut *w, parts_mut(p.add(128) as *mut u64, PEER_WORDS), &point(q), secret::<32>(s)) {
        Ok(v) => { (p as *mut Kept<L>).write(v); 0 } Err(_) => 1 })
}
#[no_mangle]
pub unsafe extern "C" fn fastp_ecdh_prepared(c: *const Both, w: *mut Work, out: *mut u8, d: *const u8, p: *const u8) -> i32 {
    either!(c, k, L, k.ecdh_prepared(&mut *w, &mut *(out as *mut Secret<L>), secret::<L>(d), &*(p as *const Kept<L>)).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_verify(c: *const Both, w: *mut Work, q: *const u8, e: *const u8, len: usize, s: *const u8) -> i32 {
    either!(c, k, L, k.verify(&mut *w, &point(q), parts(e, len), &Signature(point::<L>(s).0)).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_prepare_key(c: *const Both, w: *mut Work, p: *mut *mut u8, q: *const u8) -> i32 {
    either!(c, k, L, match k.prepare_key(&mut *w, vec![0u64; KEY_WORDS], &point::<L>(q)) {
        Ok(v) => { *p = Box::into_raw(Box::new(v)).cast(); 0 } Err(_) => 1 })
}
#[no_mangle]
pub unsafe extern "C" fn fastp_verify_prepared(c: *const Both, w: *mut Work, p: *const *const u8, e: *const u8, len: usize, s: *const u8) -> i32 {
    either!(c, k, L, k.verify_prepared(&mut *w, &*(*p as *const Key<L, Vec<u64>>), parts(e, len), &Signature(point::<L>(s).0)).is_err() as i32)
}
// A fastp_extra holds a pointer to the crate's.
#[no_mangle]
pub unsafe extern "C" fn fastp_extend(c: *const Both, e: *mut *mut u8) -> i32 {
    either!(c, k, L, match k.extend(vec![0; EXTRA_WORDS].leak(), Box::leak(Box::new(Work::new()))) {
        Ok(v) => { *e = Box::into_raw(Box::<Extra<L>>::new(v)).cast(); 0 } Err(_) => 1 })
}
unsafe fn more<'a, const L: usize>(e: *const *const u8) -> &'a Extra<'static, L> { &*(*e).cast() }
#[no_mangle]
pub unsafe extern "C" fn fastp_multiply(c: *const Both, e: *const *const u8, w: *mut Work, out: *mut u8, d: *const u8, q: *const u8, s: *const u8) -> i32 {
    either!(c, _k, L, more::<L>(e).multiply(&mut *w, &mut *out.cast(), secret::<L>(d), &point(q), secret::<32>(s)).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_public_keys8(c: *const Both, e: *const *const u8, w: *mut Work, out: *mut u8, d: *const u8) -> i32 {
    either!(c, _k, L, more::<L>(e).public_keys8(&mut *w, &mut *out.cast(), &*d.cast()).is_err() as i32)
}
#[no_mangle]
pub unsafe extern "C" fn fastp_sign8(c: *const Both, e: *const *const u8, w: *mut Work, out: *mut u8, d: *const u8, n: *const u8, g: *const u8, len: usize) -> i32 {
    either!(c, _k, L, more::<L>(e).sign8(&mut *w, &mut *out.cast(), &*d.cast(), &*n.cast(), parts(g, 8 * len)).is_err() as i32)
}
