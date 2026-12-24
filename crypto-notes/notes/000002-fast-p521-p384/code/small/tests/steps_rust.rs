//! The calls of fastp.h that tests/step_test.c follows, over the crate (make check-rust-steps). A curve or peer that
//! was not made, and a null seed, which the crate's types exclude, are refused here.
#![allow(static_mut_refs, clippy::missing_safety_doc)]
use fastp::*;

static mut WORDS: [u64; CURVE_WORDS] = [0; CURVE_WORDS];
type Both<const L: usize> = (Option<Curve<'static, L>>, Option<Peer<L, &'static mut [u64]>>, Option<Extra<'static, L>>);
static mut P384: Both<48> = (None, None, None);
static mut P521: Both<66> = (None, None, None);
static mut KEPT: usize = 0; // the address that names the peer

const _: () = assert!(size_of::<Work>() + 56 <= 8 * 9216 && PEER_WORDS <= 10384); // the room in step_test.c

unsafe fn work<'a>(w: usize) -> &'a mut Work {
    &mut *(w.next_multiple_of(64) as *mut Work)
}

/// Runs the expression on the curve that was made last, if c is the one that names it.
macro_rules! on {
    ($c:ident, $x:ident, $e:expr) => {
        if *$c == 384 { let $x = &mut P384; $e } else if *$c == 521 { let $x = &mut P521; $e } else { true } as i32
    };
}

#[no_mangle]
pub extern "C" fn fastp_cpu() -> u32 {
    Cpu::detect().bits() & !Cpu::AVX512
}

#[no_mangle]
pub unsafe extern "C" fn fastp_init(c: *mut u64, w: usize, bits: i32, cpu: u32) -> i32 {
    *c = bits as u64;
    let cpu = Cpu::from_bits(cpu | Cpu::detect().bits() & Cpu::AVX512); // choices.h tries what this processor runs
    on!(c, x, Curve::new(&mut WORDS, work(w), cpu).map(|made| x.0 = Some(made)).is_err())
}

#[no_mangle]
pub unsafe extern "C" fn fastp_public_key(c: *const u64, w: usize, out: usize, d: usize) -> i32 {
    on!(c, x, x.0.as_ref().unwrap().public_key(work(w), &*(d as *const _)).map(|q| *(out as *mut _) = q.0).is_err())
}

#[no_mangle]
pub unsafe extern "C" fn fastp_sign(c: *const u64, w: usize, out: usize, d: usize, k: usize, e: *const u8, n: usize) -> i32 {
    let e = std::slice::from_raw_parts(e, n);
    on!(
        c,
        x,
        x.0.as_ref().unwrap().sign(work(w), &*(d as *const _), &*(k as *const _), e).map(|rs| *(out as *mut _) = rs.0).is_err()
    )
}

#[no_mangle]
pub unsafe extern "C" fn fastp_ecdh(c: *const u64, w: usize, out: usize, d: usize, q: usize, seed: usize) -> i32 {
    let q = q as *const ();
    on!(
        c,
        x,
        seed == 0
            || x.0
                .as_ref()
                .unwrap()
                .ecdh(work(w), &mut *(out as *mut _), &*(d as *const _), &Point(*q.cast()), &*(seed as *const _))
                .is_err()
    )
}

#[no_mangle]
pub unsafe extern "C" fn fastp_prepare_peer(c: *const u64, w: usize, peer: usize, q: usize, seed: usize) -> i32 {
    KEPT = if KEPT == 0 { peer } else { KEPT };
    let (words, q) = (std::slice::from_raw_parts_mut(peer as *mut u64, PEER_WORDS), q as *const ());
    on!(
        c,
        x,
        x.0.as_ref()
            .unwrap()
            .prepare_peer(work(w), words, &Point(*q.cast()), &*(seed as *const _))
            .map(|made| std::mem::forget(x.1.replace(made))) // a drop would clear the words
            .is_err()
    )
}

#[no_mangle]
pub unsafe extern "C" fn fastp_ecdh_prepared(c: *const u64, w: usize, out: usize, d: usize, peer: usize) -> i32 {
    on!(
        c,
        x,
        peer != KEPT
            || x.0
                .as_ref()
                .unwrap()
                .ecdh_prepared(work(w), &mut *(out as *mut _), &*(d as *const _), x.1.as_ref().unwrap())
                .is_err()
    )
}

static mut MORE: [u64; EXTRA_WORDS] = [0; EXTRA_WORDS];
static mut AREA: Work = Work::new();

#[no_mangle]
pub unsafe extern "C" fn fastp_extend(c: *const u64, _: usize) -> i32 {
    on!(c, x, x.0.as_ref().unwrap().extend(&mut MORE, &mut AREA).map(|made| x.2 = Some(made)).is_err())
}

#[no_mangle]
pub unsafe extern "C" fn fastp_multiply(c: *const u64, _: usize, w: usize, out: usize, d: usize, q: usize, seed: usize) -> i32 {
    let q = q as *const ();
    on!(
        c,
        x,
        x.2.as_ref()
            .unwrap()
            .multiply(work(w), &mut *(out as *mut _), &*(d as *const _), &Point(*q.cast()), &*(seed as *const _))
            .is_err()
    )
}

#[no_mangle]
pub unsafe extern "C" fn fastp_public_keys8(c: *const u64, _: usize, w: usize, out: usize, d: usize) -> i32 {
    on!(c, x, x.2.as_ref().unwrap().public_keys8(work(w), &mut *(out as *mut _), &*(d as *const _)).is_err())
}

#[no_mangle]
pub unsafe extern "C" fn fastp_sign8(c: *const u64, _: usize, w: usize, out: usize, d: usize, k: usize, e: *const u8, n: usize) -> i32 {
    let e = std::slice::from_raw_parts(e, 8 * n);
    on!(
        c,
        x,
        x.2.as_ref().unwrap().sign8(work(w), &mut *(out as *mut _), &*(d as *const _), &*(k as *const _), e).is_err()
    )
}
