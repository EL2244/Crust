//! As ../Rust/driver.rs for keys and peers (4 to 7) that own their words in a Vec (part of the statements).
#![allow(unsafe_code, unsafe_op_in_unsafe_fn, missing_docs)]
extern crate alloc;
use super::*;
use alloc::vec::Vec;
use core::mem::ManuallyDrop;

#[repr(C)]
pub struct Given<'a, const L: usize> {
    c: &'a mut Curve<'a, L>,
    w: &'a mut Work,
    d: &'a Secret<L>,
    k: &'a Secret<L>,
    digest: *const u8,
    point: &'a Point<L>,
    signature: &'a Signature<L>,
    out: *mut u8,
    words: *mut u64,
}

unsafe fn call<const L: usize>(g: Given<L>, a: u64, n: usize, room: usize, start: usize, valid: u64) -> u64 {
    let Given { c, w, d, digest, point, signature, out, words: at, .. } = g;
    if a == 8 {
        return Curve::new(core::slice::from_raw_parts_mut(at, room), w, Cpu(n as u32)).map(|new| core::ptr::write(c, new)).is_err() as u64;
    }
    let (words, digest) = (Vec::from_raw_parts(at, room, room), core::slice::from_raw_parts(digest, n));
    let seed: &Seed = &*(signature as *const Signature<L>).cast();
    let mut field = [Kind::P384, Kind::P521][L / 66];
    if a < 6 && valid & 255 != 0 {
        field = c.c.field.kind;
    }
    let same = |x: &Comb<Vec<u64>>| x.words.as_ptr() == at && x.words.len() == room && x.start == start && x.field == c.c.field.kind && x.method == c.c.method;
    match a {
        4 => c.verify_prepared(w, &ManuallyDrop::new(Key(Comb { words, start, field, method: c.c.method }, *point)), digest, signature).is_err() as u64,
        5 => c.ecdh_prepared(w, &mut *out.cast(), d, &ManuallyDrop::new(Peer(Comb { words, start, field, method: c.c.method }))).is_err() as u64,
        6 => match c.prepare_key(w, words, point).map(ManuallyDrop::new) {
            Ok(x) => {
                assert!(same(&x.0));
                *out.cast() = x.1;
                0
            }
            Err(_) => 1,
        },
        _ => c.prepare_peer(w, words, point, seed).map(ManuallyDrop::new).map(|x| assert!(same(&x.0))).is_err() as u64,
    }
}

#[no_mangle]
pub unsafe extern "C" fn call48(g: *const Given<48>, a: u64, n: usize, room: usize, start: usize, valid: u64) -> u64 {
    call(g.read(), a, n, room, start, valid)
}

#[no_mangle]
pub unsafe extern "C" fn call66(g: *const Given<66>, a: u64, n: usize, room: usize, start: usize, valid: u64) -> u64 {
    call(g.read(), a, n, room, start, valid)
}
