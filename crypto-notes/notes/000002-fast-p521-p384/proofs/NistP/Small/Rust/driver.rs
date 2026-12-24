//! The driver of the crate (part of the statements): a module below curve.rs, which lower.py appends to a copy.
#![allow(unsafe_code, unsafe_op_in_unsafe_fn, missing_docs)]
use super::*;
use core::mem::ManuallyDrop;
use core::slice::{from_raw_parts, from_raw_parts_mut};

/// What Flat.lean lays out: the curve, the work area, the strings, and the caller's words for a key or a peer.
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

fn give<const L: usize>(out: *mut u8, r: Result<[[u8; L]; 2], Error>) -> u64 {
    unsafe { *out.cast() = r.unwrap_or([[0; L]; 2]) };
    r.is_err() as u64
}

/// 0 public_key, 1 ecdh, 2 sign, 3 verify, 4 verify_prepared, 5 ecdh_prepared; 6 prepare_key, 7 prepare_peer, whose
/// status says whether they made what 4 and 5 are given; 8 new. n is the length of the digest, or the processor's bits;
/// the words have room words, and tables from start on.
unsafe fn call<const L: usize>(g: Given<L>, a: u64, n: usize, room: usize, start: usize, valid: u64) -> u64 {
    let Given { c, w, d, k, digest, point, signature, out, words: at } = g;
    let (words, digest) = (from_raw_parts_mut(at, room), from_raw_parts(digest, n));
    if a == 8 {
        return Curve::new(words, w, Cpu(n as u32)).map(|new| core::ptr::write(c, new)).is_err() as u64;
    }
    let seed: &Seed = &*(signature as *const Signature<L>).cast(); // its first 32 bytes
    // another field: one in assembly if there is one, else the portable one, else that of the other curve
    let others = [Cpu::MULX, Cpu::IFMA, Cpu::A64, 0].map(|x| Field::choose(c.c.field.bits, Cpu(x)).kind);
    let mut field = others.into_iter().find(|f| *f != c.c.field.kind).unwrap_or([Kind::P521, Kind::P384][L / 66]);
    if (a == 4 || a == 5) && valid & 255 != 0 {
        field = c.c.field.kind;
    }
    let method = c.c.method >> 8;
    let same = |x: &Comb<&mut [u64]>| x.words.as_ptr() == at && x.words.len() == room && x.start == start && x.field == c.c.field.kind && x.method == method;
    match a {
        0 => give(out, c.public_key(w, d).map(|x| x.0)),
        1 => c.ecdh(w, &mut *out.cast(), d, point, seed).is_err() as u64,
        2 => give(out, c.sign(w, d, k, digest).map(|x| x.0)),
        3 => c.verify(w, point, digest, signature).is_err() as u64,
        4 => c.verify_prepared(w, &Key(Comb { words, start, field, method }, *point), digest, signature).is_err() as u64,
        5 => c.ecdh_prepared(w, &mut *out.cast(), d, &ManuallyDrop::new(Peer(Comb { words, start, field, method }))).is_err() as u64,
        6 => give(out, c.prepare_key(w, words, point).map(|x| if same(&x.0) { x.1 .0 } else { panic!() })),
        _ => c.prepare_peer(w, words, point, seed).map(ManuallyDrop::new).map(|x| assert!(same(&x.0))).is_err() as u64,
    }
}

#[no_mangle]
pub unsafe extern "C" fn call48(g: *const Given<48>, a: u64, n: usize, room: usize, start: usize, valid: u64) -> u64 {
    if a >= 16 {
        return more::call(g.cast::<more::Given<48>>().read(), a, n, room);
    }
    call(g.read(), a, n, room, start, valid)
}

#[no_mangle]
pub unsafe extern "C" fn call66(g: *const Given<66>, a: u64, n: usize, room: usize, start: usize, valid: u64) -> u64 {
    if a >= 16 {
        return more::call(g.cast::<more::Given<66>>().read(), a, n, room);
    }
    call(g.read(), a, n, room, start, valid)
}

/// What the machine of the field that is chosen writes to its output.
#[no_mangle]
pub extern "C" fn called(bits: u64, cpu: u64) -> u64 {
    let mut m = Memory([0; MEMORY]);
    let mut out = [255];
    Field::choose(bits as usize, Cpu(cpu as u32)).run(&[], &mut m, &[], (&[], &[]), &mut out);
    out[0] as u64
}

#[no_mangle]
pub static SIZES: [usize; 3] = [size_of::<Curve<48>>(), size_of::<Curve<66>>(), size_of::<Work>()];

/// The further calls on secrets
mod more {
    use super::*;
    use crate::{Extra, Secrets, EXTRA_WORDS};

    /// What Extra/Crate.lean lays out: the curve, the work area, the extra, the words of its programs, three strings and the output.
    #[repr(C)]
    pub struct Given<'a, const L: usize> {
        c: &'a Curve<'a, L>,
        w: &'a mut Work,
        e: *mut Extra<'a, L>,
        words: *mut u64,
        x: [*const u8; 3],
        out: *mut u8,
    }

    const _: () = assert!(size_of::<Extra<48>>() <= 8 * 128 && size_of::<Extra<66>>() <= 8 * 128 && align_of::<Extra<48>>() == 8 && EXTRA_WORDS == 8200);

    /// 22 multiply, 24 public_keys8, 25 sign8 with n bytes of digests; 32 extend on room words.
    pub unsafe fn call<const L: usize>(g: Given<L>, a: u64, n: usize, room: usize) -> u64 {
        let Given { c, w, e, words, x, out } = g;
        match a {
            22 => (*e).multiply(w, &mut *out.cast(), &*x[0].cast(), &*x[1].cast(), &*x[2].cast()),
            24 => (*e).public_keys8(w, &mut *out.cast(), &*x[0].cast::<Secrets<L, 8>>()),
            25 => (*e).sign8(w, &mut *out.cast(), &*x[0].cast(), &*x[1].cast(), from_raw_parts(x[2], n)),
            _ => c.extend(from_raw_parts_mut(words, room), w).map(|new| core::ptr::write(e, new)),
        }
        .is_err() as u64
    }
}
