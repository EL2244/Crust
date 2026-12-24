//! The driver for detection, the choice of a field and the small functions (part of the statements); lower.py appends it as it does driver.rs.
#![allow(unsafe_code, unsafe_op_in_unsafe_fn, missing_docs)]
use super::*;

#[no_mangle]
pub extern "C" fn detect() -> u64 {
    Cpu::detect().0 as u64
}

#[no_mangle]
pub extern "C" fn only(cpu: u64, mask: u64) -> u64 {
    Cpu(cpu as u32).only(mask as u32).0 as u64
}

#[no_mangle]
pub extern "C" fn prefer(cpu: u64, bits: u64) -> u64 {
    Cpu(cpu as u32).prefer(bits as u32).0 as u64
}

/// The kind of the field that is chosen.
#[no_mangle]
pub extern "C" fn chosen(bits: u64, cpu: u64) -> u64 {
    Field::choose(bits as usize, Cpu(cpu as u32)).kind as u64
}

/// The set of routines that goes with it.
#[no_mangle]
pub extern "C" fn routines(bits: u64, cpu: u64) -> u64 {
    Field::choose(bits as usize, Cpu(cpu as u32)).set as u64
}

/// try_from n bytes and as_ref, of a point (0) or a signature; gives the length of what as_ref shows, or 0.
unsafe fn through<const L: usize>(kind: u64, from: *const u8, n: usize, to: *mut u8) -> u64 {
    let show = |b: &[u8]| {
        to.copy_from(b.as_ptr(), b.len());
        b.len() as u64
    };
    let from = core::slice::from_raw_parts(from, n);
    match kind {
        0 => Point::<L>::try_from(from).map_or(0, |x| show(x.as_ref())),
        _ => Signature::<L>::try_from(from).map_or(0, |x| show(x.as_ref())),
    }
}

/// 0 and 1 as above; 2 drops a secret, 3 writes Secret::zero, 4 Work::new, 5 Work::default, 6 drops a peer with n bytes of words.
unsafe fn small<const L: usize>(kind: u64, from: *const u8, n: usize, to: *mut u8) -> u64 {
    match kind {
        0 | 1 => return through::<L>(kind, from, n, to),
        2 => to.cast::<Secret<L>>().drop_in_place(),
        3 => to.cast::<Secret<L>>().write(Secret::zero()),
        4 => to.cast::<Work>().write(Work::new()),
        5 => to.cast::<Work>().write(Work::default()),
        _ => drop(Peer::<L, _>(Comb { words: core::slice::from_raw_parts_mut(to.cast::<u64>(), n / 8), start: 0, field: Kind::P384, method: 0 })),
    }
    0
}

#[no_mangle]
pub unsafe extern "C" fn small48(kind: u64, from: *const u8, n: usize, to: *mut u8) -> u64 {
    small::<48>(kind, from, n, to)
}

#[no_mangle]
pub unsafe extern "C" fn small66(kind: u64, from: *const u8, n: usize, to: *mut u8) -> u64 {
    small::<66>(kind, from, n, to)
}
