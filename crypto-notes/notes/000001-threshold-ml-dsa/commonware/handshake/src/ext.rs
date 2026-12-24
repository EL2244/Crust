//! The calls into outside crates, on bytes.

use crate::composite::{MLKEM_CT, MLKEM_EK};
use alloc::{boxed::Box, vec};
use core::hint::black_box;
use fastp::{CURVE_WORDS, Cpu, P521, Point, Secret, Seed, Work};
use kem::Set::MlKem1024;
use once_cell::race::OnceBox;
use subtle::ConstantTimeEq as _;

/// The encapsulation key of ML-KEM-1024.KeyGen_internal(d, z), for the seed d || z.
pub fn mlkem_public(seed: &[u8; 64]) -> [u8; MLKEM_EK] {
    kem::public_key(MlKem1024, seed).try_into().expect("the length of the set")
}

/// ML-KEM-1024.Encaps_internal(ek, m), or None if ek fails the input check of FIPS 203, 7.2, or is blank.
pub fn mlkem_encaps(ek: &[u8; MLKEM_EK], m: &[u8; 32]) -> Option<([u8; MLKEM_CT], [u8; 32])> {
    let (ciphertext, shared) = kem::encapsulate(MlKem1024, ek, m)?;
    Some((ciphertext.try_into().expect("the length of the set"), *shared))
}

/// ML-KEM-1024.Decaps under the key of this seed.
pub fn mlkem_decaps(seed: &[u8; 64], ciphertext: &[u8; MLKEM_CT]) -> [u8; 32] {
    *kem::decapsulate(MlKem1024, seed, ciphertext).expect("the length of the set")
}

/// The order of the group less one.
const ORDER_LESS_ONE: [u8; 66] = [
    0x01, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfa,
    0x51, 0x86, 0x87, 0x83, 0xbf, 0x2f, 0x96, 0x6b, 0x7f, 0xcc, 0x01, 0x48, 0xf7, 0x09, 0xa5, 0xd0, 0x3b,
    0xb5, 0xc9, 0xb8, 0x89, 0x9c, 0x47, 0xae, 0xbb, 0x6f, 0xb7, 0x1e, 0x91, 0x38, 0x64, 0x08,
];

/// Bytes of stack that a call on a draw overwrites when it ends. fastp takes up to 56 KiB.
const DEPTH: usize = 64 << 10;

/// The private key of FIPS 186-5, A.2.1, on the last 521 bits v of the first 66 bytes: (v mod (n - 1)) + 1. Every draw
/// gives a scalar from 1 to n - 1, with no branch or index on the draw.
fn scalar(draw: &[u8; 98], out: &mut Secret<66>) {
    out.0.copy_from_slice(&draw[..66]);
    out.0[0] &= 1;
    // One subtraction reduces, since v < 2(n - 1). The borrow is -1 if v < n - 1, and else 0.
    let mut borrow = 0i16;
    for i in (0..66).rev() {
        borrow = borrow.wrapping_add(out.0[i].into()).wrapping_sub(ORDER_LESS_ONE[i].into()) >> 8;
    }
    let (mask, mut carry) = (!black_box(borrow as u8), 1i16);
    for i in (0..66).rev() {
        carry = carry.wrapping_add(out.0[i].into()).wrapping_sub((ORDER_LESS_ONE[i] & mask).into());
        out.0[i] = carry as u8;
        carry >>= 8;
    }
}

/// Runs a call of fastp in a work area on the heap, and overwrites the area, where ecdh may leave values of its seed.
/// The first call makes the tables of the curve, which stay. Threads that meet there each leave 320 KiB behind.
fn on_curve<T>(call: impl FnOnce(&P521, &mut Work) -> T) -> T {
    static CURVE: OnceBox<P521<'static>> = OnceBox::new();
    let mut work = Box::new(const { Work::new() });
    let curve = CURVE.get_or_init(|| {
        Box::new(P521::new(vec![0; CURVE_WORDS].leak(), &mut work, Cpu::detect()).expect("enough words"))
    });
    let result = call(curve, &mut work);
    *work = const { Work::new() };
    black_box(&mut work);
    result
}

/// The coordinates of 04 || x || y.
fn decode(point: &[u8; 133]) -> Option<Point<66>> {
    Point::try_from(&point[1..]).ok().filter(|_| point[0] == 4)
}

/// The test on a received point (SP 800-56A, 5.6.2.3.4): both coordinates lie below p and meet the equation of the
/// curve. The identity has no such encoding.
pub fn p521_valid(point: &[u8; 133]) -> bool {
    decode(point).is_some_and(|point| on_curve(|curve, work| curve.check_point(work, &point).is_ok()))
}

/// ECDH on P-521 (SP 800-56A, 5.7.1.2): the x-coordinate of the multiple, or None if the first byte of the point is
/// not 04 or fastp refuses. The verdict is public. fastp refuses a point off the curve, a scalar out of range or a
/// result at infinity, and none of these occurs on a tested point, short of a fault. The last 32 bytes of the draw
/// are the seed of fastp's random scale, on which no result depends.
pub fn p521(draw: &[u8; 98], point: &[u8; 133]) -> Option<[u8; 66]> {
    ct::wiped!(DEPTH, {
        let point = decode(point)?;
        let (mut key, mut seed, mut shared) = (Secret::zero(), Seed::zero(), Secret::zero());
        scalar(draw, &mut key);
        seed.0.copy_from_slice(&draw[66..]);
        let done = on_curve(|curve, work| curve.ecdh(work, &mut shared, &key, &point, &seed).is_ok());
        ct::open(done).then_some(shared.0)
    })
}

/// The multiple of the base point, uncompressed.
pub fn p521_base(draw: &[u8; 98]) -> [u8; 133] {
    ct::wiped!(DEPTH, {
        let (mut key, mut out) = (Secret::zero(), [4; 133]);
        scalar(draw, &mut key);
        let point = ct::open(on_curve(|curve, work| curve.public_key(work, &key)));
        out[1..].copy_from_slice(point.expect("a scalar in range").as_ref());
        out
    })
}

/// Equality in a time that does not depend on the contents. The verdict is public.
pub fn equal(a: &[u8; 32], b: &[u8; 32]) -> bool {
    ct::open(a.ct_eq(b).unwrap_u8()) == 1
}
