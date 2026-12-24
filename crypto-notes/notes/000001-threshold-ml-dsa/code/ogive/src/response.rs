//! Responses modulo the prime p' = 2^20 - 3, in halves of 640 values.
use crate::frame::Framed;
use crate::pack::Bits;
use crate::pack::bits_at;
use crate::params::HALF_Z;
use crate::params::P;
use crate::wipe::Wiped;
use rime::parts::Vector;

/// The inverse of 3 modulo p'.
pub(crate) const THIRD: i64 = 699_049;

/// x mod p', for x below 2^44. Each fold uses 2^20 = 3.
fn reduce(x: u64) -> u32 {
    let x = (x >> 20).wrapping_mul(3).wrapping_add(x & 0xf_ffff);
    let x = (x >> 20).wrapping_mul(3).wrapping_add(x & 0xf_ffff) as u32;
    crate::halves::add(x, 0, P)
}
/// x mod p', for x of size below 2^39.
pub(crate) fn residue(x: i64) -> u32 {
    reduce(x.wrapping_add(i64::from(P) << 20) as u64)
}
/// The first part of y + weight w modulo p', for values of w below 2^18 in size.
pub(crate) fn respond(y: &Vector, w: &Vector, weight: i64) -> Wiped<Vec<u32>> {
    let mut z = Wiped::new(vec![0u32; 2 * HALF_Z]);
    for p in 0..2 * HALF_Z {
        let shift = i64::from(w.one()[p / 256][p % 256]).wrapping_mul(weight);
        z.0[p] = residue(shift.wrapping_add(i64::from(y.one()[p / 256][p % 256])));
    }
    z
}
/// A mask of 640 values, each from ten bytes. Here 2^40 = 9.
pub(crate) fn mask(x: Framed) -> Wiped<Vec<u32>> {
    let (b, mut out) = (x.stream(10 * HALF_Z), Wiped::new(vec![0u32; HALF_Z]));
    for p in 0..HALF_Z {
        let high = bits_at(&b.0, 80 * p + 40, 40).wrapping_mul(9);
        out.0[p] = reduce(bits_at(&b.0, 80 * p, 40).wrapping_add(high));
    }
    out
}
/// 640 values at 20 bits each.
pub(crate) fn packed(v: &[u32]) -> Wiped<Vec<u8>> {
    let mut bits = Bits::new(20 * HALF_Z);
    for p in 0..HALF_Z {
        bits.put(u64::from(v[p]), 20);
    }
    bits.bytes
}
/// The values of a public string of 1,600 bytes, if each lies below p'.
pub(crate) fn unpacked(b: &[u8]) -> Option<Vec<u32>> {
    let (mut out, mut fine) = (Vec::with_capacity(HALF_Z), true);
    for p in 0..HALF_Z {
        out.push(bits_at(b, 20 * p, 20) as u32);
        fine &= out[p] < P;
    }
    if fine { Some(out) } else { None }
}

#[cfg(test)]
#[path = "tests/steps.rs"]
mod steps;
