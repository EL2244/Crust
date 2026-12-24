//! Padded commitments. A party sends the high bits of each commitment under a pad, the coordinator adds them mod
//! 2^bits, and the seeds of the pads open the sum. The 2^bits cells go once round q, so no carry travels.
use crate::Party;
use crate::group::Group;
use crate::hash;
use crate::pack;
use crate::params::K;
use mldsa::Poly;
use mldsa::Q;

/// The cell of each value mod q among 2^bits. The value is secret until its seed is opened.
pub(crate) fn high(bits: u32, w: &mut Poly) {
    for i in 0..256 {
        w[i] = w[i].wrapping_add(w[i] >> 10) >> (23 - bits);
    }
}

fn add_poly(sign: u32, x: &Poly, bits: u32, sum: &mut Poly) {
    for i in 0..256 {
        sum[i] = sum[i].wrapping_add(sign.wrapping_mul(x[i])) & ((1 << bits) - 1);
    }
}

/// Adds x to sum mod 2^bits.
pub(crate) fn add(x: &[Poly], bits: u32, sum: &mut [Poly]) {
    for l in 0..x.len() {
        add_poly(1, &x[l], bits, &mut sum[l]);
    }
}

/// Takes x from sum mod 2^bits.
fn subtract(x: &[Poly], bits: u32, sum: &mut [Poly]) {
    for l in 0..x.len() {
        add_poly(u32::MAX, &x[l], bits, &mut sum[l]);
    }
}

/// Maps a sum of n cells back to the middle of the values mod q that give it.
fn middle(bits: u32, n: u64, x: &mut Poly) {
    for i in 0..256 {
        x[i] = ((((2 * u64::from(x[i]) + n) * u64::from(Q)) >> (bits + 1)) % u64::from(Q)) as u32;
    }
}

/// The summed commitments of count attempts from first on, six polynomials each, from the padded sum of all attempts
/// and the seeds of all parties.
pub(crate) fn open(g: &Group, sum: &[u8], seeds: &[u8], first: usize, count: usize) -> Vec<Poly> {
    let (bits, len) = (g.row.bits, g.row.padded_len());
    let mut w = pack::take(&sum[len * first..len * (first + count)], bits, K * count);
    for j in 0..g.row.parties() {
        for m in 0..count {
            let pad = hash::commit_pad(
                &g.gid,
                j as Party + 1,
                &seeds[48 * j..48 * j + 48],
                (first + m) as u16,
                len,
            );
            subtract(&pack::take(&pad.0, bits, K), bits, &mut w[K * m..K * (m + 1)]);
        }
    }
    for l in 0..w.len() {
        middle(bits, g.row.n.into(), &mut w[l]);
    }
    w
}

/// The first party whose seed does not give its digest, or 0.
pub(crate) fn unopened(g: &Group, digests: &[u8], seeds: &[u8]) -> Party {
    let mut first = 0;
    for j in 0..g.row.parties() {
        let digest = hash::commit(&g.gid, j as Party + 1, &seeds[48 * j..48 * j + 48]);
        if first == 0 && digest[..] != digests[64 * j..64 * j + 64] {
            first = j as Party + 1;
        }
    }
    first
}
