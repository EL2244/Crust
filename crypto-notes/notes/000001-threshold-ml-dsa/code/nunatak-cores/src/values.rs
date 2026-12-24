//! Numbers and their bits. Nothing here branches on, divides or indexes by a value, unless it says public.
use crate::profile::Runs;
use mldsa::Q;
use seed_engine::wire::copy_bits;
use zeroize::Zeroize;

/// Turns a square of 32 by 32 bits, for two squares side by side: bit j of each half of word i goes to bit i of the
/// same half of word j.
fn turn(x: &mut [u64; 32]) {
    let (mut step, mut mask) = (16, 0x0000_ffff_0000_ffffu64);
    while step > 0 {
        for block in 0..16 / step {
            for i in 2 * step * block..2 * step * block + step {
                let t = ((x[i] >> step) ^ x[i + step]) & mask;
                x[i] ^= t << step;
                x[i + step] ^= t;
            }
        }
        step /= 2;
        mask ^= mask << step;
    }
}

/// Bits 0 to count - 1 of each value, as vectors of bits.
pub fn planes(values: &[u32], count: usize) -> Vec<Vec<u64>> {
    let (words, mut x) = (values.len().div_ceil(64), [0u64; 32]);
    let mut out = vec![vec![0u64; words]; count];
    for w in 0..words {
        x = [0; 32];
        for i in 64 * w..if values.len() < 64 * (w + 1) { values.len() } else { 64 * (w + 1) } {
            x[i % 32] |= (values[i] as u64) << (i & 32);
        }
        turn(&mut x);
        for b in 0..count {
            out[b][w] = x[b];
        }
    }
    x.zeroize();
    out
}

/// Adds weight times bit i of the vector to value i.
pub fn add_plane(values: &mut [u32], bits: &[u64], weight: u32) {
    for h in 0..values.len().div_ceil(32) {
        let (half, part) = ((bits[h / 2] >> (32 * (h % 2))) as u32, &mut values[32 * h..]);
        for i in 0..if part.len() < 32 { part.len() } else { 32 } {
            part[i] = part[i].wrapping_add(weight & ((half >> i) & 1).wrapping_neg());
        }
    }
}

/// The places of an item in a slot.
pub fn count(runs: &Runs) -> usize {
    let mut out = 0;
    for r in 0..runs.len() {
        out += runs[r].1;
    }
    out
}

/// The values in a slot, item by item, from values by place.
pub fn gather<T: Copy>(all: &[T], places: usize, runs: &Runs) -> Vec<T> {
    let mut out = Vec::with_capacity(all.len() / places * count(runs));
    for x in 0..all.len() / places {
        for r in 0..runs.len() {
            out.extend_from_slice(&all[x * places + runs[r].0..][..runs[r].1]);
        }
    }
    out
}

/// Writes the values in a slot at their places.
pub fn scatter<T: Copy>(all: &mut [T], places: usize, runs: &Runs, part: &[T]) {
    let mut at = 0;
    for x in 0..all.len() / places {
        for r in 0..runs.len() {
            all[x * places + runs[r].0..][..runs[r].1].copy_from_slice(&part[at..at + runs[r].1]);
            at += runs[r].1;
        }
    }
}

/// Copies the lanes of a slot from an item, whose places start at lane from, to lane to and on. Both have m planes.
pub fn gather_bits(part: &mut [u64], to: usize, all: &[u64], from: usize, m: usize, runs: &Runs) {
    let (a, b, mut at) = (part.len() / m, all.len() / m, to);
    for r in 0..runs.len() {
        for c in 0..m {
            copy_bits(
                &mut part[c * a..(c + 1) * a],
                at,
                &all[c * b..(c + 1) * b],
                from + runs[r].0,
                runs[r].1,
            );
        }
        at += runs[r].1;
    }
}

/// The way back, into lanes that hold zeros.
pub fn scatter_bits(all: &mut [u64], to: usize, part: &[u64], from: usize, m: usize, runs: &Runs) {
    let (a, b, mut at) = (part.len() / m, all.len() / m, from);
    for r in 0..runs.len() {
        for c in 0..m {
            copy_bits(&mut all[c * b..(c + 1) * b], to + runs[r].0, &part[c * a..(c + 1) * a], at, runs[r].1);
        }
        at += runs[r].1;
    }
}

/// The larger preimage of x under gamma. The product divides by 1023, and only q - 1 reaches 2^23.
pub fn preimage(x: u32) -> u32 {
    let b = x.wrapping_add(((x as u64).wrapping_mul(8396809) >> 33) as u32);
    b.wrapping_sub(b >> 23)
}

/// The weight of bit i under gamma.
pub fn weight(i: usize) -> u32 {
    if i < 10 { 1 << i } else { (1 << i) - (1 << (i - 10)) }
}

/// J, the nearest point to 16 D on the grid of q / 2^m, and the remainder rounded up, for a public D.
pub fn grid(d: u32, m: usize) -> (u32, i64) {
    let (d, q) = (d as u64, Q as u64);
    let j = ((d << (m + 5)) + q) / (2 * q);
    (j as u32, -(((j * q) as i64 - (d << (m + 4)) as i64) >> m))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_residue_has_its_larger_preimage() {
        for x in 0..Q {
            let b = preimage(x);
            assert!(b == (x + x / 1023).min((1 << 23) - 1) && b - (b >> 10) == x);
        }
        assert_eq!((0..23).map(weight).sum::<u32>(), Q - 1);
    }

    #[test]
    fn planes_hold_the_bits() {
        let values: Vec<u32> = (0..150u32).map(|i| i.wrapping_mul(0x9e37_79b9)).collect();
        let (all, mut back) = (planes(&values, 32), vec![0; 150]);
        (0..32).for_each(|b| add_plane(&mut back, &all[b], 1 << b));
        assert!(
            back == values && (0..150).all(|i| all[5][i / 64] >> (i % 64) & 1 == (values[i] >> 5 & 1) as u64)
        );
        assert!(all.iter().all(|p| p[2] >> 22 == 0));
    }

    #[test]
    fn the_remainder_is_rounded_up() {
        for d in [0, 1, 31, 32, 33, 4190208, Q - 1] {
            let (j, rest) = grid(d, 14);
            let exact = 16.0 * d as f64 - j as f64 * Q as f64 / 16384.0;
            assert!(rest == exact.ceil() as i64 && exact.abs() <= Q as f64 / 32768.0);
        }
    }
}
