//! Lanes of vectors of bits by a public list. The planes of a lane go into one byte, so that a lane moves at once.
use crate::program::Plan;
use crate::program::Wire;
use crate::store::Data;
use zeroize::Zeroize;

/// Transposes eight bytes as a matrix of bits.
#[inline(always)]
fn turn(mut x: u64) -> u64 {
    let t = (x ^ (x >> 7)) & 0x00aa_00aa_00aa_00aa;
    x ^= t ^ (t << 7);
    let t = (x ^ (x >> 14)) & 0x0000_cccc_0000_cccc;
    x ^= t ^ (t << 14);
    let t = (x ^ (x >> 28)) & 0x0000_0000_f0f0_f0f0;
    x ^ t ^ (t << 28)
}

/// Exchanges the upper parts of a with the lower parts of b, for parts of J bits.
#[inline(always)]
fn swap<const J: usize>(v: &mut [u64; 8], a: usize, b: usize) {
    let t = ((v[a] >> J) ^ v[b]) & (u64::MAX / ((1 << J) + 1));
    v[a] ^= t << J;
    v[b] ^= t;
}

/// Transposes eight words as a matrix of bytes.
#[inline(always)]
fn turn_bytes(v: &mut [u64; 8]) {
    for i in 0..4 {
        swap::<32>(v, i, i + 4);
    }
    for i in 0..4 {
        swap::<16>(v, i + (i & 2), i + (i & 2) + 2);
    }
    for i in 0..4 {
        swap::<8>(v, 2 * i, 2 * i + 1);
    }
}

/// Writes one byte for each lane from place at on, with bit c from plane c, and zeros up to the end of the last word.
fn spread(planes: &[u64], m: usize, out: &mut [u8], at: usize) {
    let (words, mut v) = (planes.len() / m, [0u64; 8]);
    for w in 0..words {
        v = [0; 8];
        for c in 0..m {
            v[c] = planes[c * words + w];
        }
        turn_bytes(&mut v);
        let to = &mut out[at + 64 * w..at + 64 * (w + 1)];
        for k in 0..8 {
            to[8 * k..8 * k + 8].copy_from_slice(&turn(v[k]).to_le_bytes());
        }
    }
    v.zeroize();
}

/// The planes of the lanes that by names among the joined vectors. A number past the last lane gives zero.
pub fn lanes(plan: &Plan, of: &[Data], from: &[Wire], by: &[u32], m: usize) -> Vec<u64> {
    let mut total = 0;
    for i in 0..from.len() {
        total += plan.nodes[from[i].0].count;
    }
    let (mut bytes, mut at, words) = (vec![0u8; total + 64], 0, by.len().div_ceil(64));
    for i in 0..from.len() {
        spread(of[from[i].0].words(), m, &mut bytes, at);
        at += plan.nodes[from[i].0].count;
    }
    let (source, mut out) = (&bytes[..total + 1], vec![0u64; m * words]);
    let (mut run, mut v) = ([0u8; 64], [0u64; 8]);
    for w in 0..words {
        let these = &by[64 * w..if by.len() < 64 * (w + 1) { by.len() } else { 64 * (w + 1) }];
        run = [0; 64];
        for l in 0..these.len() {
            run[l] = source[if (these[l] as usize) < total { these[l] as usize } else { total }];
        }
        for k in 0..8 {
            v[k] = turn(crate::lanes::word(&run, k));
        }
        turn_bytes(&mut v);
        for c in 0..m {
            out[c * words + w] = v[c];
        }
    }
    bytes.zeroize();
    run.zeroize();
    v.zeroize();
    out
}
