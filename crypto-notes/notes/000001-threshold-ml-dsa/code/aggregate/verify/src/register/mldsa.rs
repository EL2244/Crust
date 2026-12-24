//! The steps of FIPS 204 on public keys that a key table needs, several keys at once.
use crate::keccak::Wide;
use crate::keccak::permute_wide;
pub use crate::register::fq::Q;
use crate::register::fq::canon;
use crate::register::fq::powq;
use crate::register::fq::to_mont;
use crate::shake::RATE;
use crate::shake::absorb_bytes;
use crate::shake::keccak_p;
use crate::shake::shake256_many;
use alloc::vec;
use alloc::vec::Vec;

/// Coefficients of a polynomial.
pub const N: usize = 256;
/// Rows of the matrix A.
pub const K: usize = 6;
/// Columns of the matrix A.
pub const L: usize = 5;
/// Bytes of a public key. Each string of this length is a key.
pub const PK_BYTES: usize = 32 + 320 * K;
/// A polynomial with coefficients below q.
pub type Poly = [u32; N];

/// pkDecode (Algorithm 23).
pub fn pk_decode(pk: &[u8; PK_BYTES]) -> ([u8; 32], [Poly; K]) {
    let rho = core::array::from_fn(|i| pk[i]);
    let mut t1 = [[0u32; N]; K];
    for (c, four) in pk[32..].as_chunks::<5>().0.iter().zip(t1.as_flattened_mut().as_chunks_mut::<4>().0) {
        let x = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], 0, 0, 0]);
        for (j, t) in four.iter_mut().enumerate() {
            *t = (x >> (10 * j) & 0x3ff) as u32;
        }
    }
    (rho, t1)
}

/// tr = H(pk, 64) for each key.
pub fn tr_many(pks: &[&[u8; PK_BYTES]]) -> Vec<[u8; 64]> {
    let mut out = vec![0u64; 8 * pks.len()];
    shake256_many(pks.len(), 8, |i| [&pks[i][..], &[]], &mut out);
    out.as_chunks::<8>()
        .0
        .iter()
        .map(|w| core::array::from_fn(|i| (w[i / 8] >> (8 * (i % 8))) as u8))
        .collect()
}

/// SHAKE256 of the parts in a row.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    let (mut s, mut at) = ([0u64; 25], 0);
    for p in parts {
        absorb_bytes(&mut s, &mut at, p);
    }
    s[at / 8] ^= 0x1f << (8 * (at % 8));
    s[RATE - 1] ^= 1 << 63;
    for block in out.chunks_mut(8 * RATE) {
        keccak_p(&mut s, 24);
        for (j, b) in block.iter_mut().enumerate() {
            *b = (s[j / 8] >> (8 * (j % 8))) as u8;
        }
    }
}

/// Words of a block of SHAKE128.
const RATE128: usize = 21;

/// ExpandA (Algorithm 32) for each seed, entry after entry by rows.
pub fn expand_a_many(rhos: &[[u8; 32]]) -> Vec<Poly> {
    let jobs = rhos.len() * K * L;
    let mut out = vec![[0u32; N]; jobs];
    // Eight sponges side by side. A lane takes the next polynomial when its own is full.
    let mut s: Wide = [[0; 8]; 25];
    let (mut job, mut got, mut next, mut live) = ([0usize; 8], [0usize; 8], 0usize, 0u8);
    loop {
        for k in 0..8 {
            if live >> k & 1 == 0 && next < jobs {
                let e = next % (K * L);
                let st = seed_block(&rhos[next / (K * L)], (e % L) as u8, (e / L) as u8);
                for (w, x) in st.iter().enumerate() {
                    s[w][k] = *x;
                }
                (job[k], got[k], live) = (next, 0, live | 1 << k);
                next += 1;
            }
        }
        if live == 0 {
            return out;
        }
        permute_wide(&mut s, live, 24);
        let was = live;
        for k in (0..8).filter(|k| was >> k & 1 == 1) {
            let st: [u64; 25] = core::array::from_fn(|w| s[w][k]);
            got[k] = take_block(&st, &mut out[job[k]], got[k]);
            if got[k] == N {
                live &= !(1 << k);
            }
        }
    }
}

/// The state of SHAKE128 after rho, s, r and the padding, before the first permutation.
fn seed_block(rho: &[u8; 32], s: u8, r: u8) -> [u64; 25] {
    let mut st = [0u64; 25];
    for (w, c) in st.iter_mut().zip(rho.as_chunks::<8>().0) {
        *w = u64::from_le_bytes(*c);
    }
    st[4] = s as u64 | (r as u64) << 8 | 0x1f << 16;
    st[RATE128 - 1] = 0x80 << 56;
    st
}

/// Adds the coefficients of one block to out from place n on (Algorithm 14), and gives the new count.
fn take_block(st: &[u64; 25], out: &mut Poly, mut n: usize) -> usize {
    let mut b = [0u8; 8 * RATE128];
    for (d, x) in b.as_chunks_mut::<8>().0.iter_mut().zip(st) {
        d.copy_from_slice(&x.to_le_bytes());
    }
    for t in b.as_chunks::<3>().0 {
        let z = t[0] as u32 | (t[1] as u32) << 8 | ((t[2] & 0x7f) as u32) << 16;
        if z < Q {
            out[n] = z;
            n += 1;
            if n == N {
                break;
            }
        }
    }
    n
}

#[inline(always)]
const fn mont(a: u32, b: u32) -> u32 {
    canon(crate::register::fq::mont(a, b))
}
/// The powers of 1753 in the order of Appendix B, in Montgomery form.
const ZETAS: [u32; N] = {
    let mut z = [0u32; N];
    let mut m = 0;
    while m < N {
        z[m] = to_mont(powq(1753, (m as u8).reverse_bits() as u64));
        m += 1;
    }
    z
};
/// 1/256 modulo q, in Montgomery form.
const F_MONT: u32 = to_mont(8_347_681);

fn add_q(a: u32, b: u32) -> u32 {
    let s = a.wrapping_add(b);
    if s >= Q { s - Q } else { s }
}

fn sub_q(a: u32, b: u32) -> u32 {
    if a >= b { a - b } else { a.wrapping_add(Q).wrapping_sub(b) }
}

/// The inverse transform (Algorithm 42).
pub fn intt(w: &mut Poly) {
    let (mut m, mut len) = (N, 1);
    while len < N {
        let mut start = 0;
        while start < N {
            m -= 1;
            // The standard multiplies by -zeta. This multiplies by zeta and swaps the subtraction.
            let z = ZETAS[m];
            for j in start..start + len {
                let (t, u) = (w[j], w[j + len]);
                w[j] = add_q(t, u);
                w[j + len] = mont(sub_q(u, t), z);
            }
            start += 2 * len;
        }
        len *= 2;
    }
    for x in w.iter_mut() {
        *x = mont(*x, F_MONT);
    }
}
