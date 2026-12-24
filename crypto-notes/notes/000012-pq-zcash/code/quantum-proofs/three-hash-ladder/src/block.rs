//! The Keccak block: six rounds of Keccak-f[1600] in 184 words, as matrices A, B, C over F2 with Az * Bz = Cz.
//! A column or row is a bit i of a word j. Lane x + 5y of a state is one word.
use prover::block::{ix, Kind, Mats, RW};
use prover::fast::{F8, W8};
use prover::field::*;
use std::sync::OnceLock;

pub const ROUNDS: usize = 6;
/// The states a1 to a5 come first. The wiring reaches the words from IN on.
pub const IN: usize = 125;
pub const OUT: usize = 150;
pub const CONTROL: usize = 175;
/// x, y, the carries, the carry word (bit 0 out, bit 1 in) and x & y
pub const ADDER: usize = 176;
pub const FREE: usize = 181;
pub const WORDS: usize = 184;
/// Row words: 25 for each round, then three for the adder.
const ADDER_ROW: usize = 25 * ROUNDS;
const ROWS: usize = ADDER_ROW + 3;

pub static KECCAK: Kind =
    Kind { name: "keccak", io: IN, public: 128, adder: ADDER, aux: FREE, trace, mats, left, right };

/// The rotation of lane x + 5y in the step rho.
const RHO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
/// The round constants, with bit k standing for bit 2^k - 1.
const RC: [u8; 24] = [
    0x01, 0x1a, 0x5e, 0x70, 0x1f, 0x21, 0x79, 0x55, 0x0e, 0x0c, 0x35, 0x26, 0x3f, 0x4f, 0x5d, 0x53, 0x52, 0x48, 0x16,
    0x66, 0x79, 0x58, 0x21, 0x74,
];

/// The first word of state i.
pub const fn state(i: usize) -> usize {
    match i {
        0 => IN,
        ROUNDS => OUT,
        _ => 25 * (i - 1),
    }
}
/// The lane that the step pi moves to lane l.
const fn source(l: usize) -> usize {
    let (x, y) = (l % 5, l / 5);
    (x + 3 * y) % 5 + 5 * x
}
/// The lane d places further along the row of lane l.
const fn along(l: usize, d: usize) -> usize {
    l - l % 5 + (l % 5 + d) % 5
}
/// The control word of block q of a permutation: seven bits for each round.
pub fn control(q: usize) -> u64 {
    (0..ROUNDS).fold(0, |w, i| w | (RC[ROUNDS * q + i] as u64) << (7 * i))
}
fn round_constant(control: u64, i: usize) -> u64 {
    (0..7).fold(0, |w, k| w | (control >> (7 * i + k) & 1) << ((1 << k) - 1))
}

/// pi rho theta
fn linear(a: &[u64; 25]) -> [u64; 25] {
    let p: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
    let d: [u64; 5] = std::array::from_fn(|x| p[(x + 4) % 5] ^ p[(x + 1) % 5].rotate_left(1));
    std::array::from_fn(|l| {
        let s = source(l);
        (a[s] ^ d[s % 5]).rotate_left(RHO[s])
    })
}
fn chi(b: &[u64; 25], rc: u64) -> [u64; 25] {
    let mut a = std::array::from_fn(|l| b[l] ^ !b[along(l, 1)] & b[along(l, 2)]);
    a[0] ^= rc;
    a
}
/// The six rounds that a control word names.
pub fn rounds(a: &[u64; 25], control: u64) -> [u64; 25] {
    (0..ROUNDS).fold(*a, |a, i| chi(&linear(&a), round_constant(control, i)))
}
/// Keccak-f[1600]
pub fn permute(a: &[u64; 25]) -> [u64; 25] {
    (0..4).fold(*a, |a, q| rounds(&a, control(q)))
}

/// Fills the derived words of z from its inputs, and writes Az and Bz.
pub fn trace(z: &mut [u64], a: &mut [u64; RW], b: &mut [u64; RW]) {
    let mut s: [u64; 25] = z[IN..IN + 25].try_into().unwrap();
    for i in 0..ROUNDS {
        let beta = linear(&s);
        for l in 0..25 {
            (a[25 * i + l], b[25 * i + l]) = (beta[along(l, 1)], beta[along(l, 2)]);
        }
        s = chi(&beta, round_constant(z[CONTROL], i));
        z[state(i + 1)..][..25].copy_from_slice(&s);
    }
    let (x, y, carry_in) = (z[ADDER], z[ADDER + 1], z[ADDER + 3] >> 1 & 1);
    let sum = x as u128 + y as u128 + carry_in as u128;
    let c = sum as u64 ^ x ^ y;
    z[ADDER + 2..FREE].copy_from_slice(&[c, carry_in << 1 | (sum >> 64) as u64, x & y]);
    a[ADDER_ROW..].fill(0);
    b[ADDER_ROW..].fill(0);
    (a[ADDER_ROW], b[ADDER_ROW]) = (x ^ c, y ^ c);
    (a[ADDER_ROW + 2], b[ADDER_ROW + 2]) = (x, y);
}

/// The columns of each row, written from the constraint. A column that is listed twice cancels.
fn entries() -> [Vec<Vec<usize>>; 3] {
    let mut m: [Vec<Vec<usize>>; 3] = std::array::from_fn(|_| vec![vec![]; 1 << 14]);
    for i in 0..ROUNDS {
        let beta = |l: usize, bit: usize| {
            let s = source(l);
            let k = (bit + 64 - RHO[s] as usize) % 64;
            let mut v = vec![ix(state(i) + s, k)];
            for y in 0..5 {
                v.push(ix(state(i) + (s % 5 + 4) % 5 + 5 * y, k));
                v.push(ix(state(i) + (s % 5 + 1) % 5 + 5 * y, (k + 63) % 64));
            }
            v
        };
        for l in 0..25 {
            for bit in 0..64 {
                let r = ix(25 * i + l, bit);
                m[0][r] = beta(along(l, 1), bit);
                m[1][r] = beta(along(l, 2), bit);
                m[2][r] = [vec![ix(state(i + 1) + l, bit)], beta(l, bit), beta(along(l, 2), bit)].concat();
            }
        }
        for k in 0..7 {
            m[2][ix(25 * i, (1 << k) - 1)].push(ix(CONTROL, 7 * i + k));
        }
    }
    let [x, y, c, co, and] = [0, 1, 2, 3, 4].map(|j| move |bit: usize| ix(ADDER + j, bit));
    for bit in 0..64 {
        // (x + c)(y + c) + c is the next carry
        let r = ix(ADDER_ROW, bit);
        (m[0][r], m[1][r]) = (vec![x(bit), c(bit)], vec![y(bit), c(bit)]);
        m[2][r] = vec![c(bit), if bit < 63 { c(bit + 1) } else { co(0) }];
        // the first carry is the carry in, and the carry word has two bits
        m[2][ix(ADDER_ROW + 1, bit)] = match bit {
            0 => vec![],
            1 => vec![c(0), co(1)],
            _ => vec![co(bit)],
        };
        let r = ix(ADDER_ROW + 2, bit);
        (m[0][r], m[1][r], m[2][r]) = (vec![x(bit)], vec![y(bit)], vec![and(bit)]);
    }
    m
}
pub fn mats() -> &'static Mats {
    static M: OnceLock<Mats> = OnceLock::new();
    M.get_or_init(|| {
        let mut m = Mats { ptr: Default::default(), col: Default::default() };
        for (k, rows) in entries().into_iter().enumerate() {
            m.ptr[k].push(0);
            for mut r in rows {
                r.sort();
                m.col[k].extend(r.chunk_by(|a, b| a == b).filter(|g| g.len() % 2 == 1).map(|g| g[0] as u16));
                m.ptr[k].push(m.col[k].len() as u32);
            }
        }
        m
    })
}
fn row(k: usize, r: usize) -> &'static [u16] {
    let m = mats();
    &m.col[k][m.ptr[k][r] as usize..m.ptr[k][r + 1] as usize]
}
/// Whether z satisfies every constraint, from the matrices.
pub fn check(z: &[u64]) -> bool {
    let at = |k: usize, r: usize| row(k, r).iter().fold(0, |s, &y| s ^ z[y as usize & 255] >> (y >> 8) & 1);
    (0..1 << 14).all(|r| at(0, r) & at(1, r) == at(2, r))
}

/// u^T (c0 A + c1 B + c2 C) for u = lo(bit) ew(word), by running the linear layer backwards.
pub fn left(c: [F; 3], lo: &[F], ew: &[F]) -> Vec<F> {
    let mut o = vec![F::ZERO; 1 << 14];
    for i in 0..ROUNDS {
        let e = &ew[25 * i..25 * i + 25];
        let (mut t, mut d) = ([[F::ZERO; 64]; 25], [[F::ZERO; 64]; 5]);
        for l in 0..25 {
            // lane l of beta is read by the rows l, l - 1 and l - 2
            let g = c[2] * e[l] + c[0] * e[along(l, 4)] + (c[1] + c[2]) * e[along(l, 3)];
            let (s, next) = (source(l), c[2] * e[l]);
            for k in 0..64 {
                t[s][k] = g * lo[(k + RHO[s] as usize) % 64];
                d[s % 5][k] += t[s][k];
                o[ix(state(i + 1) + l, k)] += next * lo[k];
            }
        }
        for s in 0..25 {
            for k in 0..64 {
                o[ix(state(i) + s, k)] += t[s][k] + d[(s + 1) % 5][k] + d[(s + 4) % 5][(k + 1) % 64];
            }
        }
        for k in 0..7 {
            o[ix(CONTROL, 7 * i + k)] += c[2] * e[0] * lo[(1 << k) - 1];
        }
    }
    for j in ADDER_ROW..ROWS {
        for bit in 0..64 {
            for k in 0..3 {
                let u = c[k] * lo[bit] * ew[j];
                row(k, ix(j, bit)).iter().for_each(|&y| o[y as usize] += u);
            }
        }
    }
    o
}

/// (c0 A + c1 B + c2 C) v for v = ej(word) eb(bit), at entry 8 word + bit / 8.
/// A lane of beta is u eb rotated by rho, plus w eb rotated by one more.
pub fn right(ej: &[F], eb: &[F], c: &[F]) -> Vec<F8> {
    let rotated: Vec<Vec<F8>> =
        (0..65).map(|r| F8::pack(&(0..64).map(|k| eb[(k + 128 - r) % 64]).collect::<Vec<_>>())).collect();
    let mut o = Vec::with_capacity(8 * ROWS);
    for i in 0..ROUNDS {
        let a = &ej[state(i)..state(i) + 25];
        let p: [F; 5] = std::array::from_fn(|x| a[x] + a[x + 5] + a[x + 10] + a[x + 15] + a[x + 20]);
        for l in 0..25 {
            let mut w = [W8::zero(); 8];
            let mut add = |k: F, r: usize| {
                let k = F8::all(&k);
                (0..8).for_each(|g| w[g].fma(k, rotated[r][g]));
            };
            add(c[2] * ej[state(i + 1) + l], 0);
            for (d, k) in [(0, c[2]), (1, c[0]), (2, c[1] + c[2])] {
                let s = source(along(l, d));
                add(k * (a[s] + p[(s + 4) % 5]), RHO[s] as usize);
                add(k * p[(s + 1) % 5], RHO[s] as usize + 1);
            }
            o.extend(w.map(|x| x.red()));
        }
        let mut rc = [F::ZERO; 64];
        for k in 0..7 {
            rc[(1 << k) - 1] = c[2] * ej[CONTROL] * eb[7 * i + k];
        }
        for (x, y) in o[200 * i..].iter_mut().zip(F8::pack(&rc)) {
            *x = x.add(y);
        }
    }
    for j in ADDER_ROW..ROWS {
        let at = |k: usize, bit: usize| {
            row(k, ix(j, bit)).iter().fold(F::ZERO, |s, &y| s + ej[y as usize & 255] * eb[y as usize >> 8])
        };
        o.extend(F8::pack(&(0..64).map(|b| c[0] * at(0, b) + c[1] * at(1, b) + c[2] * at(2, b)).collect::<Vec<_>>()));
    }
    o
}
