//! The two blocks. The full block is the baseline's, with the 256 constraints of D1 as an option.
//! The layered block commits to every fourth carry (Section 2 of the page).
use crate::dag::*;
use prover::block as full;
use prover::block::{CTL, J_AND, J_C, J_CO, J_CUR, J_K, J_LF, J_M, J_OUT, J_T, J_X, J_Y, RW};
use prover::hash::*;
use std::arch::x86_64::_pext_u32;
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind {
    Full,
    FullWholeOutput,
    Layered,
}
/// Rows of a block's matrices. A column is (word) + 256 (bit + 64 part); part 0 is the committed bits.
pub const ROWS: usize = 1 << 14;
pub fn column(part: usize, word: usize, bit: usize) -> usize {
    (64 * part + bit) << 8 | word
}
const LENGTH_AND_FLAGS: u64 = 0xff_0000_00ff;
const ROTATIONS: [u32; 4] = [16, 12, 8, 7];

/// Where the layered block keeps the word that the circuit builder numbers j: 44 words of advice, two
/// auxiliary words, the 27 input, output and adder words from 46, and further auxiliary words from 73.
pub const fn moved(j: usize) -> usize {
    if j < full::J_AUX {
        j - 120
    } else if j < full::J_AUX + 2 {
        j - full::J_AUX + ADVICE_WORDS
    } else {
        j - 122
    }
}
pub const ADVICE_WORDS: usize = 44;
/// words of gates in layers 1 to 3, and in layer 4
pub const WIRE_WORDS: usize = 42;
pub const LAYER_WORDS: [usize; 4] = [42, 42, 42, 60];
const ADDITIONS: usize = 336;
const FIRST_ROTATION_BIT: usize = 7 * ADDITIONS;
/// Gate words of layer 4 for the kept constraints and D1, and row words of C1.
const G_SELECT: usize = 42;
const G_UPPER: usize = 54;
const G_ADDER: usize = 58;
const G_AND: usize = 59;
const C1_OUT: usize = 7;
const C1_ADDER: usize = 11;
/// Row of gate (word, bit) of layer m = 1..4.
pub fn gate_row(m: usize, word: usize, bit: usize) -> usize {
    (m - 1) << 12 | bit << 6 | word
}

fn start_state(k: &[u64], t: u64, lf: u64) -> [u32; 16] {
    let one = 0u32.wrapping_sub((lf >> CTL & 1) as u32);
    let half = |w: u64, i: usize| (w >> (32 * (i & 1))) as u32;
    std::array::from_fn(|i| match i {
        0..8 => half(k[i / 2], i),
        8..12 => IV[i - 8] & one,
        _ => half([t, lf & LENGTH_AND_FLAGS][(i - 12) / 2], i),
    })
}
fn join(v: &[u32], w: usize) -> u64 {
    v[2 * w] as u64 | (v[2 * w + 1] as u64) << 32
}
/// The final state of the 56 quarter-rounds; lf holds the control bits.
fn run(k: &[u64], m: &[u64], t: u64, lf: u64) -> [u32; 16] {
    let mut v = start_state(k, t, lf);
    let m: [u32; 16] = std::array::from_fn(|i| (m[i / 2] >> (32 * (i & 1))) as u32);
    for r in 0..7 {
        for g in 0..8 {
            let [a, b, c, d] = GI[g];
            for hf in 0..2 {
                v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[SCHED[r][2 * g + hf]]);
                v[d] = (v[d] ^ v[a]).rotate_right(ROTATIONS[2 * hf]);
                v[c] = v[c].wrapping_add(v[d]);
                v[b] = (v[b] ^ v[c]).rotate_right(ROTATIONS[2 * hf + 1]);
            }
        }
    }
    v
}
/// Bytes 32 to 63 of output block t of keyed BLAKE3 on 64 bytes.
pub fn upper_output(t: u64, k: &Dg, m: &[u64; 8]) -> Dg {
    let v = run(k, m, t, LF | 1 << CTL);
    std::array::from_fn(|w| join(&v[8..], w) ^ k[w])
}

/// Fills the derived words of a full block, and the columns A z and B z.
pub fn trace_full(kind: Kind, z: &mut [u64], a: &mut [u64; RW], b: &mut [u64; RW]) {
    full::trace(z, a, b);
    if kind == Kind::FullWholeOutput {
        let v = run(&z[J_K..], &z[J_M..], z[J_T], z[J_LF]);
        for w in 0..4 {
            a[187 + w] = 0u64.wrapping_sub(z[J_LF] >> 63);
            b[187 + w] = z[J_CUR + w] ^ z[J_K + w] ^ join(&v[8..], w);
        }
    }
}

/// Fills the advice, output and adder words of a layered block, and the operands a[m - 1], b[m - 1] of the gates of layer m.
pub fn trace_layered(z: &mut [u64], a: [&mut [u64]; 4], b: [&mut [u64]; 4]) {
    let w = |j: usize| z[moved(j)];
    let (k, lf) = ([w(J_K), w(J_K + 1), w(J_K + 2), w(J_K + 3)], w(J_LF));
    let m: [u32; 16] = std::array::from_fn(|i| (w(J_M + i / 2) >> (32 * (i & 1))) as u32);
    let mut v = start_state(&k, w(J_T), lf);
    let (mut oa, mut ob) = ([[0u8; ADDITIONS]; 4], [[0u8; ADDITIONS]; 4]);
    let mut advice = [0u64; ADVICE_WORDS + 1];
    let mut put = |at: usize, bits: u32| {
        advice[at / 64] |= (bits as u64) << (at % 64);
        advice[at / 64 + 1] |= (bits as u64) >> 1 >> (63 - at % 64);
    };
    let every_fourth = |x: u32, l: usize| unsafe { _pext_u32(x, 0x1111_1111 << l) };
    let (mut n, mut rot) = (0, 0);
    for r in 0..7 {
        for g in 0..8 {
            let [ia, ib, ic, id] = GI[g];
            for hf in 0..2 {
                let mut add = |x: u32, y: u32| {
                    let s = x.wrapping_add(y);
                    let c = s ^ x ^ y;
                    for l in 0..4 {
                        let keep = if l == 3 { 0x7f } else { 0xff };
                        oa[l][n] = (every_fourth(x ^ c, l) & keep) as u8;
                        ob[l][n] = (every_fourth(y ^ c, l) & keep) as u8;
                    }
                    put(7 * n, every_fourth(c, 0) >> 1);
                    n += 1;
                    s
                };
                let s = add(v[ia], v[ib]);
                v[ia] = add(s, m[SCHED[r][2 * g + hf]]);
                v[id] = (v[id] ^ v[ia]).rotate_right(ROTATIONS[2 * hf]);
                v[ic] = add(v[ic], v[id]);
                v[ib] = (v[ib] ^ v[ic]).rotate_right(ROTATIONS[2 * hf + 1]);
            }
            if 8 * r + g < 52 {
                put(FIRST_ROTATION_BIT + 8 * rot, every_fourth(v[ib], 0));
                rot += 1;
            }
        }
    }
    z[..ADVICE_WORDS].copy_from_slice(&advice[..ADVICE_WORDS]);
    for l in 0..4 {
        for j in 0..WIRE_WORDS {
            a[l][j] = u64::from_le_bytes(oa[l][8 * j..8 * j + 8].try_into().unwrap());
            b[l][j] = u64::from_le_bytes(ob[l][8 * j..8 * j + 8].try_into().unwrap());
        }
    }
    for i in 0..4 {
        z[moved(J_OUT + i)] = join(&v, i) ^ join(&v[8..], i);
        a[3][G_UPPER + i] = 0u64.wrapping_sub(lf >> 63);
        b[3][G_UPPER + i] = z[moved(J_CUR + i)] ^ k[i] ^ join(&v[8..], i);
        for (j, child) in [J_K, J_M, J_M + 4].into_iter().enumerate() {
            a[3][G_SELECT + 4 * j + i] = 0u64.wrapping_sub(lf >> (CTL + 1 + 2 * j + i / 2) & 1);
            b[3][G_SELECT + 4 * j + i] = z[moved(J_CUR + i)] ^ z[moved(child + i)];
        }
    }
    let (x, y, co) = (z[moved(J_X)], z[moved(J_Y)], z[moved(J_CO)]);
    let s = x as u128 + y as u128 + (co >> 1 & 1) as u128;
    let c = s as u64 ^ x ^ y;
    (z[moved(J_C)], z[moved(J_CO)], z[moved(J_AND)]) = (c, co & 2 | (s >> 64) as u64, x & y);
    (a[3][G_ADDER], b[3][G_ADDER], a[3][G_AND], b[3][G_AND]) = (x ^ c, y ^ c, x, y);
}

type Word = Vec<Node>;
fn xor(d: &mut Dag, a: &[Node], b: &[Node]) -> Word {
    a.iter().zip(b).map(|(x, y)| d.xor(*x, *y)).collect()
}
fn rotate(mut a: Word, n: u32) -> Word {
    a.rotate_left(n as usize);
    a
}
/// bits of the 32-bit half q of the words, which are placed by at
fn half(d: &mut Dag, at: fn(usize) -> usize, q: usize) -> Word {
    (0..32).map(|i| d.input(column(0, at(q / 2), 32 * (q & 1) + i))).collect()
}
fn word(d: &mut Dag, at: fn(usize) -> usize, j: usize) -> Word {
    (0..64).map(|i| d.input(column(0, at(j), i))).collect()
}
fn start_forms(d: &mut Dag, at: fn(usize) -> usize) -> Vec<Word> {
    let one = d.input(column(0, at(J_LF), CTL));
    (0..16)
        .map(|i| match i {
            0..8 => half(d, at, 2 * J_K + i),
            8..12 => (0..32).map(|b| if IV[i - 8] >> b & 1 == 1 { one } else { 0 }).collect(),
            12..14 => half(d, at, 2 * J_T + i - 12),
            _ => (0..32).map(|b| if b < 8 { d.input(column(0, at(J_LF), 32 * (i - 14) + b)) } else { 0 }).collect(),
        })
        .collect()
}
/// The constraints on the 27 words that both blocks keep, and those on the outputs. The closure takes
/// (which, word, forms a, b, c): selectors 0, upper output 1, adder 2, AND 3, output 4, carry in and out 5.
fn kept(d: &mut Dag, at: fn(usize) -> usize, v: &[Word], upper: bool, put: &mut dyn FnMut(&mut Dag, usize, usize, [&[Node]; 3])) {
    let zero = vec![0; 64];
    for w in 0..4 {
        let cur = word(d, at, J_CUR + w);
        for (j, child) in [J_K, J_M, J_M + 4].into_iter().enumerate() {
            let (s, c) = (d.input(column(0, at(J_LF), CTL + 1 + 2 * j + w / 2)), word(d, at, child + w));
            let diff = xor(d, &cur, &c);
            put(d, 0, 4 * j + w, [&vec![s; 64], &diff, &zero]);
        }
        let (lo, hi) = ([&v[2 * w][..], &v[2 * w + 1]].concat(), [&v[8 + 2 * w][..], &v[9 + 2 * w]].concat());
        if upper {
            let (s, key) = (d.input(column(0, at(J_LF), 63)), word(d, at, J_K + w));
            let t = xor(d, &cur, &key);
            let t = xor(d, &t, &hi);
            put(d, 1, w, [&vec![s; 64], &t, &zero]);
        }
        let (out, t) = (word(d, at, J_OUT + w), xor(d, &lo, &hi));
        let t = xor(d, &out, &t);
        put(d, 4, w, [&zero, &zero, &t]);
    }
    let [x, y, c, co, and] = [J_X, J_Y, J_C, J_CO, J_AND].map(|j| word(d, at, j));
    let next: Word = (0..64).map(|i| d.xor(c[i], if i < 63 { c[i + 1] } else { co[0] })).collect();
    let (xc, yc) = (xor(d, &x, &c), xor(d, &y, &c));
    put(d, 2, 0, [&xc, &yc, &next]);
    put(d, 3, 0, [&x, &y, &and]);
    let ends: Word = (0..64)
        .map(|i| {
            if i == 0 {
                0
            } else if i == 1 {
                d.xor(c[0], co[1])
            } else {
                co[i]
            }
        })
        .collect();
    put(d, 5, 0, [&zero, &zero, &ends]);
}

/// The baseline's matrices A, B, C, with row 256 bit + word.
fn build_full(upper: bool) -> Dag {
    let at: fn(usize) -> usize = |j| j;
    let d = &mut Dag::new(3, ROWS);
    let put = |d: &mut Dag, q: usize, t: [&[Node]; 3]| {
        for k in 0..3 {
            for (i, e) in t[k].iter().enumerate() {
                d.rows[k][full::ix(q / 2, 32 * (q & 1) + i)] = *e;
            }
        }
    };
    // the sum o is committed, and the carries are s + y + o
    let add = |d: &mut Dag, q: usize, s: &Word, y: &Word, o: &Word| {
        let (mut a, mut b) = (xor(d, o, y), xor(d, o, s));
        let c = xor(d, &a, s);
        (a[31], b[31]) = (0, 0);
        let next: Word = (0..32).map(|i| if i < 31 { d.xor(c[i], c[i + 1]) } else { c[0] }).collect();
        put(d, q, [&a, &b, &next]);
    };
    let stored = |q: usize| if q < 312 { q } else { q - (q - 312) / 6 };
    let mut v = start_forms(d, at);
    let mut q = 0;
    for r in 0..7 {
        for g in 0..8 {
            let [ia, ib, ic, id] = GI[g];
            for hf in 0..2 {
                let (m, majority) = (half(d, at, 2 * J_M + SCHED[r][2 * g + hf]), half(d, at, stored(q)));
                let (am, bm, jm) = (xor(d, &v[ia], &m), xor(d, &v[ib], &m), xor(d, &majority, &m));
                put(d, q, [&am, &bm, &jm]);
                let s = xor(d, &am, &v[ib]);
                let y: Word = (0..32).map(|i| if i == 0 { 0 } else { majority[i - 1] }).collect();
                let o = half(d, at, stored(q + 1));
                add(d, q + 1, &s, &y, &o);
                v[id] = rotate(xor(d, &v[id], &o), ROTATIONS[2 * hf]);
                v[ia] = o;
                // the last four sums are not stored: the output words determine them
                let o = if q >= 312 && hf == 1 {
                    let (out, a) = (half(d, at, 2 * J_OUT + ic - 8), half(d, at, stored(312 + 6 * (ic - 8) + 4)));
                    xor(d, &out, &a)
                } else {
                    half(d, at, stored(q + 2))
                };
                add(d, q + 2, &v[ic].clone(), &v[id].clone(), &o);
                v[ib] = rotate(xor(d, &v[ib], &o), ROTATIONS[2 * hf + 1]);
                v[ic] = o;
                q += 3;
            }
        }
    }
    kept(d, at, &v, upper, &mut |d, which, w, t| put(d, 2 * ([168, 187, 184, 186, 180, 185][which] + w), t));
    std::mem::take(d)
}

/// The matrices A, B, C0, C1 of the four layers, with the rows of gate_row.
fn build_layered() -> Dag {
    let d = &mut Dag::new(4, ROWS);
    let advice = |d: &mut Dag, at: usize| d.input(column(0, at / 64, at % 64));
    let mut n = 0;
    let mut add = |d: &mut Dag, x: &Word, y: &Word| -> Word {
        let mut c = 0;
        let sum = (0..32).map(|i| {
            let (a, b) = (d.xor(x[i], c), d.xor(y[i], c));
            let (m, w, bit) = (i % 4 + 1, n / 8, 8 * (n % 8) + i / 4);
            if i < 31 {
                let r = gate_row(m, w, bit);
                (d.rows[0][r], d.rows[1][r]) = (a, b);
                if m < 4 {
                    let wire = d.input(column(m, w, bit));
                    c = d.xor(wire, c);
                } else {
                    let next = advice(d, 7 * n + i / 4);
                    d.rows[2][r] = d.xor(c, next);
                    c = next;
                }
            }
            d.xor(a, y[i])
        });
        let sum = sum.collect();
        n += 1;
        sum
    };
    let mut v = start_forms(d, moved);
    let mut rot = 0;
    for r in 0..7 {
        for g in 0..8 {
            let [ia, ib, ic, id] = GI[g];
            for hf in 0..2 {
                let m = half(d, moved, 2 * J_M + SCHED[r][2 * g + hf]);
                let s = add(d, &v[ia], &v[ib]);
                v[ia] = add(d, &s, &m);
                v[id] = rotate(xor(d, &v[id], &v[ia]), ROTATIONS[2 * hf]);
                v[ic] = add(d, &v[ic], &v[id]);
                v[ib] = rotate(xor(d, &v[ib], &v[ic]), ROTATIONS[2 * hf + 1]);
            }
            for q in 0..8 * (8 * r + g < 52) as usize {
                let bit = advice(d, FIRST_ROTATION_BIT + rot);
                d.rows[3][gate_row(4, rot / 64, rot % 64)] = d.xor(bit, v[ib][4 * q]);
                v[ib][4 * q] = bit;
                rot += 1;
            }
        }
    }
    kept(d, moved, &v, true, &mut |d, which, w, t| {
        let at = [G_SELECT, G_UPPER, G_ADDER, G_AND, C1_OUT, C1_ADDER][which] + w;
        for i in 0..64 {
            let r = gate_row(4, at, i);
            if which < 4 {
                (d.rows[0][r], d.rows[1][r], d.rows[2][r]) = (t[0][i], t[1][i], t[2][i]);
            } else {
                d.rows[3][r] = t[2][i];
            }
        }
    });
    std::mem::take(d)
}

pub fn matrices(kind: Kind) -> &'static Dag {
    static M: [OnceLock<Dag>; 3] = [const { OnceLock::new() }; 3];
    M[kind as usize].get_or_init(|| if kind == Kind::Layered { build_layered() } else { build_full(kind == Kind::FullWholeOutput) })
}

use prover::field::F;
/// (A v, B v, C v) for the vector with entry word[j] blk[b] in column 256 b + j, summed over the given terms.
/// For the layered block C = C0 + y C1.
pub fn right(kind: Kind, terms: &[(&[F], &[F])]) -> [Vec<F>; 3] {
    let d = matrices(kind);
    let entry = |c: usize| {
        terms.iter().fold(F::ZERO, |s, (blk, word)| match blk.get(c >> 8) {
            Some(b) if !b.is_zero() => s + *b * word[c & 255],
            _ => s,
        })
    };
    let v = d.forward(F::ZERO, entry, |a, b| a + b);
    let mut o: [Vec<F>; 3] = std::array::from_fn(|k| d.rows[k].iter().map(|r| v[*r as usize]).collect());
    if let Some(c1) = d.rows.get(3) {
        for (e, r) in o[2].iter_mut().zip(c1).filter(|x| *x.1 != 0) {
            *e += prover::verify::cmul(&F::Y, &v[*r as usize]);
        }
    }
    o
}
/// u^T (c0 A + c1 B + c2 C) as (column, weight), for weights u on the rows from first on.
pub fn left(kind: Kind, c: [F; 3], first: usize, u: &[F]) -> Vec<(u32, F)> {
    let d = matrices(kind);
    let mut w = vec![F::ZERO; d.nodes.len()];
    for (k, rows) in d.rows.iter().enumerate() {
        let ck = if k < 3 { c[k] } else { c[2] * F::Y };
        if !ck.is_zero() {
            for (r, e) in rows[first..].iter().zip(u).filter(|x| *x.0 != 0) {
                w[*r as usize] += ck * *e;
            }
        }
    }
    d.backward(w)
}
