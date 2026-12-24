//! The wide block: it commits the carries of all additions. Its bit matrices, and their products with tensors.
//!
//! A gate has the index group << 10 | j << 7 | column << 5 | bit. Groups 0 to 13 are the half-rounds, with j < 6 the addition,
//! group 14 selects, and group 15 gives the output. A bit of a block has the index 256 bit + word.
use crate::field::*;
use crate::hash::{GI, IV, SCHED};

/// The embedding of four bits in GF(2^8), and its dual under the trace.
pub const PHI: [u64; 4] = [0xa181e7d66f5ff795, 0xb973d466f5c9d0ca, 0x5eed70a1716ac784, 0x461f4311ebfce0da];
pub const PSI: [u64; 4] = [0xb78381df676d4d1b, 0xfd6b7ae67ee16d1b, 0xb91a0f2e9713ec10, 0xb91a0f2e9713ec11];

/// Rows of the table, two words each: counter and flags, message, chaining value, cur, output, upper half of the output.
pub const R_IO: usize = 83;
pub const R_M: usize = 84;
pub const R_CV: usize = 88;
pub const R_CUR: usize = 90;
pub const R_OUT: usize = 92;
pub const R_HI: usize = 95;
/// The first word that no bit constraint reads.
pub const W_AUX: usize = 194;
/// The gates from here on are empty.
pub const GATES: usize = 248 * 64;
const CTL: usize = 56;

/// The row that holds the carries of addition j in half-round h, one half-word for each column.
#[inline(always)]
pub const fn carry_row(h: usize, j: usize) -> usize {
    if 6 * h + j == R_IO {
        94
    } else {
        6 * h + j
    }
}
/// The row whose words select bit 57 + j compares with row R_CUR + j mod 2.
pub const fn select_row(j: usize) -> usize {
    if j < 2 {
        R_CV + j
    } else {
        R_M + j - 2
    }
}
/// The index of bit k of half c of row r.
const fn bit(r: usize, c: usize, k: usize) -> usize {
    256 * (32 * (c & 1) + k) + 2 * r + c / 2
}
const fn ctl(i: usize) -> usize {
    bit(R_IO, 3, CTL - 32 + i)
}
/// The six additions of G on (a, b, c, d, x, y): target, summand, and the rotation that follows.
pub const STEP: [(usize, usize, usize); 6] = [(0, 1, 0), (0, 4, 16), (2, 3, 12), (0, 1, 0), (0, 5, 8), (2, 3, 7)];
/// The message word that column c of half-round h adds first (y = 0) or second (y = 1).
#[inline(always)]
pub const fn message_word(h: usize, c: usize, y: usize) -> usize {
    SCHED[h / 2][(h & 1) * 8 + 2 * c + y]
}

/// (A z, B z, C z) for any vector z over a group of exponent 2. An addition x + y = x ^ y ^ (o << 1) has the gates
/// (x ^ o << 1)(y ^ o << 1) = o ^ o << 1.
pub fn apply<T: Copy + Default>(z: impl Fn(usize) -> T, add: impl Fn(T, T) -> T) -> [Vec<T>; 3] {
    let nil = T::default();
    let mut r: [Vec<T>; 3] = std::array::from_fn(|_| vec![nil; 1 << 14]);
    let half = |row: usize, i: usize| -> [T; 32] { std::array::from_fn(|k| z(bit(row + i / 4, i % 4, k))) };
    let m: [[T; 32]; 16] = std::array::from_fn(|i| half(R_M, i));
    let mut v: [[T; 32]; 16] = std::array::from_fn(|i| match i {
        0..8 => half(R_CV, i),
        8..12 => std::array::from_fn(|k| if IV[i - 8] >> k & 1 == 1 { z(ctl(0)) } else { nil }),
        _ => std::array::from_fn(|k| if i < 14 || k < 8 { z(bit(R_IO, i - 12, k)) } else { nil }),
    });
    for h in 0..14 {
        for c in 0..4 {
            let g = GI[(h & 1) * 4 + c];
            for (j, &(x, y, n)) in STEP.iter().enumerate() {
                let y = if y < 4 { v[g[y]] } else { m[message_word(h, c, y - 4)] };
                let mut cin = nil;
                for k in 0..32 {
                    let (o, i) = (z(bit(carry_row(h, j), c, k)), h << 10 | j << 7 | c << 5 | k);
                    (r[0][i], r[1][i], r[2][i]) = (add(v[g[x]][k], cin), add(y[k], cin), add(o, cin));
                    v[g[x]][k] = add(r[0][i], y[k]);
                    cin = o;
                }
                if n > 0 {
                    let (p, q) = (v[g[3 - x]], v[g[x]]);
                    v[g[3 - x]] = std::array::from_fn(|k| add(p[(k + n) & 31], q[(k + n) & 31]));
                }
            }
        }
    }
    for j in 0..6 {
        for i in 0..128 {
            r[0][14 << 10 | j << 7 | i] = z(ctl(1 + j));
            r[1][14 << 10 | j << 7 | i] = add(z(bit(R_CUR + (j & 1), i >> 5, i & 31)), z(bit(select_row(j), i >> 5, i & 31)));
        }
    }
    for w in 0..8 {
        let (lo, hi, cv) = (half(R_OUT, w), half(R_HI, w), half(R_CV, w));
        for k in 0..32 {
            r[2][15 << 10 | w << 5 | k] = add(lo[k], add(v[w][k], v[w + 8][k]));
            r[2][15 << 10 | (w + 8) << 5 | k] = add(hi[k], add(cv[k], v[w + 8][k]));
        }
    }
    r
}

/// Plane w of the triple: for each of A, B, C and each gate, the mask of its entries at the bits of word w.
pub fn plane(w: usize) -> Vec<u64> {
    apply(|y| ((y & 255 == w) as u64) << (y >> 8), |a, b| a ^ b).concat()
}

/// The part of the block file after the narrow triple: for A, B, C the row starts and the columns, then the constants.
pub fn file(o: &mut Vec<u64>) {
    let planes: Vec<Vec<u64>> = (0..200).map(plane).collect();
    for q in 0..3 {
        let (mut starts, mut cols) = (vec![0], vec![]);
        for g in 0..1 << 14 {
            for (w, p) in planes.iter().enumerate() {
                let mut x = p[q << 14 | g];
                while x != 0 {
                    cols.push(256 * x.trailing_zeros() as u64 + w as u64);
                    x &= x - 1;
                }
            }
            starts.push(cols.len() as u64);
        }
        o.extend(starts);
        o.extend(cols);
    }
    o.extend(PHI.iter().chain(&PSI));
}

/// The wide image: a digest of each plane, and the constants.
pub fn image() -> Vec<u64> {
    (0..200).flat_map(|w| crate::hash::plain(crate::hash::bytes_of(&plane(w)))).chain(PHI).chain(PSI).collect()
}

/// Carries and outputs of one block, from its inputs.
pub fn fill(z: &mut [u64]) {
    let half = |z: &[u64], r: usize, i: usize| (z[2 * r + i / 2] >> (32 * (i & 1))) as u32;
    let on = 0u32.wrapping_sub((z[167] >> CTL & 1) as u32);
    let m: [u32; 16] = std::array::from_fn(|i| half(z, R_M, i));
    let mut v: [u32; 16] = std::array::from_fn(|i| match i {
        0..8 => half(z, R_CV, i),
        8..12 => IV[i - 8] & on,
        _ => half(z, R_IO, i - 12) & if i < 14 { !0 } else { 255 },
    });
    for h in 0..14 {
        let mut carries = [[0u32; 4]; 6];
        for c in 0..4 {
            let g = GI[(h & 1) * 4 + c];
            for (j, &(x, y, n)) in STEP.iter().enumerate() {
                let (a, b) = (v[g[x]], if y < 4 { v[g[y]] } else { m[message_word(h, c, y - 4)] });
                let s = a.wrapping_add(b);
                carries[j][c] = a & b | (a | b) & !s;
                v[g[x]] = s;
                if n > 0 {
                    v[g[3 - x]] = (v[g[3 - x]] ^ s).rotate_right(n as u32);
                }
            }
        }
        for (j, k) in carries.iter().enumerate() {
            z[2 * carry_row(h, j)] = k[0] as u64 | (k[1] as u64) << 32;
            z[2 * carry_row(h, j) + 1] = k[2] as u64 | (k[3] as u64) << 32;
        }
    }
    for i in 0..4 {
        let (lo, hi) = (v[2 * i] as u64 | (v[2 * i + 1] as u64) << 32, v[2 * i + 8] as u64 | (v[2 * i + 9] as u64) << 32);
        z[2 * R_OUT + i] = lo ^ hi;
        z[2 * R_HI + i] = hi ^ z[2 * R_CV + i];
    }
}

/// (c0 A + c1 B + c2 C)(words x bits) in the order of the gates, eight to an entry.
pub fn right_gates(words: &[F], bits: &[F], cf: &[F]) -> Vec<F8> {
    type W = [F8; 4];
    let nil = F8::zero();
    let mut r = vec![nil; GATES / 8];
    let b8 = F8::pack(&bits[..64]);
    let c3: [F8; 3] = std::array::from_fn(|i| F8::all(&cf[i]));
    let half = |row: usize, i: usize| -> W {
        let e = F8::all(&words[2 * row + i / 2]);
        std::array::from_fn(|k| e.mul(b8[4 * (i & 1) + k]))
    };
    let one = F8::all(&(words[167] * bits[CTL]));
    let m: [W; 16] = std::array::from_fn(|i| half(R_M, i));
    let mut v: [W; 16] = std::array::from_fn(|i| match i {
        0..8 => half(R_CV, i),
        8..12 => std::array::from_fn(|b| one.mask((IV[i - 8] >> (8 * b)) as u8)),
        12..14 => half(R_IO, i - 12),
        _ => [half(R_IO, i - 12)[0], nil, nil, nil],
    });
    for h in 0..14 {
        for c in 0..4 {
            let g = GI[(h & 1) * 4 + c];
            for (j, &(x, y, n)) in STEP.iter().enumerate() {
                let y = if y < 4 { v[g[y]] } else { m[message_word(h, c, y - 4)] };
                let o = half(carry_row(h, j), c);
                for i in 0..4 {
                    let cin = F8::align::<7>(&o[i], if i > 0 { &o[i - 1] } else { &nil });
                    let a = v[g[x]][i].add(cin);
                    let mut s = W8::zero();
                    s.fma(a, c3[0]);
                    s.fma(y[i].add(cin), c3[1]);
                    s.fma(o[i].add(cin), c3[2]);
                    r[h << 7 | j << 4 | c << 2 | i] = s.red();
                    v[g[x]][i] = a.add(y[i]);
                }
                if n > 0 {
                    v[g[3 - x]] = rotate(&std::array::from_fn(|i| v[g[3 - x]][i].add(v[g[x]][i])), n);
                }
            }
        }
    }
    for j in 0..6 {
        let a = F8::all(&(words[167] * bits[CTL + 1 + j] * cf[0]));
        for i in 0..16 {
            let b = (words[2 * (R_CUR + (j & 1)) + i / 8] + words[2 * select_row(j) + i / 8]) * cf[1];
            r[14 << 7 | j << 4 | i] = a.add(F8::all(&b).mul(b8[i & 7]));
        }
    }
    for k in 0..8 {
        let (lo, hi) = (half(R_OUT, k), F8::all(&(words[2 * R_HI + k / 2] + words[2 * R_CV + k / 2])));
        for i in 0..4 {
            r[15 << 7 | k << 2 | i] = lo[i].add(v[k][i]).add(v[k + 8][i]).mul(c3[2]);
            r[15 << 7 | (k + 8) << 2 | i] = hi.mul(b8[4 * (k & 1) + i]).add(v[k + 8][i]).mul(c3[2]);
        }
    }
    r
}

/// Rotation to the right by n = 16, 12, 8 or 7 of 32 elements.
#[inline(always)]
pub fn rotate(t: &[F8; 4], n: usize) -> [F8; 4] {
    std::array::from_fn(|i| {
        let (a, b) = (&t[(i + n / 8 + 1) & 3], &t[(i + n / 8) & 3]);
        match n & 7 {
            0 => *b,
            4 => F8::align::<4>(a, b),
            _ => F8::align::<7>(a, b),
        }
    })
}

/// u^T (c0 A + c1 B + c2 C) for u(gate) = lo[gate mod 64] hi[gate / 64], indexed by the bits of a block.
pub fn left_gates(cf: [F; 3], lo: &[F], hi: &[F]) -> Vec<F> {
    let lo8 = F8::pack(&lo[..64]);
    let u: [Vec<F>; 3] = cf.map(|c| {
        let mut t = Vec::with_capacity(GATES);
        for e in &hi[..GATES / 64] {
            let e = F8::all(&(*e * c));
            t.extend(lo8.iter().flat_map(|l| l.mul(e).un()));
        }
        t
    });
    transposed(&u)
}
/// u0^T A + u1^T B + u2^T C, for vectors over the gates
fn transposed(u: &[Vec<F>; 3]) -> Vec<F> {
    let mut o = vec![F::ZERO; 1 << 14];
    let mut v = [[F::ZERO; 32]; 16];
    let at = |row: usize, i: usize, k: usize| bit(row + i / 4, i % 4, k);
    for w in 0..8 {
        for k in 0..32 {
            let (x, y) = (u[2][15 << 10 | w << 5 | k], u[2][15 << 10 | (w + 8) << 5 | k]);
            (v[w][k], v[w + 8][k]) = (x, x + y);
            (o[at(R_OUT, w, k)], o[at(R_HI, w, k)], o[at(R_CV, w, k)]) = (x, y, y);
        }
    }
    for h in (0..14).rev() {
        for c in 0..4 {
            let g = GI[(h & 1) * 4 + c];
            for (j, &(x, y, n)) in STEP.iter().enumerate().rev() {
                if n > 0 {
                    let p = v[g[3 - x]];
                    for k in 0..32 {
                        v[g[3 - x]][(k + n) & 31] = p[k];
                        v[g[x]][(k + n) & 31] += p[k];
                    }
                }
                for k in 0..32 {
                    let i = h << 10 | j << 7 | c << 5 | k;
                    let (a, b, w, s) = (u[0][i], u[1][i], u[2][i], v[g[x]][k]);
                    o[bit(carry_row(h, j), c, k)] += w;
                    if k > 0 {
                        o[bit(carry_row(h, j), c, k - 1)] += s + w + a + b;
                    }
                    v[g[x]][k] = s + a;
                    if y < 4 {
                        v[g[y]][k] += s + b;
                    } else {
                        o[at(R_M, message_word(h, c, y - 4), k)] += s + b;
                    }
                }
            }
        }
    }
    for i in 0..16 {
        for k in 0..32 {
            match i {
                0..8 => o[at(R_CV, i, k)] += v[i][k],
                8..12 if IV[i - 8] >> k & 1 == 1 => o[ctl(0)] += v[i][k],
                12.. if i < 14 || k < 8 => o[bit(R_IO, i - 12, k)] += v[i][k],
                _ => {}
            }
        }
    }
    for j in 0..6 {
        for i in 0..128 {
            let g = 14 << 10 | j << 7 | i;
            o[ctl(1 + j)] += u[0][g];
            o[bit(R_CUR + (j & 1), i >> 5, i & 31)] += u[1][g];
            o[bit(select_row(j), i >> 5, i & 31)] += u[1][g];
        }
    }
    o
}

/// The row of the master table that holds gate g.
pub const fn master_row(g: usize) -> usize {
    256 * (g & 63) + (g >> 6)
}
/// (c0 A + c1 B + c2 C)(words x bits), in the order of the rows of the master table.
pub fn right(cf: [F; 3], bits: &[F], words: &[F]) -> Vec<F> {
    let mut o = vec![F::ZERO; 1 << 14];
    for (g, e) in right_gates(words, bits, &cf).iter().flat_map(|x| x.un()).enumerate() {
        o[master_row(g)] = e;
    }
    o
}
/// rows^T times A, B or C (k = 0, 1, 2), for weights on the rows of the master table.
pub fn left(k: usize, rows: &[F]) -> Vec<F> {
    transposed(&std::array::from_fn(|i| (0..GATES).map(|g| if i == k { rows[master_row(g)] } else { F::ZERO }).collect()))
}

/// The hint v1 of a wide proof: gates = the 14 challenges on the gate index, low bit first; ell on the word; s the 64 sums.
pub fn v1(alpha: F, gates: &[F], ell: &[F], s: &[F]) -> F {
    let r = right_gates(&eq_table(ell, F::ONE), s, &[alpha, alpha * alpha, F::ONE]);
    dot8(&r, &eq_table8(gates, F::ONE)[..r.len()])
}
