//! The BLAKE3 block (Section B). Bit (sigma, pi) has the index pi + 128 sigma, and gate (group, iota, pi) has pi + 128 iota + 1024 group.
use crate::{circuit::*, shape::*, F};
pub use base::hash::{GI, IV, SCHED};
pub const BITS: usize = 128 * SLOTS; pub const GATES: usize = 1 << 14;
pub const S_MSG: usize = 84; pub const S_CV: usize = 88; pub const S_CTR: usize = 90; pub const S_CUR: usize = 92; pub const S_OUT: usize = 94;
/// the slot of selector iota, and the first selector bit in column 3 of slot 90
pub const SEL: [usize; 6] = [88, 89, 84, 85, 86, 87]; pub const SEL_BIT: usize = 25;
pub const ROT: [usize; 4] = [16, 12, 8, 7];
/// The state words a, b, c, d and the two message words of column c in half-round h.
pub const fn wires(h: usize, c: usize) -> ([usize; 4], [usize; 2]) { let g = 4 * (h & 1) + c; (GI[g], [SCHED[h / 2][2 * g], SCHED[h / 2][2 * g + 1]]) }

/// All 416 32-bit words of a block, from its wired words. The output words are computed.
pub fn trace(w: &[u64]) -> [u32; 4 * SLOTS] { let mut u = [0u32; 4 * SLOTS];
    for j in 0..WORDS { u[4 * WIRED + 2 * j] = w[j] as u32; u[4 * WIRED + 2 * j + 1] = (w[j] >> 32) as u32; }
    let mut v: [u32; 16] = std::array::from_fn(|i| match i { 0..=7 => u[4 * S_CV + i], 8..=11 => IV[i - 8], 12 | 13 => u[4 * S_CTR + i - 12], _ => u[4 * S_CTR + i - 12] & 255 });
    for h in 0..14 { for c in 0..4 { let ([a, b, cc, d], m) = wires(h, c);
        for s in 0..2 { let mw = u[4 * S_MSG + m[s]]; let mut add = |i: usize, x: u32, y: u32| { let z = x.wrapping_add(y); u[4 * (6 * h + 3 * s + i) + c] = x & y | (x | y) & !z; z };
            v[a] = add(0, v[a], v[b]); v[a] = add(1, v[a], mw); v[d] = (v[d] ^ v[a]).rotate_right(ROT[2 * s] as u32);
            v[cc] = add(2, v[cc], v[d]); v[b] = (v[b] ^ v[cc]).rotate_right(ROT[2 * s + 1] as u32); } } }
    for i in 0..8 { u[4 * S_OUT + i] = v[i] ^ v[i + 8]; } u }
pub fn output(u: &[u32; 4 * SLOTS], w: &mut [u64]) { for j in 0..4 { w[W_OUT + j] = u[4 * S_OUT + 2 * j] as u64 | (u[4 * S_OUT + 2 * j + 1] as u64) << 32; } }

/// (A f + a0 one, B f + b0 one, C f + c0 one): the block's affine maps, run forward on any table over its bits.
pub fn forward(f: &[F], one: F) -> [Vec<F>; 3] { type W = [F; 32]; let z = [F::ZERO; 32];
    let word = |s: usize, c: usize| -> W { f[128 * s + 32 * c..][..32].try_into().unwrap() }; let xor = |a: &W, b: &W| -> W { std::array::from_fn(|i| a[i] + b[i]) };
    let mut o = [vec![F::ZERO; GATES], vec![F::ZERO; GATES], vec![F::ZERO; GATES]];
    let mut put = |g: usize, i: usize, c: usize, t: [&W; 3]| for k in 0..3 { o[k][1024 * g + 128 * i + 32 * c..][..32].copy_from_slice(t[k]); };
    let mut v: Vec<W> = (0..16).map(|i| match i { 0..=7 => word(S_CV + i / 4, i % 4), 8..=11 => std::array::from_fn(|b| if IV[i - 8] >> b & 1 == 1 { one } else { F::ZERO }),
        12 | 13 => word(S_CTR, i - 12), _ => { let mut w = word(S_CTR, i - 12); w[8..].fill(F::ZERO); w } }).collect();
    for h in 0..14 { for c in 0..4 { let ([a, b, cc, d], m) = wires(h, c); for s in 0..2 {
        let mut add = |i: usize, x: &W, y: &W| -> W { let o = word(6 * h + 3 * s + i, c); let up: W = std::array::from_fn(|k| if k == 0 { F::ZERO } else { o[k - 1] });
            put(h, 3 * s + i, c, [&xor(x, &up), &xor(y, &up), &xor(&o, &up)]); xor(&xor(x, y), &up) };
        v[a] = add(0, &v[a], &v[b]); v[a] = add(1, &v[a], &word(S_MSG + m[s] / 4, m[s] % 4)); v[d] = xor(&v[d], &v[a]); v[d].rotate_left(ROT[2 * s]);
        v[cc] = add(2, &v[cc], &v[d]); v[b] = xor(&v[b], &v[cc]); v[b].rotate_left(ROT[2 * s + 1]); } } }
    for i in 0..6 { for c in 0..4 { put(14, i, c, [&[f[128 * S_CTR + 96 + SEL_BIT + i]; 32], &xor(&word(SEL[i], c), &word(S_CUR + i % 2, c)), &z]); } }
    for w in 0..8 { put(15, w / 4, w % 4, [&z, &z, &xor(&word(S_OUT + w / 4, w % 4), &xor(&v[w], &v[w + 8]))]); }
    o }
/// The circuit run backward: for gate weights e, the vector e^T (C + alpha A + alpha^2 B) and the number e^T (c0 + alpha a0 + alpha^2 b0).
pub fn backward(e: &[F], alpha: F) -> (Vec<F>, F) { type W = [F; 32]; let al2 = alpha.sq();
    let mut o = vec![F::ZERO; BITS]; let at = |g: usize, i: usize, c: usize| &e[1024 * g + 128 * i + 32 * c..][..32];
    let mut v: Vec<W> = (0..16).map(|i| at(15, i % 8 / 4, i % 4).try_into().unwrap()).collect();
    for w in 0..8 { o[128 * S_OUT + 32 * w..][..32].copy_from_slice(&v[w]); }
    for i in 0..6 { let mut s = F::ZERO; for p in 0..128 { let x = e[1024 * 14 + 128 * i + p]; s += x; let y = al2 * x; o[128 * SEL[i] + p] += y; o[128 * (S_CUR + i % 2) + p] += y; } o[128 * S_CTR + 96 + SEL_BIT + i] += alpha * s; }
    for h in (0..14).rev() { for c in 0..4 { let ([a, b, cc, d], m) = wires(h, c); for s in (0..2).rev() {
        // x holds the weight of the sum and becomes that of the first operand; the weight of the second operand is returned
        let add = |o: &mut [F], i: usize, x: &mut W| -> W { let (w, k0) = (at(h, 3 * s + i, c), 128 * (6 * h + 3 * s + i) + 32 * c);
            std::array::from_fn(|k| { let (wa, wb) = (alpha * w[k], al2 * w[k]); o[k0 + k] += w[k]; if k > 0 { o[k0 + k - 1] += x[k] + wa + wb + w[k]; } let y = x[k] + wb; x[k] += wa; y }) };
        let acc = |x: &mut [F], y: &W| for k in 0..32 { x[k] += y[k]; };
        v[b].rotate_right(ROT[2 * s + 1]); let t = v[b]; acc(&mut v[cc], &t); let t = add(&mut o, 2, &mut v[cc]); acc(&mut v[d], &t);
        v[d].rotate_right(ROT[2 * s]); let t = v[d]; acc(&mut v[a], &t); let t = add(&mut o, 1, &mut v[a]); acc(&mut o[128 * S_MSG + 32 * m[s]..][..32], &t);
        let t = add(&mut o, 0, &mut v[a]); acc(&mut v[b], &t); } } }
    let mut m0 = F::ZERO;
    for i in 0..16 { for k in 0..32 { match i { 0..=7 => o[128 * S_CV + 32 * i + k] += v[i][k], 8..=11 => if IV[i - 8] >> k & 1 == 1 { m0 += v[i][k] },
        _ => if i < 14 || k < 8 { o[128 * S_CTR + 32 * (i - 12) + k] += v[i][k] } } } }
    (o, m0) }
/// Condition (bits) for one block, a slow check for tests.
pub fn holds(u: &[u32; 4 * SLOTS]) -> bool { let f: Vec<F> = (0..BITS).map(|y| F::k((u[y / 32] >> (y % 32) & 1) as u64)).collect();
    let [a, b, c] = forward(&f, F::ONE); (0..GATES).all(|g| a[g] * b[g] == c[g]) }
