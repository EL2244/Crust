//! The carry block and steps W0 to W5 of notes/short-proofs/wide-aggregation-level.md (section 2), with every weight as an explicit table.
use crate::{blake::*, block, field::*};

/// The constants v_i and lambda_i of Lemma W1.
pub const PACK: [u64; 4] = [0xa181e7d66f5ff795, 0xb973d466f5c9d0ca, 0x5eed70a1716ac784, 0x461f4311ebfce0da];
pub const READ: [u64; 4] = [0xb78381df676d4d1b, 0xfd6b7ae67ee16d1b, 0xb91a0f2e9713ec10, 0xb91a0f2e9713ec11];
const UPPER: usize = 190;

/// (A' v, B' v, C' v) for v = col(word, bit), by gate (grp, iota, col, bit).
pub fn carry_block(col: &dyn Fn(usize, usize) -> F) -> [Vec<F>; 3] {
    let mut r = [vec![F::ZERO; 1 << 14], vec![F::ZERO; 1 << 14], vec![F::ZERO; 1 << 14]];
    let half = |n: usize| -> Vec<F> { (0..32).map(|i| col(n / 2, 32 * (n % 2) + i)).collect() };
    let one = col(block::CONTROL, 56);
    let mut v: Vec<Vec<F>> = (0..8).map(|i| half(2 * block::CV + i)).collect();
    v.extend((0..4).map(|i| (0..32).map(|b| if IV[i] >> b & 1 == 1 { one } else { F::ZERO }).collect()));
    v.extend([half(2 * block::COUNTER), half(2 * block::COUNTER + 1)]);
    v.extend([0, 32].map(|o| (0..32).map(|b| if b < 8 { col(block::CONTROL, o + b) } else { F::ZERO }).collect()));
    let mut m: Vec<Vec<F>> = (0..16).map(|i| half(2 * block::MESSAGE + i)).collect();
    for grp in 0..14 {
        for c in 0..4 {
            let g = 4 * (grp % 2) + c;
            let [a, b, cc, d] = G_WORDS[g];
            // the word added to, the state or message word added, then the word to XOR and rotate
            let additions = [(a, Ok(b), 0, 0), (a, Err(2 * g), d, 16), (cc, Ok(d), b, 12), (a, Ok(b), 0, 0), (a, Err(2 * g + 1), d, 8), (cc, Ok(d), b, 7)];
            for (iota, (x, y, z, turn)) in additions.into_iter().enumerate() {
                let y = match y { Ok(i) => v[i].clone(), Err(i) => m[i].clone() };
                let pair = if 6 * grp + iota == 83 { 94 } else { 6 * grp + iota };
                let o = half(4 * pair + c);
                for k in 0..32 {
                    let (carry, gate) = (if k > 0 { o[k - 1] } else { F::ZERO }, grp << 10 | iota << 7 | c << 5 | k);
                    (r[0][gate], r[1][gate], r[2][gate]) = (v[x][k] + carry, y[k] + carry, o[k] + carry);
                    v[x][k] = v[x][k] + y[k] + carry;
                }
                if turn > 0 { v[z] = (0..32).map(|k| v[z][(k + turn) % 32] + v[x][(k + turn) % 32]).collect(); }
            }
        }
        if grp % 2 == 1 { m = PERMUTATION.iter().map(|i| m[*i].clone()).collect(); }
    }
    for w in 0..12 {
        for i in 0..64 {
            let gate = 14 << 10 | w << 6 | i;
            r[0][gate] = col(block::CONTROL, 57 + w / 2);
            r[1][gate] = col(block::CUR + w % 4, i) + col(if w < 4 { block::CV + w } else { block::MESSAGE + w - 4 }, i);
        }
    }
    for w in 0..8 {
        let (out, upper, key) = (half(2 * block::OUT + w), half(2 * UPPER + w), half(2 * block::CV + w));
        for k in 0..32 {
            r[2][15 << 10 | w << 5 | k] = out[k] + v[w][k] + v[w + 8][k];
            r[2][15 << 10 | (w + 8) << 5 | k] = upper[k] + key[k] + v[w + 8][k];
        }
    }
    r
}
/// The hint v1 of a wide shape; gate is r_g, low bit first.
pub fn v1(gate: &[F], alpha: F, rl: &[F], sums: &[F]) -> F {
    let (e, ew) = (eq_table(gate), eq_table(rl));
    let [a, b, c] = carry_block(&|word, bit| ew[word] * sums[bit]);
    alpha * inner(&e, &a) + alpha * alpha * inner(&e, &b) + inner(&e, &c)
}
/// The Lagrange polynomials of the first 256 points, at z.
pub fn lagrange(z: F) -> Vec<F> { let s8 = subspace(z, 9)[8]; (0..256).map(|d| s8 * (z + F::k(omega(d))).inv()).collect() }

/// The extension of Omega at (r_e, r_g), where re is n and then the tile's bits.
pub fn weight(theta: F, keys: &[u64], gamma: F, lag: &[F], re: &[F], gate: &[F]) -> F {
    let th: Vec<F> = (0..13).map(|s| theta.frob(s)).collect();
    let (u, tau, om, m) = (eq_table(&th[..3]), eq_table(&th[3..5]), eq_table(&th[5..13]), re.len() + 5);
    let k: Vec<Vec<F>> = keys.iter().map(|x| eq_table(&(0..m).map(|s| F::k(*x).frob(s)).collect::<Vec<_>>())).collect();
    let factor: Vec<F> = (0..8).map(|j| {
        let pi: F = (0..4).flat_map(|i| (0..256).map(move |d| (i, d))).map(|(i, d)| (tau[i] * om[d]).frob(j).scale(READ[i]) * lag[d]).sum();
        gamma.pow(j) * pi
    }).collect();
    let (ee, eg) = (eq_table(re), eq_table(gate));
    let mut total = F::ZERO;
    for (e, we) in ee.iter().enumerate() {
        for (g, wg) in eg.iter().enumerate().filter(|(g, _)| g >> 7 & 7 < 6) {
            let (grp, iota, col, bit) = (g >> 10, g >> 7 & 7, g >> 5 & 3, g & 31);
            let pos = col / 2 | (e & 1) << 1 | grp << 2 | (e >> 1) << 6;
            let mut w = (u[iota] * k[iota][pos] + u[6] * k[6][pos] + (u[7] * k[7][pos]).scale(1 << (5 - iota))).scale(1 << (32 * (col % 2) + bit));
            let mut omega = F::ZERO;
            for f in &factor { omega += *f * w; w = w.square(); }
            total += *we * *wg * omega;
        }
    }
    total
}
/// wb, by block number.
pub fn block_weights(re: &[F], lag: &[F]) -> Vec<F> {
    let ee = eq_table(re);
    (0..ee.len() << 10).map(|b| (ee[b & 1 | (b >> 11) << 1] * lag[b >> 1 & 1 | (b >> 4 & 127) << 1]).scale(PACK[b >> 2 & 3])).collect()
}

#[test]
fn embedding() {
    let pack = |a: usize| (0..4).filter(|i| a >> i & 1 == 1).fold(0, |s, i| s ^ PACK[i]);
    let trace = |x: u64| (0..8).fold((0, x), |(s, y), _| (s ^ y, kmul(y, y))).0;
    assert!(pack(15) == 1 && PACK.iter().chain(&READ).all(|x| F::k(*x).frob(8) == F::k(*x)));
    for (a, b, i) in (0..1024).map(|n| (n & 15, n >> 4 & 15, n >> 8)) {
        assert_eq!(trace(kmul(READ[i], kmul(pack(a), pack(b)))), (a >> i & b >> i & 1) as u64);
    }
}
