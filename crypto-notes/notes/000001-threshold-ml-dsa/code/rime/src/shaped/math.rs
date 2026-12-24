//! The arithmetic of shaped nonces: KeyCheck, HalfLogDet, Short, Digits, Shape and the test.
//! All values are secret but the row's constants, and no branch, index or division follows them.
use super::wide::{By, I256, abs, conj, div, dot, dot_shr, sym, times, times_32, times_64, times_shr};
use crate::Digest;
use crate::Key;
use crate::arith::Pair;
use crate::hash::f;
use crate::keycheck::log_mgf;
use crate::params::Row;
use crate::wipe::Wiped;
use core::hint::black_box;

/// The purposes of F for the short part and the dither.
pub(crate) const SHAPE: u8 = 13;
pub(crate) const DITHER: u8 = 14;
/// Bits of the exponent that the test reads.
pub(crate) const BITS: usize = 70;

/// The constants of a row: order, b2, lnM, mean, worst.
pub(crate) fn shape(row: &Row) -> [i64; 5] {
    row.shape
}
/// up: the shift that brings Z to 63 bits.
pub(crate) fn up(row: &Row) -> u32 {
    63 - (64 - row.z(0).leading_zeros())
}
fn root(row: &Row) -> i128 {
    if row.suite.set() == 65 { 64 } else { 78 }
}
/// All ones where x holds, else zero.
fn mask(x: bool) -> i128 {
    black_box(-i128::from(x))
}
/// gram: the sum of conj(f) f over the polynomials f of the scaled share, with weight 2 on the second part.
#[inline(never)]
pub(crate) fn gram_of(s: &Pair) -> Wiped<[i128; 256]> {
    let mut g = Wiped::new([0i128; 256]);
    for l in 0..s.one.len() + s.two.len() {
        let (f, weight) = if l < s.one.len() { (&s.one[l], 1) } else { (&s.two[l - s.one.len()], 2) };
        // The sums stay under 2^26 where the share lies in its range, and the key check reads them only there.
        let p = times_32(&conj(f), f);
        for j in 0..256 {
            g.0[j] += weight * i128::from(p[j]);
        }
    }
    g
}

/// mul(x, y) = Sym(x y >> 40).
fn mul40(x: &[i128; 256], y: &[i128; 256]) -> [i128; 256] {
    let p = times(x, y);
    let mut out = [0i128; 256];
    for j in 0..256 {
        out[j] = p[j] >> 40;
    }
    sym(&out)
}

/// A public integer of 256 bits divided by a public one below 2^127.
fn div_public(hi: u128, lo: u128, d: u128) -> u128 {
    let (mut q, mut r) = (0u128, 0u128);
    for bit in 0..256 {
        let next = if bit < 128 { (hi >> (127 - bit)) & 1 } else { (lo >> (255 - bit)) & 1 };
        r = (r << 1) | next;
        q <<= 1;
        if r >= d {
            r -= d;
            q |= 1;
        }
    }
    q
}

/// The public constants of the key check: gamma, slope, linear.
fn check_constants(row: &Row) -> (i128, i128, i128) {
    let [order, b2, _, _, _] = shape(row);
    let (order, b2, nom, z) =
        (order as u128, b2 as u128, u128::from(row.places[0].nom), u128::from(row.z(0)));
    let depth = (1024 + 1023 * order) * 2 * b2 * nom;
    let total = 1024 * z + depth;
    let gamma = (depth << 40) / total;
    let product = I256::mul((order * (order + 1) * 32769 * nom) as i128, (z << 45) as i128);
    let slope = div_public(product.high() as u128, product.low(), total * depth) + 1;
    let linear = (((order + 1) * 2 * b2 * nom) << 40) / z - gamma;
    (gamma as i128, slope as i128, linear as i128)
}

/// KeyCheck of section 2 on a scaled share.
#[inline(never)]
pub(crate) fn key_check(row: &Row, s: &Pair) -> bool {
    let [_, b2, _, mean, worst] = shape(row);
    let (nb, nom, z, tau) =
        (row.places[0].nb, i128::from(row.places[0].nom), i128::from(row.z(0)), row.level.tau);
    // The range, and the cap on the spectrum. A share that fails goes on as zero, so that no value overflows.
    let mut fine = in_range(s, nb);
    let mut g = gram_of(s);
    let mut total = 0i128;
    for j in 0..256 {
        total += abs(g.0[j]);
    }
    fine &= 64 * i128::from(b2) * total <= z;
    let keep = mask(fine);
    for j in 0..256 {
        g.0[j] &= keep;
    }
    let (gamma, slope, linear) = check_constants(row);
    let (mut x, by_nom, by_9) = ([0i128; 256], By::new(nom as u128), By::new(9));
    for j in 0..256 {
        x[j] = by_nom.div(g.0[j] << 40);
    }
    x[0] -= 1 << 40;
    let mut t = [0i128; 256];
    for j in 0..256 {
        t[j] = (x[j] * gamma) >> 40;
    }
    let y = sym(&t);
    let y2 = mul40(&y, &y);
    let mut v = [0i128; 256];
    for j in 0..256 {
        v[j] = by_9.div(-4 * y[j]);
    }
    let mut inv = sym(&v);
    inv[0] += (1 << 43) / 9;
    for _ in 0..3 {
        let square = mul40(&inv, &inv);
        let third = mul40(&square, &y);
        let mut big = false;
        for j in 0..256 {
            inv[j] = 2 * inv[j] - square[j] - third[j];
            big |= abs(inv[j]) >= 1 << 42;
        }
        fine &= !big;
        let keep = mask(!big);
        for j in 0..256 {
            inv[j] &= keep;
        }
    }
    let mut form = [0i128; 256];
    for j in 0..256 {
        form[j] = (-slope * inv[j]) >> 50;
    }
    form[0] += slope >> 10;
    let quarter = 4 * ((1 << 40) - gamma);
    let y2y2 = dot_wide(&y2, &y2);
    let mut base = ((linear * x[0]) >> 40) + div(y2[0], 2) - div(dot(&y, &y2) >> 40, 3)
        + div_wide(y2y2, quarter as u128);
    base = (base >> 3) + tau as i128 * form[0];
    let mut a = [0i64; 128];
    let mut squares = 0i128;
    for j in 1..128 {
        a[j] = form[j] as i64;
        squares += form[j] * form[j];
    }
    let (bound, held) = log_mgf(tau, &mut a);
    let room = i128::from(worst) - base;
    let r = root(row);
    fine & held
        & (base + i128::from(bound) <= i128::from(mean))
        & (room > 0)
        & (2 * r * r * squares < room * room)
}
fn in_range(s: &Pair, nb: u32) -> bool {
    let (low, high) = (-(1i64 << nb), 1i64 << nb);
    let mut fine = true;
    for l in 0..s.one.len() + s.two.len() {
        let p = if l < s.one.len() { &s.one[l] } else { &s.two[l - s.one.len()] };
        for j in 0..256 {
            fine &= (i64::from(p[j]) >= low) & (i64::from(p[j]) < high);
        }
    }
    fine
}
/// The inner product in 256 bits.
fn dot_wide(a: &[i128; 256], b: &[i128; 256]) -> I256 {
    let mut sum = I256::default();
    for i in 0..256 {
        sum = sum.add(I256::mul(a[i], b[i]));
    }
    sum
}
/// x // d, rounded down, for x of 256 bits and a public 0 < d < 2^126, where the quotient fits in an i128.
fn div_wide(x: I256, d: u128) -> i128 {
    super::wide::div_256(x, d)
}

/// HalfLogDet: half the logarithm of det(1 + S), S = 2 b2 gram / Z, from below, in units of 2^-100.
#[inline(never)]
pub(crate) fn half_log_det(row: &Row, gram: &[i128; 256]) -> i128 {
    let b2 = i128::from(shape(row)[1]);
    let z = u128::from(row.z(0));
    let (q, r) = ((1u128 << 100) / z, (1u128 << 100) % z);
    let (mut first, by_z) = ([0i128; 256], By::new(z));
    for j in 0..256 {
        let x = gram[j] * 2 * b2;
        first[j] = x * q as i128 + by_z.div(x * r as i128);
    }
    let first = sym(&first);
    let mut power = [[0i128; 256]; 8];
    power[1] = first;
    for j in 1..7 {
        power[j + 1] = sym(&times_shr(&power[j], &first, 100));
    }
    let mut sum = 0i128;
    for j in 1..15 {
        let c = if j == 1 { first[0] } else { dot_shr(&power[j / 2], &power[j - j / 2], 100) };
        let signed = if j % 2 == 1 { c } else { -c };
        sum += div(signed, j as u128);
    }
    128 * sum - (1 << 30)
}

/// The alias table of Short, at the variance b2.
pub(crate) fn short_table(row: &Row) -> [u128; 256] {
    gauss::alias_table(shape(row)[1] as u64, 1)
}

/// Short: 256 values at variance b2, each from 14 bytes of F(key, SHAPE, .., label).
#[inline(never)]
pub(crate) fn short(table: &[u128; 256], key: &Key, label: &Digest) -> Wiped<[i128; 256]> {
    let blocks = f(key, SHAPE, 0, 29, label);
    let (mut out, mut low, mut high) = (Wiped::new([0i128; 256]), [0u64; 256], [0u64; 256]);
    for c in 0..256 {
        (low[c], high[c]) = (table[c] as u64, (table[c] >> 64) as u64);
    }
    for p in 0..256 {
        let (block, at) = (p / 9, 14 * (p % 9));
        let b = &blocks.0[block][at..at + 14];
        let idx = b[0];
        let sign = i128::from(b[1] & 1);
        let mut top = 0u128;
        for m in 0..12 {
            top |= u128::from(b[2 + m]) << (8 * m);
        }
        let (mut lo, mut hi) = (0u64, 0u64);
        for c in 0..256 {
            let hit = ((c as u64 ^ u64::from(idx)).wrapping_sub(1) >> 63).wrapping_neg();
            lo |= low[c] & hit;
            hi |= high[c] & hit;
        }
        let threshold = u128::from(lo) | (u128::from(hi & 0xffff_ffff) << 64);
        let below = black_box((top.wrapping_sub(threshold) as i128) >> 127);
        let value = (i128::from(idx) & below) | (i128::from(hi >> 32) & !below);
        out.0[p] = value * (1 - 2 * sign);
    }
    out
}

/// Digits: count values in base L, 320 from each block of F(key, DITHER, .., label), or zeros at L = 1.
#[inline(never)]
pub(crate) fn digits(key: &Key, label: &Digest, l: u64, count: usize) -> Wiped<Vec<i128>> {
    let mut out = Wiped::new(vec![0i128; count]);
    if l == 1 {
        return out;
    }
    for m in 0..count.div_ceil(320) {
        let block = f(key, DITHER, m as u32, 1, label);
        let mut v = Wiped::new([0u64; 17]);
        for w in 0..17 {
            v.0[w] = u64::from_le_bytes(block.0[0][8 * w..8 * w + 8].try_into().unwrap_or([0; 8]));
        }
        for t in 0..320 {
            let mut carry = 0u128;
            for w in 0..17 {
                let x = u128::from(v.0[w]) * u128::from(l) + carry;
                v.0[w] = x as u64;
                carry = x >> 64;
            }
            if 320 * m + t < count {
                out.0[320 * m + t] = carry as i128;
            }
        }
    }
    out
}

/// E(x) = |x1|^2 + 32 |x2|^2.
fn energy(x: &Pair) -> i128 {
    let mut sum = 0i128;
    for l in 0..x.one.len() + x.two.len() {
        let (p, weight) = if l < x.one.len() { (&x.one[l], 1) } else { (&x.two[l - x.one.len()], 32) };
        for j in 0..256 {
            sum += weight * i128::from(p[j]) * i128::from(p[j]);
        }
    }
    sum
}

/// Shape: the nonce, and ahead, the part of the test's exponent that no challenge enters.
#[inline(never)]
pub(crate) fn shaped(
    row: &Row,
    s: &Pair,
    gram: &[i128; 256],
    kappa: i128,
    y0: &Pair,
    a: &[i128; 256],
    d: &[i128],
) -> (Wiped<Pair>, i128) {
    let [_, b2, ln_m, _, _] = shape(row);
    let (b2, l, z, up) = (i128::from(b2), i128::from(row.d as i64), i128::from(row.z(0)), up(row));
    let (n1, count) = (s.one.len(), s.one.len() + s.two.len());
    let mut y = Wiped::new(Pair { one: y0.one.clone(), two: y0.two.clone() });
    let mut g = [0i128; 256];
    let (by_l, by_z) = (By::new(l as u128), By::new(z as u128));
    let mut short = [0i32; 256];
    for j in 0..256 {
        short[j] = a[j] as i32;
    }
    for p in 0..count {
        let (f, v) =
            if p < n1 { (&s.one[p], &mut y.0.one[p]) } else { (&s.two[p - n1], &mut y.0.two[p - n1]) };
        let (shift, weight) = if p < n1 { (0, 1) } else { (2, 8) };
        let (mut part, back) = ([0i32; 256], conj(f));
        for j in 0..256 {
            part[j] = f[j] >> shift;
        }
        // |a| < 2^8 and |f| <= 2^9, so that each sum stays under 2^25.
        let moved = times_32(&short, &part);
        let (mut low, mut high) = ([0i32; 256], [0i32; 256]);
        for j in 0..256 {
            v[j] += by_l.div(i128::from(moved[j]) + d[256 * p + j]) as i32;
            (low[j], high[j]) = (v[j] & 4095, v[j] >> 12);
        }
        // A coefficient of a nonce lies under 2^24, so each half has at most 12 bits and each sum stays under 2^30.
        let (small, large) = (times_32(&back, &low), times_32(&back, &high));
        for j in 0..256 {
            g[j] += weight * (i128::from(small[j]) + (i128::from(large[j]) << 12));
        }
    }
    let mut m = [0i128; 256];
    for j in 0..256 {
        m[j] = by_z.div(g[j] * ((2 * l * b2) << 20));
    }
    let gm = times_64(gram, &m);
    for j in 0..256 {
        m[j] -= by_z.div(gm[j] * 2 * b2);
    }
    let mut n = [0i128; 256];
    for j in 0..256 {
        n[j] = (a[j] << 20) - m[j];
    }
    let gn = times_64(gram, &n);
    let exact = l * l * (energy(&y.0) - energy(y0)) * b2 * (1 << 41)
        + 2 * b2 * dot(&n, &gn)
        + z * (dot(&m, &m) - (dot(a, &m) << 21));
    let ceiling = -div(-exact, (b2 << (41 - up)) as u128);
    let zp = z << up;
    let ahead = ceiling - I256::mul(kappa - (i128::from(ln_m) << 70), zp).shr(100);
    (y, ahead)
}

/// The exponent e of the test: (2 L (<y, W1> + 8 <y', W2>) + |W1|^2 + 2 |W2|^2) 2^up + ahead, for W = c s.
#[inline(never)]
pub(crate) fn exponent(row: &Row, w: &Pair, y: &Pair, ahead: i128) -> i128 {
    let mut cross = 0i128;
    let mut square = 0i128;
    for p in 0..w.one.len() + w.two.len() {
        let (wp, yp, weight, second) = if p < w.one.len() {
            (&w.one[p], &y.one[p], 1, 1)
        } else {
            (&w.two[p - w.one.len()], &y.two[p - w.one.len()], 8, 2)
        };
        for j in 0..256 {
            cross += weight * i128::from(yp[j]) * i128::from(wp[j]);
            square += second * i128::from(wp[j]) * i128::from(wp[j]);
        }
    }
    ((2 * i128::from(row.d as i64) * cross + square) << up(row)) + ahead
}

/// The thresholds of the test: entry j is about 2^64 exp(-2^j / Z'), for Z' = Z 2^up.
pub(crate) fn powers(z: u128) -> [u64; BITS] {
    super::wide::powers(z)
}

/// Accept: e <= 0, or e < 2^70 and each set bit j of e has its coin below entry j.
pub(crate) fn accept(trials: &[u64; BITS], e: i128, coins: &[u64]) -> bool {
    let mut pass = 1u64;
    for j in 0..BITS {
        let bit = ((e >> j) & 1) as u64;
        let below = u64::from(coins[j] < trials[j]);
        pass &= (bit ^ 1) | below;
    }
    (e <= 0) | ((e < 1 << 70) & (pass == 1))
}
