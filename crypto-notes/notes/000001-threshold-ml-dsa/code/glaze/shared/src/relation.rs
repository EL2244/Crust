//! The relation that a score must meet, its entries, and the folding that turns it into one check value.
pub mod late;
pub mod sealed;

use crate::field::Fe;
use crate::hash;
use crate::hash::Digest;
use crate::params::DIM;
use crate::params::DIRECTION_BITS;
use crate::params::Derived;
use crate::params::ENDS;
use crate::params::ENTRIES;
use crate::params::FOLD;
use crate::params::KAPPA;
use crate::params::RANK_BITS;
use crate::params::SCORE_BITS;
use crate::params::SHELLS;
use crate::params::TAILS;
use crate::params::at;
use crate::params::centre;
use crate::squares;
use core::hint::black_box;
use glaze::fixed;
use glaze::ring;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// The equations, by the places of their weights.
pub mod rule {
    /// (R1), the norm of the direction.
    pub const NORM: usize = 0;
    /// (R3), the rank within its shell's bound.
    pub const RANK: usize = 1;
    /// (R4), the radius within its shell.
    pub const RADIUS: usize = 2;
    /// (R5), the pad is not too long.
    pub const PAD_LONG: usize = 3;
    /// (R6), the pad is not too short.
    pub const PAD_SHORT: usize = 4;
    /// (R7), the product.
    pub const PRODUCT: usize = 5;
    /// (R8), the gap.
    pub const GAP: usize = 6;
    /// (R9), the bound on the gap.
    pub const BOUND: usize = 7;
    /// (R2), for e_0 to e_15.
    pub const SHELL: usize = 8;
    /// (R10), for beta_0 to beta_12.
    pub const BIT: usize = 24;
}

/// Equations.
pub const EQUATIONS: usize = 37;
/// Levels of the folding.
const LEVELS: usize = 9;
/// Places of X and Y in use, and their length.
const PLACES: usize = 437;
const WIDTH: usize = 1 << LEVELS;
/// The bound on the norm of the rounded direction.
pub const NORM: i64 = (1 << DIRECTION_BITS) + 8;
const LABEL: &str = "pingo/fold";

/// What prover and checkers know of one proof.
#[derive(Clone, Copy)]
pub struct Statement<'a> {
    /// The name of the proof: pid, block, prover, content, attempt and commitment hash, as bytes.
    pub name: &'a [u8],
    /// The challenge, with coefficients in {-1, 0, 1}.
    pub c: &'a [i64; 256],
    /// The rotation times 2^24, rounded, row by row.
    pub rotation: &'a [i32],
    /// The shift of the rank.
    pub shift: u64,
    /// The score that the prover sent, o = n - rho mod 2^13.
    pub sent: u16,
}

/// What the prover knows.
#[derive(Clone, Copy)]
pub struct Witness<'a> {
    /// The rounded direction.
    pub a: &'a [i64; DIM],
    /// u.
    pub u: u64,
    /// The shell.
    pub shell: usize,
    /// The radius times 2^12, rounded.
    pub radius: i64,
    /// The coefficients 0 to 127 of kappa.
    pub kappa: &'a [i64; KAPPA],
    /// The rounded score n.
    pub score: i64,
    /// The sums of the bits of its mask.
    pub sums: &'a [u16; SCORE_BITS],
}

/// The self-adjoint element with these 128 coefficients.
fn whole(kappa: &[i64; KAPPA]) -> [i64; 256] {
    let mut out = [0i64; 256];
    out[0] = kappa[0];
    for t in 1..KAPPA {
        out[t] = kappa[t];
        out[256 - t] = -kappa[t];
    }
    out
}

/// x if it lies in [0, 2^bits), else zero. bad gains a set bit in the second case.
pub fn within(x: i128, bits: u32, bad: &mut u128) -> u128 {
    let past = (x as u128) >> bits;
    *bad |= past;
    let some = (past as u64) | ((past >> 64) as u64);
    let keep = black_box(((some | some.wrapping_neg()) >> 63).wrapping_sub(1));
    (x & keep as i64 as i128) as u128
}

/// Writes squares from place at on. bad gains a set bit unless they sum to n.
pub fn put(out: &mut [i128], at: usize, y: &[i128], n: u128, bad: &mut u128) {
    let mut sum = 0;
    for i in 0..y.len() {
        out[at + i] = y[i];
        sum += y[i].wrapping_mul(y[i]);
    }
    *bad |= sum as u128 ^ n;
}

/// All entries of a proof, in the order of params::at and not centred, and whether they meet the equations. The
/// verdict is opened. Coefficients of the direction and of kappa, the radius and the score lie below 2^20 in size, and
/// entries of the rotation below 2^25.
pub fn entries(d: &Derived, st: Statement, w: Witness) -> (Vec<i128>, bool) {
    let mut out = vec![0i128; ENTRIES];
    let mut bad = 0u128;
    let mut full = whole(w.kappa);
    let mut kc = ring::mul_sparse(st.c, &full);
    let (mut long, mut norm) = (0i128, 0i64);
    for i in 0..256 {
        long += kc[i] as i128 * kc[i] as i128;
    }
    let room = within(d.b as i128 * d.b as i128 - long, 62, &mut bad) as i128;
    let pad = fixed::isqrt(room as u128) as i128;
    let mut product = 0i128;
    for i in 0..DIM {
        let row = &st.rotation[i * DIM..(i + 1) * DIM];
        let mut turned = 0i64;
        for j in 0..DIM {
            turned = turned.wrapping_add((row[j] as i64).wrapping_mul(w.a[j]));
        }
        product += turned as i128 * if i < 256 { kc[i] } else { pad as i64 } as i128;
        out[i] = w.a[i] as i128;
        norm = norm.wrapping_add(w.a[i].wrapping_mul(w.a[i]));
    }
    let (mut bound, mut end, mut named) = (0i64, 0i64, 0i64);
    for l in 0..SHELLS {
        let other = (w.shell ^ l) as i64;
        let here = black_box(!((other | other.wrapping_neg()) >> 63));
        bound |= here & (TAILS[l] as i64 - 1);
        end |= here & ENDS[l];
        named |= here;
        if l > 0 {
            out[at::SHELL + l - 1] = (here & 1) as i128;
        }
    }
    bad |= !named as u128;
    let sum = w.u + st.shift;
    let rank = (sum & ((1 << RANK_BITS) - 1)) as i128;
    let gap = ((w.score as i128) << 63) + d.half + product.wrapping_mul(w.radius as i128);
    let carry = st.sent as i64 + crate::seeds::mask_of(w.sums) as i64 - w.score;
    bad |= (carry & ((1 << SCORE_BITS) - 1)) as u128;
    out[at::U] = w.u as i128;
    out[at::WRAP] = (sum >> RANK_BITS) as i128;
    out[at::RADIUS] = w.radius as i128;
    out[at::PAD] = pad;
    out[at::PRODUCT] = product;
    out[at::GAP] = gap;
    for l in 0..SCORE_BITS {
        out[at::HALVES + l] = (w.sums[l] >> 1) as i128;
    }
    out[at::CARRY] = (carry >> SCORE_BITS) as i128;
    // A range that fails takes the squares of 1.
    let n = (within((NORM * NORM).wrapping_sub(norm) as i128, 18, &mut bad) << 2) | 1;
    put(&mut out, at::SQUARES, &squares::three(n as u64, squares::NORM), n, &mut bad);
    let n = (within(rank.wrapping_mul((bound as i128).wrapping_sub(rank)), 62, &mut bad) << 2) | 1;
    put(&mut out, at::SQUARES + 3, &squares::four(n as u64), n, &mut bad);
    let n = (within(w.radius.wrapping_mul(end.wrapping_sub(w.radius)) as i128, 32, &mut bad) << 2) | 1;
    put(&mut out, at::SQUARES + 7, &squares::three(n as u64, squares::RADIUS), n, &mut bad);
    let left = room - pad.wrapping_mul(pad);
    let n = (within(left, 22, &mut bad) << 2) | 1;
    put(&mut out, at::SQUARES + 10, &squares::three(n as u64, squares::PAD), n, &mut bad);
    let n = (within(pad + pad - left, 22, &mut bad) << 2) | 1;
    put(&mut out, at::SQUARES + 13, &squares::three(n as u64, squares::PAD), n, &mut bad);
    let below = within(d.tolerance - gap, 66, &mut bad);
    let above = within(d.tolerance + gap, 66, &mut bad);
    out[at::SQUARES + 16..].copy_from_slice(&squares::rest(below, above));
    full.zeroize();
    kc.zeroize();
    (out, ct::open(bad == 0))
}

/// The first count coefficients of x c, for a public c with coefficients in {-1, 0, 1}.
pub fn spin(x: &[Fe], c: &[i64; 256], count: usize) -> Vec<Fe> {
    // Room for one more value, so that no block with secrets is moved.
    let mut out = Vec::with_capacity(count + 1);
    out.resize(count, Fe::ZERO);
    for e in 0..256 {
        if c[e] != 0 {
            for i in 0..count {
                let term = x[(i + 256 - e) % 256];
                out[i] = if (c[e] > 0) == (i >= e) { out[i] + term } else { out[i] - term };
            }
        }
    }
    out
}

/// Bits of a limb of a field value in turn: 257 products with entries below 2^25 sum to less than 2^63.
const LIMB: usize = 29;
const LIMBS: usize = 9;

/// The row vector k times the rotation.
pub fn turn(k: &[Fe], rotation: &[i32]) -> Vec<Fe> {
    let mut sums = [[0i64; DIM]; LIMBS];
    for i in 0..DIM {
        let (w, row) = (k[i].words(), &rotation[i * DIM..(i + 1) * DIM]);
        for l in 0..LIMBS {
            let (word, from) = (LIMB * l / 64, LIMB * l % 64);
            let pair = w[word] as u128 | if word < 3 { (w[word + 1] as u128) << 64 } else { 0 };
            let limb = ((pair >> from) as i32 & ((1 << LIMB) - 1)) as i64;
            for p in 0..DIM {
                sums[l][p] = sums[l][p].wrapping_add(limb.wrapping_mul(row[p] as i64));
            }
        }
    }
    let mut out = Vec::with_capacity(DIM);
    for p in 0..DIM {
        let (mut words, mut carry) = ([0u64; 8], 0i128);
        for l in 0..LIMBS {
            carry += sums[l][p] as i128;
            let digit = ((carry & ((1 << LIMB) - 1)) as u128) << (LIMB * l % 64);
            words[LIMB * l / 64] |= digit as u64;
            words[LIMB * l / 64 + 1] |= (digit >> 64) as u64;
            carry >>= LIMB;
        }
        // 2^261 = 19 * 2^6.
        out.push(Fe::of_wide(&words) + Fe::signed(carry * 1216));
        words.zeroize();
    }
    sums.zeroize();
    out
}

/// The batch of all equations as one claim <X, Y> = Z. It is affine in the entries x, kappa, the sums and x_0, which
/// are values at the prover and points at a checker.
pub struct Claim {
    /// X.
    pub x: Vec<Fe>,
    /// Y.
    pub y: Vec<Fe>,
    /// Z.
    pub z: Fe,
}

impl Drop for Claim {
    fn drop(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
    }
}

/// The claim, for the weights b of the equations.
pub fn claim(d: &Derived, st: Statement, b: &[Fe], x: &[Fe], kappa: &[Fe], sums: &[Fe], x0: Fe) -> Claim {
    let four = Fe::small(4);
    let (radius, pad, product, gap) = (x[at::RADIUS], x[at::PAD], x[at::PRODUCT], x[at::GAP]);
    let mut full = vec![Fe::ZERO; 256];
    full[0] = kappa[0];
    for t in 1..KAPPA {
        full[t] = kappa[t];
        full[256 - t] = -kappa[t];
    }
    let mut k = spin(&full, st.c, 256);
    // <kappa, form> is the squared norm of kappa c, once the coefficients from 1 on count twice.
    let mut form = spin(&k, &ring::adjoint_int(st.c), KAPPA);
    k.push(pad);
    let mut turned = turn(&k, st.rotation);
    let (mut xs, mut ys) = (Vec::with_capacity(WIDTH), Vec::with_capacity(WIDTH));
    let norm = four * b[rule::NORM];
    for i in 0..DIM {
        xs.push(x[i]);
        ys.push(norm * x[i] + b[rule::PRODUCT] * turned[i]);
    }
    let pads = four * (b[rule::PAD_LONG] + b[rule::PAD_SHORT]);
    for t in 0..KAPPA {
        xs.push(kappa[t]);
        ys.push(if t == 0 { pads } else { pads + pads } * form[t]);
    }
    xs.push(pad);
    ys.push(pads * pad);
    let signs = [
        (3, b[rule::NORM]),
        (4, -b[rule::RANK]),
        (3, -b[rule::RADIUS]),
        (3, b[rule::PAD_LONG]),
        (3, -b[rule::PAD_SHORT]),
    ];
    let mut next = at::SQUARES;
    for g in 0..signs.len() {
        for _ in 0..signs[g].0 {
            xs.push(x[next]);
            ys.push(signs[g].1 * x[next]);
            next += 1;
        }
    }
    for v in [gap, x[next], x[next + 1]] {
        xs.push(v);
        ys.push(b[rule::BOUND] * v);
    }
    let b2 = d.b as i128 * d.b as i128;
    let tolerance = Fe::signed(d.tolerance);
    let mut z = b[rule::NORM] * Fe::small((4 * NORM * NORM + 1) as u64) - b[rule::RANK] - b[rule::RADIUS]
        + b[rule::PAD_LONG] * Fe::signed(4 * b2 + 1)
        + b[rule::PAD_SHORT] * (Fe::signed(4 * b2 - 1) - Fe::small(8) * pad)
        + b[rule::PRODUCT] * product
        + b[rule::BOUND] * (tolerance * tolerance - x[next + 2]);
    let mut first = Fe::ONE;
    for l in 1..SHELLS {
        first = first - x[at::SHELL + l - 1];
    }
    let (mut bound, mut end) = (Fe::ZERO, Fe::ZERO);
    for l in 0..SHELLS {
        let e = if l == 0 { first } else { x[at::SHELL + l - 1] };
        let weighed = b[rule::SHELL + l] * e;
        xs.push(e);
        ys.push(weighed);
        z = z + weighed;
        bound = bound + Fe::small(TAILS[l] - 1) * e;
        end = end + Fe::small(ENDS[l] as u64) * e;
    }
    let mut score = Fe::small(st.sent as u64) - Fe::small(1 << SCORE_BITS) * x[at::CARRY];
    for l in 0..SCORE_BITS {
        let beta = sums[l] - x[at::HALVES + l] - x[at::HALVES + l];
        let weighed = b[rule::BIT + l] * beta;
        xs.push(beta);
        ys.push(weighed);
        z = z + weighed;
        score = score + Fe::small(1 << l) * beta;
    }
    z = z + b[rule::GAP] * (gap - Fe::small(1 << 63) * score - Fe::signed(d.half));
    let rank = x[at::U] + Fe::small(st.shift) - Fe::small(1 << RANK_BITS) * x[at::WRAP];
    xs.push(rank);
    ys.push(four * b[rule::RANK] * (bound - rank));
    xs.push(radius);
    ys.push(four * b[rule::RADIUS] * (end - radius) + b[rule::GAP] * product);
    xs.push(x0);
    ys.push(Fe::ZERO);
    full.zeroize();
    k.zeroize();
    form.zeroize();
    turned.zeroize();
    Claim { x: xs, y: ys, z }
}

/// The stream of the first call.
fn opening(st: Statement, masked: &[u8]) -> Stream {
    hash::xof(LABEL, &[&[0], st.name, &st.sent.to_le_bytes(), masked])
}

/// The first call: h_0 and a weight for each equation, from the statement and the masked entries as bytes.
fn first(st: Statement, masked: &[u8]) -> (Digest, Vec<Fe>) {
    let mut s = opening(st, masked);
    let mut h = [0u8; 64];
    s.squeeze(&mut h);
    let mut b = Vec::with_capacity(EQUATIONS);
    for _ in 0..EQUATIONS {
        b.push(hash::field(&mut s));
    }
    (h, b)
}

/// Masked entries as integers of 128 bits.
pub fn as_bytes(masked: &[i128]) -> Vec<u8> {
    let mut out = Vec::with_capacity(16 * masked.len());
    for i in 0..masked.len() {
        out.extend_from_slice(&masked[i].to_le_bytes());
    }
    out
}

/// The call of level l, from 0: it moves h on and gives the coin.
fn level(l: usize, h: &mut Digest, low: Fe, high: Fe) -> Fe {
    let mut s = hash::xof(LABEL, &[&[l as u8 + 1], &h[..], &low.encode(), &high.encode()]);
    s.squeeze(h);
    hash::field(&mut s)
}

/// The prover's folding of a claim.
fn fold_down(mut c: Claim, mut h: Digest, fold: &[Fe]) -> [Fe; FOLD] {
    c.x.resize(WIDTH, Fe::ZERO);
    c.y.resize(WIDTH, Fe::ZERO);
    let mut out = [Fe::ZERO; FOLD];
    for l in 0..LEVELS {
        let m = WIDTH >> (l + 1);
        let (mut at0, mut at2) = (Fe::ZERO, Fe::ZERO);
        for i in 0..m {
            // The upper halves now hold the differences, and the lines pass lower + 2 difference at 2.
            let (dx, dy) = (c.x[m + i] - c.x[i], c.y[m + i] - c.y[i]);
            at0 = at0 + c.x[i] * c.y[i];
            at2 = at2 + (c.x[m + i] + dx) * (c.y[m + i] + dy);
            c.x[m + i] = dx;
            c.y[m + i] = dy;
        }
        out[2 * l] = ct::open(at0 - fold[2 * l]);
        out[2 * l + 1] = ct::open(at2 - fold[2 * l + 1]);
        let coin = level(l, &mut h, out[2 * l], out[2 * l + 1]);
        for i in 0..m {
            c.x[i] = c.x[i] + coin * c.x[m + i];
            c.y[i] = c.y[i] + coin * c.y[m + i];
        }
    }
    out[2 * LEVELS] = ct::open(c.x[0]);
    out
}

/// A checker's point of the check value, from its points of the claim.
fn check(c: &Claim, mut h: Digest, folding: &[Fe; FOLD], fold: &[Fe]) -> Fe {
    // (P + 1) / 2.
    let half = Fe::of_words([u64::MAX - 8, u64::MAX, u64::MAX, u64::MAX >> 2]);
    let mut coins = [Fe::ZERO; LEVELS];
    let mut z = c.z;
    for l in 0..LEVELS {
        let t = level(l, &mut h, folding[2 * l], folding[2 * l + 1]);
        let (at0, at2) = (folding[2 * l] + fold[2 * l], folding[2 * l + 1] + fold[2 * l + 1]);
        let (t1, t2) = (t - Fe::ONE, t - Fe::small(2));
        z = t1 * t2 * half * at0 - t * t2 * (z - at0) + t * t1 * half * at2;
        coins[l] = t;
    }
    // The weight of a place is a product of one factor for each level: the coin in an upper half, else one less it.
    let mut weights = vec![Fe::ONE; WIDTH];
    for l in (0..LEVELS).rev() {
        let m = WIDTH >> (l + 1);
        for i in 0..m {
            weights[m + i] = weights[i] * coins[l];
            weights[i] = weights[i] - weights[m + i];
        }
    }
    let (mut x, mut y) = (Fe::ZERO, Fe::ZERO);
    for p in 0..PLACES {
        x = x + weights[p] * c.x[p];
        y = y + weights[p] * c.y[p];
    }
    let sent = folding[2 * LEVELS];
    let gamma = hash::field(&mut hash::xof(LABEL, &[&[LEVELS as u8 + 1], &h, &sent.encode()]));
    gamma * (x - sent) + sent * y - z
}

/// Integers as field values.
pub fn lift(v: &[i128]) -> Vec<Fe> {
    let mut out = Vec::with_capacity(v.len());
    for i in 0..v.len() {
        out.push(Fe::signed(v[i]));
    }
    out
}

/// The folding: two masked values for each level, then x. masked holds the entries as sent, and fold the field masks
/// (two for each level, then x_0).
pub fn prove(
    d: &Derived,
    st: Statement,
    entries: &[i128],
    kappa: &[i64; KAPPA],
    sums: &[u16; SCORE_BITS],
    masked: &[i128],
    fold: &[Fe],
) -> [Fe; FOLD] {
    let (h, b) = first(st, &as_bytes(masked));
    let mut x = lift(entries);
    let (mut k, mut s) = ([Fe::ZERO; KAPPA], [Fe::ZERO; SCORE_BITS]);
    for t in 0..KAPPA {
        k[t] = Fe::signed(kappa[t] as i128);
    }
    for l in 0..SCORE_BITS {
        s[l] = Fe::small(sums[l] as u64);
    }
    let c = claim(d, st, &b, &x, &k, &s, fold[2 * LEVELS]);
    x.zeroize();
    k.zeroize();
    s.zeroize();
    fold_down(c, h, fold)
}

/// A checker's point of the check value, from the entries and the folding as sent, its points of the masks of the
/// entries and of the field masks, its points of kappa, and its points of the sums of bits.
pub fn point(
    d: &Derived,
    st: Statement,
    masked: &[i128],
    folding: &[Fe; FOLD],
    masks: &[Fe],
    fold: &[Fe],
    kappa: &[Fe],
    sums: &[Fe; SCORE_BITS],
) -> Fe {
    let (h, b) = first(st, &as_bytes(masked));
    let mut x = Vec::with_capacity(ENTRIES);
    for i in 0..ENTRIES {
        x.push(Fe::signed(masked[i] + centre(i)) - masks[i]);
    }
    let c = claim(d, st, &b, &x, kappa, sums, fold[2 * LEVELS]);
    x.zeroize();
    check(&c, h, folding, fold)
}

/// Prover and checker with rules left out, on entries of any size, for tests of soundness.
#[cfg(feature = "lab")]
pub mod lab {
    use super::*;

    /// The rules that are left out.
    #[derive(Clone, Copy, Debug, Default)]
    pub struct Dropped {
        /// One bit for each equation, by its place in rule.
        pub equations: u64,
        /// The first call reads the entries of the leaf alone.
        pub late: bool,
    }

    /// h_0 and the weights, with zeros for the equations left out. Masked entries are read as field values.
    pub fn weights(st: &Statement, masked: &[Fe], off: Dropped) -> (Digest, Vec<Fe>) {
        let read = if off.late { &masked[..crate::params::LEAF] } else { masked };
        let bytes: Vec<u8> = read.iter().flat_map(Fe::encode).collect();
        let (h, mut b) = first(*st, &bytes);
        for i in 0..EQUATIONS {
            if (off.equations >> i) & 1 == 1 {
                b[i] = Fe::ZERO;
            }
        }
        (h, b)
    }

    /// The folding for any entries.
    pub fn prove(
        d: &Derived,
        st: &Statement,
        entries: &[Fe],
        kappa: &[Fe],
        sums: &[Fe],
        masked: &[Fe],
        fold: &[Fe],
        off: Dropped,
    ) -> [Fe; FOLD] {
        let (h, b) = weights(st, masked, off);
        fold_down(claim(d, *st, &b, entries, kappa, sums, fold[2 * LEVELS]), h, fold)
    }

    /// A checker's point of the check value.
    pub fn point(
        d: &Derived,
        st: &Statement,
        masked: &[Fe],
        folding: &[Fe; FOLD],
        masks: &[Fe],
        fold: &[Fe],
        kappa: &[Fe],
        sums: &[Fe],
        off: Dropped,
    ) -> Fe {
        let (h, b) = weights(st, masked, off);
        let x: Vec<Fe> = (0..ENTRIES).map(|i| masked[i] + Fe::signed(centre(i)) - masks[i]).collect();
        check(&claim(d, *st, &b, &x, kappa, sums, fold[2 * LEVELS]), h, folding, fold)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params;

    fn power(x: Fe, e: usize) -> Fe {
        (0..e).fold(Fe::ONE, |p, _| p * x)
    }

    /// X, Y and Z on arbitrary inputs, against the function vectors of code/calc/variants/_shared_proof.py. The vectors
    /// are read at 3, as polynomials.
    #[test]
    fn vector_of_the_claim() {
        let d = params::derive(&params::row(7, 10, 4).unwrap());
        let entry = |i: i128| (1 - 2 * (i % 2)) * (i * i + 1) * 3i128.pow(i as u32 % 40);
        let x = lift(&(0..ENTRIES as i128).map(entry).collect::<Vec<_>>());
        let kappa = lift(&(0..128).map(|t| 7 * t * t - 900).collect::<Vec<_>>());
        let sums = lift(&(0..13).map(|l| 5 * l + 2).collect::<Vec<_>>());
        let mut c = [0; 256];
        (0..49).for_each(|e| c[5 * e + e % 3] = if e % 3 == 0 { -1 } else { 1 });
        let at = |i: i32, j: i32| (i * j * 31 + 7 * i + j) % (1 << 25) - (1 << 24);
        let rotation: Vec<i32> = (0..257 * 257).map(|p| at(p / 257, p % 257)).collect();
        let st = Statement { name: b"", c: &c, rotation: &rotation, shift: 123456789, sent: 4321 };
        let b: Vec<Fe> = (0..37).map(|i| power(Fe::small(i + 2), 50)).collect();
        let claim = claim(&d, st, &b, &x, &kappa, &sums, Fe::small(77));
        assert_eq!((claim.x.len(), claim.y.len()), (PLACES, PLACES));
        let read = |v: &[Fe]| v.iter().rev().fold(Fe::ZERO, |s, &a| s * Fe::small(3) + a);
        let hex = |v: Fe| v.encode().iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(
            [hex(read(&claim.x)), hex(read(&claim.y)), hex(claim.z)],
            [
                "8f1eefbd429ea0b9347c73731504f69f4b4361e9e31b034ec05ea11b66ff657b",
                "cc00a42533c21d4332d382b4e6efff3db0aa9b5e97be5879c286904a88669d49",
                "450001c7f9db6766a0a9cf239dd6b870c9b3259cca59ec0ee672f78797b9be05"
            ]
        );
    }

    /// B, the constant of (R8) and the tolerance on each row, against values from ln 2 at 640 bits.
    #[test]
    fn vector_of_the_constants() {
        let want: [(i64, i128, i128); 10] = [
            (398162, 7374370726287385786, 14323120023788740558),
            (421156, 8250710194134210690, 14615665073563454606),
            (258382, 3105488028661950010, 12544745358332120153),
            (433258, 8731694441144026151, 14769634813163941229),
            (511318, 12161510283153236263, 15762766351191869321),
            (278350, 3604025039097932728, 12798791611872238885),
            (372747, 6462992647779727454, 13999773392492560793),
            (287427, 3842912289793779185, 12914275277907077513),
            (299529, 4173333595727311692, 13068245017507564135),
            (312236, 4534937411740177557, 13229911971821180357),
        ];
        assert_eq!(params::ROWS.map(|r| params::derive(&r)).map(|d| (d.b, d.half, d.tolerance)), want);
    }

    /// The limbs hold at the largest entries and values.
    #[test]
    fn turn_holds_at_its_bounds() {
        for sign in [-1, 1] {
            let rotation = vec![sign * ((1 << 25) - 1); DIM * DIM];
            let top = -Fe::ONE;
            let want = top * Fe::signed(257 * rotation[0] as i128);
            assert!(turn(&[top; DIM], &rotation).iter().all(|&v| v == want));
        }
    }

    #[test]
    fn within_keeps_its_range_alone() {
        for (x, kept) in
            [(0, true), (255, true), (256, false), (-1, false), (1 << 80, false), (i128::MIN, false)]
        {
            let mut bad = 0;
            assert_eq!((within(x, 8, &mut bad), bad == 0), (if kept { x as u128 } else { 0 }, kept));
        }
    }

    /// A claim on values from a stream whose Z is off by error, with field masks.
    fn drawn(error: u64) -> (Claim, Vec<Fe>) {
        let mut s = hash::xof("pingo/test", &[b"claim"]);
        let mut take = |n: usize| (0..n).map(|_| hash::field(&mut s)).collect::<Vec<Fe>>();
        let (x, y, fold) = (take(PLACES), take(PLACES), take(FOLD));
        let z = x.iter().zip(&y).fold(Fe::small(error), |z, (&a, &b)| z + a * b);
        (Claim { x, y, z }, fold)
    }

    /// A prover that folds truly and carries the error of its claim along. Only the step named is solved: in
    /// a level so that the error vanishes at the coin of the true message, and at the last step as Z / Y.
    /// It gives the message, and the error left if the coin does not read the value (for Z / Y, at gamma 0).
    fn solved(error: u64, step: usize) -> ([Fe; FOLD], Fe) {
        let (Claim { ref x, ref y, .. }, fold) = drawn(error);
        let (mut x, mut y, mut h, mut out) = (x.clone(), y.clone(), [0u8; 64], [Fe::ZERO; FOLD]);
        x.resize(WIDTH, Fe::ZERO);
        y.resize(WIDTH, Fe::ZERO);
        let (mut e, half) = (Fe::small(error), Fe::small(2).inverse());
        for l in 0..LEVELS {
            let m = WIDTH >> (l + 1);
            let at = |v: &[Fe], i: usize, t: Fe| v[i] + t * (v[m + i] - v[i]);
            let g = |t: Fe| (0..m).fold(Fe::ZERO, |s, i| s + at(&x, i, t) * at(&y, i, t));
            (out[2 * l], out[2 * l + 1]) = (g(Fe::ZERO) - fold[2 * l], g(Fe::small(2)) - fold[2 * l + 1]);
            let (before, t) = (h, level(l, &mut h, out[2 * l], out[2 * l + 1]));
            let (t1, t2) = (t - Fe::ONE, t - Fe::small(2));
            e = -(e * t * t2);
            if step / 2 == l {
                let by = if step.is_multiple_of(2) { t1 * t2 * half + t * t2 } else { t * t1 * half };
                out[step] = out[step] - e * by.inverse();
                (e, h) = (Fe::ZERO, before);
                level(l, &mut h, out[2 * l], out[2 * l + 1]);
            }
            (x, y) = ((0..m).map(|i| at(&x, i, t)).collect(), (0..m).map(|i| at(&y, i, t)).collect());
        }
        out[2 * LEVELS] = x[0];
        if step == 2 * LEVELS {
            out[step] = x[0] + e * y[0].inverse();
            e = out[step] * y[0] - x[0] * y[0] - e;
        }
        (out, e)
    }

    /// A false claim fails, also with a value of a level solved after its coin, or with Z / Y as last value.
    /// A true claim passes with the same prover. tests/cheats.rs tries to solve the last value after gamma.
    #[test]
    fn each_coin_reads_all_values_before_it() {
        let value = |error, sent: &[Fe; FOLD]| check(&drawn(error).0, [0; 64], sent, &drawn(error).1);
        let (true_claim, fold) = drawn(0);
        assert_eq!(fold_down(true_claim, [0; 64], &fold), solved(0, FOLD).0);
        assert_eq!(value(0, &solved(0, FOLD).0), Fe::ZERO);
        assert!(solved(5, FOLD).1 != Fe::ZERO && value(5, &solved(5, FOLD).0) != Fe::ZERO);
        for step in 0..FOLD {
            let (sent, left) = solved(5, step);
            assert!(left == Fe::ZERO && value(5, &sent) != Fe::ZERO, "{step}");
        }
    }
}
