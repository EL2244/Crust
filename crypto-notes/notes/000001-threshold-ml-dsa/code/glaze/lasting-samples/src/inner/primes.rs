//! Transforms modulo eight primes below 2^27. Their product passes 2^215, and an inner product lies below 2^214 in size.
use super::BATCH;
use crate::params::DEGREE as N;
use crate::wide::{self, Q2};
use moulin_mpc::ring::I192;

/// One residue for each prime, not always the least.
pub type Eight = [u32; 8];

/// The values of a batch of vectors at one place.
#[derive(Clone, Copy, Default)]
#[repr(align(64))]
pub struct Batch(pub [Eight; BATCH]);

impl zeroize::DefaultIsZeroes for Batch {}

/// Eight residues, two in a word, as products read them.
pub type Paired = [u64; 4];

/// A batch in this form.
#[derive(Clone, Copy, Default)]
#[repr(align(64))]
pub struct Pairs([Paired; BATCH]);

impl zeroize::DefaultIsZeroes for Pairs {}

/// The residues two in a word.
#[inline(always)]
pub const fn paired(x: &Eight) -> Paired {
    let (mut out, mut k) = ([0; 4], 0);
    while k < 4 {
        out[k] = x[2 * k] as u64 | (x[2 * k + 1] as u64) << 32;
        k += 1;
    }
    out
}

const PRIMES: Eight =
    [134_215_681, 134_212_097, 134_210_561, 134_203_393, 134_176_769, 134_175_233, 134_166_017, 134_163_457];
/// A root of X^256 + 1 for each.
const ROOTS: Eight =
    [76_110_079, 117_535_966, 93_480_128, 28_648_184, 131_177_228, 131_854_654, 2_309_340, 81_379_892];

/// A factor w below the prime, with floor(2^32 w / p).
#[derive(Clone, Copy)]
struct Factor([Eight; 2]);

const fn power(x: u64, mut e: u64, p: u64) -> u64 {
    let (mut out, mut x) = (1, x % p);
    while e > 0 {
        if e & 1 == 1 {
            out = out * x % p;
        }
        (x, e) = (x * x % p, e >> 1);
    }
    out
}

const fn factor(w: [u64; 8]) -> Factor {
    let (mut out, mut k) = ([[0; 8]; 2], 0);
    while k < 8 {
        (out[0][k], out[1][k]) = (w[k] as u32, ((w[k] << 32) / PRIMES[k] as u64) as u32);
        k += 1;
    }
    Factor(out)
}

/// The powers of the roots with the bits of the exponent turned around, or their negatives.
const fn turns(negated: bool) -> [Factor; N] {
    let (mut out, mut m) = ([Factor([[0; 8]; 2]); N], 0);
    while m < N {
        let (mut w, mut k) = ([0; 8], 0);
        while k < 8 {
            w[k] = power(ROOTS[k] as u64, (m as u8).reverse_bits() as u64, PRIMES[k] as u64);
            if negated {
                w[k] = PRIMES[k] as u64 - w[k];
            }
            k += 1;
        }
        out[m] = factor(w);
        m += 1;
    }
    out
}

/// 2^shift, times the inverse of 256 and of all other primes if scaled.
const fn constant(shift: u64, scaled: bool) -> [u64; 8] {
    let (mut out, mut k) = ([0; 8], 0);
    while k < 8 {
        let (p, mut j) = (PRIMES[k] as u64, 0);
        let mut below = N as u64;
        while j < 8 {
            if j != k {
                below = below * PRIMES[j] as u64 % p;
            }
            j += 1;
        }
        out[k] = power(2, shift, p) * if scaled { power(below, p - 2, p) } else { 1 } % p;
        k += 1;
    }
    out
}

/// The product of the primes but number k, modulo Q2.
const fn others(k: usize) -> I192 {
    let (mut out, mut j) = (I192::ONE, 0);
    while j < 8 {
        let mut bit = 27;
        let mut next = I192::ZERO;
        while bit > 0 && j != k {
            bit -= 1;
            next = next.add(next).add(out.mul_u64((PRIMES[j] >> bit & 1) as u64));
            while next.less(Q2) == 0 {
                next = next.sub(Q2);
            }
        }
        if j != k {
            out = next;
        }
        j += 1;
    }
    out
}

/// Six limbs of 30 bits.
const fn limbs(x: I192) -> Eight {
    let (mut out, mut j) = ([0; 8], 0);
    while j < 6 {
        out[j] = x.shr(30 * j as u32).0[0] as u32 & ((1 << 30) - 1);
        j += 1;
    }
    out
}

/// For each prime, the limbs of the product of the others and floor(2^58 / p).
const fn weights() -> [Paired; 8] {
    let (mut out, mut k) = ([[0; 4]; 8], 0);
    while k < 8 {
        let mut row = limbs(others(k));
        row[6] = ((1 << 58) / PRIMES[k] as u64) as u32;
        out[k] = paired(&row);
        k += 1;
    }
    out
}

/// 2^(32 j) for j below 6.
const fn words() -> [Paired; 6] {
    let (mut out, mut j) = ([[0; 4]; 6], 0);
    while j < 6 {
        out[j] = paired(&factor(constant(32 * j as u64, false)).0[0]);
        j += 1;
    }
    out
}

static FORWARD: [Factor; N] = turns(false);
static BACKWARD: [Factor; N] = turns(true);
const PLAIN: [Factor; 2] = [factor(constant(0, false)), factor(constant(32, false))];
const SCALED: [Factor; 2] = [factor(constant(0, true)), factor(constant(32, true))];
static WEIGHTS: [Paired; 8] = weights();
/// Minus the product of all primes.
static ALL: Paired = paired(&limbs(Q2.sub(others(8))));
static WORDS: [Paired; 6] = words();

/// Keeps the compiler from joining the turns of a loop, so that the eight primes fill the vector lanes.
#[inline(always)]
fn apart() {
    core::hint::black_box(());
}

/// x w, below 2 p for any x.
#[inline(always)]
fn times(x: &Eight, w: &Factor) -> Eight {
    let mut out = [0; 8];
    for k in 0..8 {
        let quotient = ((x[k] as u64).wrapping_mul(w.0[1][k] as u64) >> 32) as u32;
        out[k] = x[k].wrapping_mul(w.0[0][k]).wrapping_sub(quotient.wrapping_mul(PRIMES[k]));
    }
    out
}

/// x, or x - m p if x is m p or more, for x below 2 m p.
#[inline(always)]
fn less(x: &Eight, m: u32) -> Eight {
    let mut out = [0; 8];
    for k in 0..8 {
        let y = x[k].wrapping_sub(m * PRIMES[k]);
        out[k] = y.wrapping_add((y as i32 >> 31) as u32 & (m * PRIMES[k]));
    }
    out
}

/// Sums for the primes of even and of odd number.
type Sums = [[u64; 4]; 2];

#[inline(always)]
fn add(sums: &mut Sums, x: &Paired, y: &Paired) {
    for k in 0..4 {
        sums[0][k] = sums[0][k].wrapping_add((x[k] & 0xffff_ffff).wrapping_mul(y[k] & 0xffff_ffff));
        sums[1][k] = sums[1][k].wrapping_add((x[k] >> 32).wrapping_mul(y[k] >> 32));
    }
}

/// The same for a word x below 2^32 at all places.
#[inline(always)]
fn add_times(sums: &mut Sums, x: u64, y: &Paired) {
    for k in 0..4 {
        sums[0][k] = sums[0][k].wrapping_add((x & 0xffff_ffff).wrapping_mul(y[k] & 0xffff_ffff));
        sums[1][k] = sums[1][k].wrapping_add((x & 0xffff_ffff).wrapping_mul(y[k] >> 32));
    }
}

/// A sum times the factor, below 2 p.
#[inline(always)]
fn reduced(sums: &Sums, by: &[Factor; 2]) -> Eight {
    let (mut low, mut high) = ([0; 8], [0; 8]);
    for k in 0..8 {
        (low[k], high[k]) = (sums[k % 2][k / 2] as u32, (sums[k % 2][k / 2] >> 32) as u32);
    }
    (low, high) = (times(&low, &by[0]), times(&high, &by[1]));
    for k in 0..8 {
        low[k] = low[k].wrapping_add(high[k]);
    }
    less(&low, 2)
}

/// x + w y and x - w y, each up to 2 p above x.
#[inline(always)]
fn cross(x: &Eight, y: &Eight, w: &Factor) -> (Eight, Eight) {
    let (t, mut low, mut high) = (times(y, w), [0; 8], [0; 8]);
    for k in 0..8 {
        low[k] = x[k].wrapping_add(t[k]);
        high[k] = x[k].wrapping_add(2 * PRIMES[k]).wrapping_sub(t[k]);
    }
    (low, high)
}

/// The layers of the transform from the distance len down to last. Entries below 2 p end below 18 p after all eight.
fn forward(a: &mut [Batch], mut len: usize, last: usize) {
    while len >= last {
        for block in 0..N / (2 * len) {
            let (low, high) = a[2 * len * block..2 * len * (block + 1)].split_at_mut(len);
            let w = &FORWARD[N / (2 * len) + block];
            for j in 0..len {
                for c in 0..BATCH {
                    apart();
                    (low[j].0[c], high[j].0[c]) = cross(&low[j].0[c], &high[j].0[c], w);
                }
            }
        }
        len /= 2;
    }
}

/// 256 times the coefficients, on entries below 2 p.
pub fn backward(a: &mut [Batch]) {
    let (mut m, mut len) = (N, 1);
    while len < N {
        for block in 0..N / (2 * len) {
            m -= 1;
            let (low, high) = a[2 * len * block..2 * len * (block + 1)].split_at_mut(len);
            for j in 0..len {
                for c in 0..BATCH {
                    apart();
                    let (x, y, mut sum, mut gap) = (low[j].0[c], high[j].0[c], [0; 8], [0; 8]);
                    for k in 0..8 {
                        sum[k] = x[k].wrapping_add(y[k]);
                        gap[k] = x[k].wrapping_add(2 * PRIMES[k]).wrapping_sub(y[k]);
                    }
                    (low[j].0[c], high[j].0[c]) = (less(&sum, 2), times(&gap, &BACKWARD[m]));
                }
            }
        }
        len *= 2;
    }
}

/// The values of the short elements that begin at these places, below 18 p. Value i goes to place step i of out.
pub fn short(x: &[i32], at: [usize; BATCH], room: &mut [Batch], out: &mut [Pairs], step: usize) {
    for i in 0..N / 2 {
        for c in 0..BATCH {
            apart();
            let (a, b) = (x[at[c] + i] as u32, x[at[c] + N / 2 + i] as u32);
            let (mut low, mut high) = (PRIMES, PRIMES);
            for k in 0..8 {
                low[k] = low[k].wrapping_add(a);
                high[k] = high[k].wrapping_add(b);
            }
            (room[i].0[c], room[N / 2 + i].0[c]) = cross(&low, &high, &FORWARD[1]);
        }
    }
    forward(room, N / 4, 2);
    for i in 0..N / 2 {
        for c in 0..BATCH {
            apart();
            let (low, high) = cross(&room[2 * i].0[c], &room[2 * i + 1].0[c], &FORWARD[N / 2 + i]);
            (out[step * 2 * i].0[c], out[step * (2 * i + 1)].0[c]) = (paired(&low), paired(&high));
        }
    }
}

/// The values of the elements that begin at these places, with coefficients below 2^176, below p.
pub fn public(x: &[I192], at: [usize; BATCH], out: &mut [Batch]) {
    for i in 0..N {
        for c in 0..BATCH {
            apart();
            let mut sums = [[0; 4]; 2];
            for j in 0..6 {
                add_times(&mut sums, x[at[c] + i].0[j / 2] >> (32 * (j % 2)), &WORDS[j]);
            }
            out[i].0[c] = reduced(&sums, &PLAIN);
        }
    }
    forward(out, N / 2, 1);
    for i in 0..N {
        for c in 0..BATCH {
            apart();
            out[i].0[c] = less(&times(&out[i].0[c], &PLAIN[0]), 1);
        }
    }
}

/// The sums over up to 39 entries at one root, for each vector of a batch.
#[derive(Clone, Copy, Default)]
#[repr(align(64))]
pub struct Totals([Sums; BATCH]);

impl zeroize::DefaultIsZeroes for Totals {}

impl Totals {
    /// Adds the products on some entries.
    #[inline]
    pub fn add(&mut self, x: &[Pairs], va: &[Paired]) {
        let mut all = self.0;
        for u in 0..va.len() {
            apart();
            for c in 0..BATCH {
                add(&mut all[c], &x[u].0[c], &va[u]);
            }
        }
        self.0 = all;
    }

    /// The scaled residues. The sums start anew.
    #[inline]
    pub fn take(&mut self) -> Batch {
        let mut out = Batch::default();
        for c in 0..BATCH {
            apart();
            out.0[c] = reduced(&self.0[c], &SCALED);
        }
        *self = Totals::default();
        out
    }
}

/// The integer of least size with these scaled residues, modulo Q2.
#[inline]
pub fn joined(y: &Eight) -> I192 {
    let mut s = [[0; 4]; 2];
    for k in 0..8 {
        apart();
        add_times(&mut s, y[k] as u64, &WEIGHTS[k]);
    }
    let wraps = s[0][3].wrapping_add(1 << 57) >> 58;
    add_times(&mut s, wraps, &ALL);
    let s = [s[0][0], s[1][0], s[0][1], s[1][1], s[0][2], s[1][2]];
    let low = (s[0] as u128).wrapping_add((s[1] as u128) << 30).wrapping_add((s[2] as u128) << 60);
    let high = (s[3] as u128).wrapping_add((s[4] as u128) << 30).wrapping_add((s[5] as u128) << 60);
    let high = high.wrapping_add(low >> 90);
    let words = [low as u64, (low >> 64) as u64 & ((1 << 26) - 1) | (high as u64) << 26, (high >> 38) as u64];
    wide::reduce_long(I192(words), (high >> 54) as u64)
}
