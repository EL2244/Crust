//! The padding code of A.6: Unc, Lift and the inverse of Unc. No branch, index or division depends on data.
//!
//! Lifting compressed coefficients to random preimages and packing them is the idea of Kemeleon
//! (Günther, Stebila and Veitch, ePrint 2024/1086). `shared/uniform-ciphertext` has the same code in C and Python.
use crate::mlkem::Inner;

pub const LEN: usize = 1688;
/// beta (128 bytes), then tau (56 bytes)
pub type Coins = [u8; 184];
type State = [u64; 4];

/// A triple (l, v, z). States stay below 2^246.
#[derive(Clone, PartialEq, Debug)]
pub struct Word { pub l: [u16; 1024], pub v: [u8; 256], pub z: State }

const Q: u64 = 3329;
const M: u64 = Q * Q * Q * Q * Q;
/// The low word of floor((2^128 - 1) / d), for d with its top bit set.
pub(crate) const fn reciprocal(d: u64) -> u64 { (u128::MAX / d as u128) as u64 }
const RM: u64 = reciprocal(M << 5);
const R104: u64 = reciprocal(104 << 57);
const R105: u64 = reciprocal(105 << 57);

/// All ones if a < b.
#[inline(always)] fn below(a: u64, b: u64) -> u64 { ((a as u128).wrapping_sub(b as u128) >> 64) as u64 }
#[inline(always)] fn is_zero(v: u64) -> u64 { v.wrapping_sub(1) >> 63 }
/// (hi, lo) / d for hi < d, by the reciprocal r (Möller and Granlund, 2011). The remainder replaces hi.
#[inline(always)]
pub(crate) fn div21(hi: &mut u64, lo: u64, d: u64, r: u64) -> u64 {
    let p = (r as u128 * *hi as u128).wrapping_add((*hi as u128) << 64 | lo as u128);
    let mut q = ((p >> 64) as u64).wrapping_add(1);
    let mut m = lo.wrapping_sub(q.wrapping_mul(d));
    let k = below(p as u64, m);
    q = q.wrapping_add(k);
    m = m.wrapping_add(k & d);
    let k = !below(m, d);
    *hi = m.wrapping_sub(k & d);
    q.wrapping_sub(k)
}
/// The quotient and remainder of (2^57 z + t) / d, for t < 2^57.
#[inline(always)]
fn div57(z: &State, t: u64, d: u64, r: u64) -> (State, u64) {
    let mut h = z[3] >> 7;
    let a3 = div21(&mut h, z[3] << 57 | z[2] >> 7, d, r);
    let a2 = div21(&mut h, z[2] << 57 | z[1] >> 7, d, r);
    let a1 = div21(&mut h, z[1] << 57 | z[0] >> 7, d, r);
    let a0 = div21(&mut h, z[0] << 57 | t, d, r);
    ([a0, a1, a2, a3], h)
}
/// a m + c, in four words and a fifth.
#[inline(always)]
pub(crate) fn mul_add(a: &State, m: u64, mut c: u64) -> (State, u64) {
    let o = a.map(|x| { let p = x as u128 * m as u128 + c as u128; c = (p >> 64) as u64; p as u64 });
    (o, c)
}
/// x / q for x < 2^59.
#[inline(always)] pub(crate) fn div_q(x: u64) -> u64 { (x as u128 * ((1u128 << 75) / Q as u128 + 1) >> 75) as u64 }
/// The v with s(v) <= y < s(v) + f(v).
#[inline(always)] pub(crate) fn interval(y: u64) -> u64 { (y + is_zero(y) - 1) * 5042 >> 19 }
/// The least preimage of u under Cp.
#[inline(always)] pub fn lo(u: u16) -> u16 { ((2 * Q as u32 * u as u32 + 4095).wrapping_sub(Q as u32) >> 12) as u16 }
#[inline(always)] pub fn cp(l: u16) -> u16 { crate::mlkem::compress::<11>(l) }
#[inline(always)]
fn bound_step(b: &State, v: u64) -> State { mul_add(&div57(b, 0, M << 5, RM).0, 104 + is_zero(v), 0).0 }
const FIRST_BOUND: State = [0, 0, 0, 1];

/// Unc, together with Lift's bound B for the v that it decodes.
pub fn unc(x: &[u8]) -> (Word, State) { run::<true>(x) }
/// Unc alone.
pub fn decode(x: &[u8]) -> Word { run::<false>(x).0 }
fn run<const BOUND: bool>(x: &[u8]) -> (Word, State) {
    assert_eq!(x.len(), LEN);
    let mut padded = [0; LEN + 8];
    padded[..LEN].copy_from_slice(x);
    let word = |p: usize| u64::from_le_bytes(padded[p..p + 8].try_into().unwrap());
    let (mut z, mut b) = ([word(0), word(8), word(16), 0], FIRST_BOUND);
    let (mut l, mut vs) = ([0; 1024], [0; 256]);
    for i in 0..256 {
        let t = word(24 + 13 * i / 2) >> (4 * (i % 2)) & ((1 << 52) - 1);
        let (a, e) = div57(&z, t << 5, M << 5, RM);
        let e = e >> 5;
        let mut n = div_q(e);
        let y = e - n * Q;
        for j in 0..4 { let e = n; n = div_q(e); l[4 * i + j] = (e - n * Q) as u16; }
        let v = interval(y);
        let o = is_zero(v);
        vs[i] = v as u8;
        z = mul_add(&a, 104 + o, y - (104 * v + 1 - o)).0;
        if BOUND { b = bound_step(&b, v) }
    }
    (Word { l, v: vs, z }, b)
}
impl Word {
    /// The ciphertext (Cp(l), v).
    pub fn inner(&self) -> Inner { Inner { u: self.l.map(cp), v: self.v } }
    /// Equality, reading everything.
    pub fn same(&self, b: &Word) -> bool {
        let l = self.l.iter().zip(&b.l).fold(0, |t, (x, y)| t | x ^ y);
        let v = self.v.iter().zip(&b.v).fold(0, |t, (x, y)| t | x ^ y);
        self.z.iter().zip(&b.z).fold(l as u64 | v as u64, |t, (x, y)| t | x ^ y) == 0
    }
}
pub fn bound(v: &[u8; 256]) -> State { v.iter().fold(FIRST_BOUND, |b, v| bound_step(&b, *v as u64)) }
/// Lift, given the bound for ct's v.
pub fn lift_at(ct: &Inner, coins: &Coins, b: &State) -> Word {
    let mut l = [0; 1024];
    for i in 0..1024 {
        let least = lo(ct.u[i]);
        l[i] = least + ((lo(ct.u[i] + 1) - least - 1) & (coins[i / 8] >> (i % 8)) as u16 & 1);
    }
    let mut p = [0u64; 11];
    for i in 0..7 {
        let (t, mut c) = (u64::from_le_bytes(coins[128 + 8 * i..136 + 8 * i].try_into().unwrap()), 0);
        for j in 0..4 {
            let s = t as u128 * b[j] as u128 + p[i + j] as u128 + c as u128;
            (p[i + j], c) = (s as u64, (s >> 64) as u64);
        }
        p[i + 4] = c;
    }
    Word { l, v: ct.v, z: [p[7], p[8], p[9], p[10]] }
}
pub fn lift(ct: &Inner, coins: &Coins) -> Word { lift_at(ct, coins, &bound(&ct.v)) }
/// The preimage under Unc of an output of Lift.
pub fn inverse(w: &Word) -> [u8; LEN] {
    let (mut z, mut t) = (w.z, [0u64; 256]);
    for i in (0..256).rev() {
        let v = w.v[i] as u64;
        let o = is_zero(v);
        let (a, rem) = div57(&z, 0, (104 + o) << 57, R104 ^ (o.wrapping_neg() & (R104 ^ R105)));
        let y = (rem >> 57) + 104 * v + 1 - o;
        let e = (0..4).rev().fold(0, |e, j| (e + w.l[4 * i + j] as u64) * Q);
        let (n, h) = mul_add(&a, M, e + y);
        t[i] = n[0] & ((1 << 52) - 1);
        z = [n[0] >> 52 | n[1] << 12, n[1] >> 52 | n[2] << 12, n[2] >> 52 | n[3] << 12, n[3] >> 52 | h << 12];
    }
    let mut x = [0; LEN];
    for i in 0..3 { x[8 * i..8 * i + 8].copy_from_slice(&z[i].to_le_bytes()); }
    for (pair, out) in t.chunks_exact(2).zip(x[24..].chunks_exact_mut(13)) {
        out.copy_from_slice(&(pair[0] as u128 | (pair[1] as u128) << 52).to_le_bytes()[..13]);
    }
    x
}
