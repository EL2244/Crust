//! The prime field GF(2^255 - 19), for the polynomials from which 2-of-3 signers derive their shared randomness. Not constant time.
use crate::hash::Dg;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)] pub struct Fp(pub Dg);
const P: Dg = [!18, !0, !0, !0 >> 1];
fn sub(a: &Dg, b: &Dg) -> (Dg, bool) { let mut o = [0; 4]; let mut c = false; for i in 0..4 { let (x, c1) = a[i].overflowing_sub(b[i]); let (y, c2) = x.overflowing_sub(c as u64); o[i] = y; c = c1 | c2; } (o, c) }
impl Fp { pub const ZERO: Fp = Fp([0; 4]); pub const ONE: Fp = Fp([1, 0, 0, 0]);
    pub fn new(mut a: Dg) -> Fp { loop { let (d, b) = sub(&a, &P); if b { return Fp(a); } a = d; } }
    pub fn int(a: u64) -> Fp { Fp([a, 0, 0, 0]) }
    pub fn inv(self) -> Fp { let mut r = Fp::ONE; let e = sub(&P, &[2, 0, 0, 0]).0; for i in (0..255).rev() { r = r * r; if e[i / 64] >> (i % 64) & 1 == 1 { r = r * self; } } r } }
impl std::ops::Add for Fp { type Output = Fp; fn add(self, b: Fp) -> Fp { let mut o = [0; 4]; let mut c = 0u128; for i in 0..4 { c += self.0[i] as u128 + b.0[i] as u128; o[i] = c as u64; c >>= 64; } Fp::new(o) } }
impl std::ops::Sub for Fp { type Output = Fp; fn sub(self, b: Fp) -> Fp { self + Fp::new(sub(&P, &b.0).0) } }
impl std::ops::Mul for Fp { type Output = Fp; fn mul(self, b: Fp) -> Fp { let mut t = [0u64; 8];
    for i in 0..4 { let mut c = 0u128; for j in 0..4 { c += t[i + j] as u128 + self.0[i] as u128 * b.0[j] as u128; t[i + j] = c as u64; c >>= 64; } t[i + 4] = c as u64; }
    let mut o = [0u64; 4]; let mut c = 0u128; for i in 0..4 { c += t[i] as u128 + 38 * t[i + 4] as u128; o[i] = c as u64; c >>= 64; }
    Fp::new(o) + Fp::int(38 * c as u64) } }
