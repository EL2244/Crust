//! Arithmetic modulo q = 2^23 - 2^13 + 1 and modulo the second prime 2^23 - 2^17 + 1, in Montgomery form with
//! R = 2^32. A value stands for its class, and the docs state the bounds that it keeps.
/// The modulus of ML-DSA.
pub const Q: u32 = 8_380_417;
/// -1/q modulo 2^32.
pub(crate) const QN: u32 = 4_236_238_847;
/// R modulo q.
pub(crate) const R1: u32 = 4_193_792;
/// R^2 modulo q.
pub(crate) const R2: u32 = (R1 as u64 * R1 as u64 % Q as u64) as u32;
/// The generator whose powers name the points of the table modulo q. The second prime takes 5.
pub(crate) const GEN: u32 = 10;
/// Positions of a coset.
pub(crate) const SUB: usize = 8192;
pub(crate) const SUB_LOG: usize = 13;

/// t / R modulo q, below t / 2^32 + q, for t below 2^63.
#[inline(always)]
pub(crate) const fn redc(t: u64) -> u32 {
    let m = (t as u32).wrapping_mul(QN);
    ((t + m as u64 * Q as u64) >> 32) as u32
}
/// a b / R modulo q, for a b below 2^63. It is below 2 q if b is below q, or if both are below 2 q.
#[inline(always)]
pub(crate) const fn mont(a: u32, b: u32) -> u32 {
    redc(a as u64 * b as u64)
}
/// A value below 2 q for any x: with x = h 2^23 + l it is l + 8,191 h, at most 12,574,208.
#[inline(always)]
pub(crate) const fn lower(x: u32) -> u32 {
    let h = x >> 23;
    (x & 0x7f_ffff) + (h << 13) - h
}
/// The least value of x, for x below 2 q.
#[inline(always)]
pub(crate) const fn canon(x: u32) -> u32 {
    if x >= Q { x - Q } else { x }
}
/// a^e modulo q.
pub(crate) const fn powq(a: u32, mut e: u64) -> u32 {
    let (mut r, mut b) = (1u64, a as u64 % Q as u64);
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % Q as u64
        }
        b = b * b % Q as u64;
        e >>= 1;
    }
    r as u32
}
/// x R modulo q.
pub(crate) const fn to_mont(x: u32) -> u32 {
    canon(mont(x, R2))
}
/// The low bits of x in reverse order.
#[inline(always)]
pub(crate) const fn brv(x: usize, bits: usize) -> usize {
    if bits == 0 { 0 } else { x.reverse_bits() >> (usize::BITS as usize - bits) }
}
/// A root of unity of order 2^13.
pub(crate) const W: u32 = powq(GEN, 1023);

/// The layers of the transform before its values are lowered. The input is below 2 q and each layer doubles
/// the bound, so it reaches 512 q < 2^32 after eight layers.
pub(crate) const LAZY: usize = 8;
/// The bound after s layers.
pub(crate) const fn bound(s: usize) -> u64 {
    (2 * Q as u64) << s
}
const _: () = assert!(bound(LAZY) < 1 << 32 && 2 * bound(LAZY - 1) <= 1 << 32 && 2 * bound(LAZY) > 1 << 32);
const _: () = assert!(2 * bound(SUB_LOG - LAZY - 1) <= 1 << 32 && bound(SUB_LOG - LAZY) < 1 << 32);
const _: () = assert!((Q as u64 * QN as u64) % (1 << 32) == (1 << 32) - 1);

/// The second prime.
pub const P2: u32 = 8_257_537;
/// The constants and steps for either prime. Each bound in multiples of q holds in multiples of the smaller
/// prime. Only the lowering differs.
#[derive(Clone, Copy)]
pub(crate) struct Md {
    pub(crate) m: u32,
    pub(crate) qn: u32,
    pub(crate) r1: u32,
    pub(crate) r2: u32,
    pub(crate) generator: u32,
}
impl Md {
    pub(crate) const fn of(m: u32) -> Self {
        assert!(m == Q || m == P2);
        // m is 1 modulo 2^13, so it is its own inverse there, and two steps of Newton reach 2^52.
        let x = m.wrapping_mul(2u32.wrapping_sub(m.wrapping_mul(m)));
        let x = x.wrapping_mul(2u32.wrapping_sub(m.wrapping_mul(x)));
        let r1 = ((1u64 << 32) % m as u64) as u32;
        Self {
            m,
            qn: x.wrapping_neg(),
            r1,
            r2: (r1 as u64 * r1 as u64 % m as u64) as u32,
            generator: if m == Q { GEN } else { 5 },
        }
    }
    #[inline(always)]
    pub(crate) const fn redc(self, t: u64) -> u32 {
        let k = (t as u32).wrapping_mul(self.qn);
        ((t + k as u64 * self.m as u64) >> 32) as u32
    }
    #[inline(always)]
    pub(crate) const fn mont(self, a: u32, b: u32) -> u32 {
        self.redc(a as u64 * b as u64)
    }
    /// A value below 2 m for any x. The second prime takes two steps, which end at 9,437,175 or less.
    #[inline(always)]
    pub(crate) const fn lower(self, x: u32) -> u32 {
        if self.m == Q {
            return lower(x);
        }
        let h = x >> 23;
        let x = (x & 0x7f_ffff) + (h << 17) - h;
        let h = x >> 23;
        (x & 0x7f_ffff) + (h << 17) - h
    }
    #[inline(always)]
    pub(crate) const fn canon(self, x: u32) -> u32 {
        if x >= self.m { x - self.m } else { x }
    }
    pub(crate) const fn pow(self, a: u32, mut e: u64) -> u32 {
        let m = self.m as u64;
        let (mut r, mut b) = (1u64, a as u64 % m);
        while e > 0 {
            if e & 1 == 1 {
                r = r * b % m
            }
            b = b * b % m;
            e >>= 1;
        }
        r as u32
    }
    pub(crate) const fn to_mont(self, x: u32) -> u32 {
        self.canon(self.mont(x, self.r2))
    }
    /// The root of unity of order 2^13.
    pub(crate) const fn root(self) -> u32 {
        self.pow(self.generator, (self.m as u64 - 1) >> SUB_LOG)
    }
    pub(crate) const fn bound(self, s: usize) -> u64 {
        (2 * self.m as u64) << s
    }
}
const _: () = {
    let (q, p) = (Md::of(Q), Md::of(P2));
    assert!(q.qn == QN && q.r1 == R1 && q.r2 == R2 && q.root() == W);
    assert!((P2 as u64 * p.qn as u64) % (1 << 32) == (1 << 32) - 1 && P2 < Q);
    assert!(p.pow(p.root(), SUB as u64 / 2) == P2 - 1);
};
