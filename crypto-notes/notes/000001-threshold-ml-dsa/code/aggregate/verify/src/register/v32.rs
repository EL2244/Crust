//! The operations on lanes of u32 in which the kernels of registration are written, and lanes of plain
//! integers.
use crate::register::fq::Md;
use crate::register::fq::Q;

/// W lanes of u32. Values of a vector type are made only below a function that enables its instructions.
pub(crate) trait V32: Copy {
    const W: usize;
    /// The prime, with its constants.
    const MD: Md = Md::of(Q);
    /// W sums of products, of 64 bits each.
    type Acc: Copy;
    /// W values from `p[at]` on.
    fn load(p: &[u32], at: usize) -> Self;
    /// Writes W values from `p[at]` on.
    fn store(self, p: &mut [u32], at: usize);
    fn splat(x: u32) -> Self;
    /// a + b, which callers keep below 2^32.
    fn add(self, b: Self) -> Self;
    /// a - b, for b at most a.
    fn sub(self, b: Self) -> Self;
    /// The Montgomery product, for a b below 2^63.
    fn mont(self, b: Self) -> Self;
    /// mont where all lanes of b are equal.
    fn mont_s(self, b: Self) -> Self;
    /// A value below twice the prime.
    fn lower(self) -> Self;
    /// The least value, for lanes below twice the prime.
    fn canon(self) -> Self;
    fn acc_zero() -> Self::Acc;
    /// acc + a b where all lanes of b are equal. Callers keep each sum below 2^63.
    fn acc_mac(acc: Self::Acc, a: Self, b: Self) -> Self::Acc;
    /// The reduction of each sum.
    fn acc_redc(acc: Self::Acc) -> Self;
}

/// N lanes of plain integers.
#[derive(Clone, Copy)]
pub(crate) struct Arr<const N: usize, const M: u32 = Q>(pub(crate) [u32; N]);
impl<const N: usize, const M: u32> V32 for Arr<N, M> {
    const W: usize = N;
    const MD: Md = Md::of(M);
    type Acc = [u64; N];
    #[inline(always)]
    fn load(p: &[u32], at: usize) -> Self {
        let mut r = [0; N];
        r.copy_from_slice(&p[at..at + N]);
        Self(r)
    }
    #[inline(always)]
    fn store(self, p: &mut [u32], at: usize) {
        p[at..at + N].copy_from_slice(&self.0)
    }
    #[inline(always)]
    fn splat(x: u32) -> Self {
        Self([x; N])
    }
    #[inline(always)]
    fn add(mut self, b: Self) -> Self {
        for i in 0..N {
            self.0[i] = self.0[i].wrapping_add(b.0[i])
        }
        self
    }
    #[inline(always)]
    fn sub(mut self, b: Self) -> Self {
        for i in 0..N {
            self.0[i] = self.0[i].wrapping_sub(b.0[i])
        }
        self
    }
    #[inline(always)]
    fn mont(mut self, b: Self) -> Self {
        for i in 0..N {
            self.0[i] = Self::MD.mont(self.0[i], b.0[i])
        }
        self
    }
    #[inline(always)]
    fn mont_s(self, b: Self) -> Self {
        self.mont(b)
    }
    #[inline(always)]
    fn lower(mut self) -> Self {
        for i in 0..N {
            self.0[i] = Self::MD.lower(self.0[i])
        }
        self
    }
    #[inline(always)]
    fn canon(mut self) -> Self {
        for i in 0..N {
            self.0[i] = Self::MD.canon(self.0[i])
        }
        self
    }
    #[inline(always)]
    fn acc_zero() -> Self::Acc {
        [0; N]
    }
    #[inline(always)]
    fn acc_mac(mut acc: Self::Acc, a: Self, b: Self) -> Self::Acc {
        for (i, s) in acc.iter_mut().enumerate() {
            *s = s.wrapping_add(a.0[i] as u64 * b.0[i] as u64)
        }
        acc
    }
    #[inline(always)]
    fn acc_redc(acc: Self::Acc) -> Self {
        let mut r = [0; N];
        for i in 0..N {
            r[i] = Self::MD.redc(acc[i])
        }
        Self(r)
    }
}
