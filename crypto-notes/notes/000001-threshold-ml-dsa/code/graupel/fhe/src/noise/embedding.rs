//! The complex embeddings of the main ring, in the order of the slots: X goes to the odd powers of e^(i
//! pi/256), and zeta_r to the powers of e^(2 pi i/r). A real element has conjugate values at conjugate
//! embeddings, so half are kept.
use crate::kernel::{ROW, entry, exponent, power_of_generator, vectorized};
use crate::memory::Buffer;
use crate::plaintext::{DEGREE, ODD, ROWS, row};

/// The kept embeddings, and their rows.
pub const H: usize = DEGREE / 2;
pub const KEPT_ROWS: usize = ROWS / 2;
/// The error of an embedding in single precision over the l1 norm of its input: at most 100 rounded
/// operations on a path, paths of total weight 2^1.5, and twiddles within 2^-23.
const SINGLE_ERROR: f64 = 1.0 / (1u64 << 15) as f64;

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    #[inline(always)]
    pub fn new(re: f64, im: f64) -> Complex {
        Complex { re, im }
    }
    #[inline(always)]
    pub fn mul(self, o: Complex) -> Complex {
        Complex::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    }
    #[inline(always)]
    pub fn add(self, o: Complex) -> Complex {
        Complex::new(self.re + o.re, self.im + o.im)
    }
    #[inline(always)]
    pub fn sub(self, o: Complex) -> Complex {
        Complex::new(self.re - o.re, self.im - o.im)
    }
    #[inline(always)]
    pub fn abs(self) -> f64 {
        (self.re * self.re + self.im * self.im).sqrt()
    }
    #[inline(always)]
    pub fn conj(self) -> Complex {
        Complex::new(self.re, -self.im)
    }
    #[inline(always)]
    pub fn scale(self, k: f64) -> Complex {
        Complex::new(self.re * k, self.im * k)
    }
    #[inline(always)]
    pub fn l1(self) -> f64 {
        self.re.abs() + self.im.abs()
    }

    /// e^(2 pi i k/m) within two units in the last place. It calls no function of the system's library, so
    /// that each platform gets the same bits.
    pub fn root(k: usize, m: usize) -> Complex {
        let octant = 8 * (k % m) / m;
        let rest = 8 * (k % m) - octant * m;
        let x =
            std::f64::consts::FRAC_PI_4 * ((if octant % 2 == 1 { m - rest } else { rest }) as f64 / m as f64);
        let (mut c, mut s) = (0.0f64, 0.0f64);
        for n in (0..12).rev() {
            c = 1.0 - x * x * c / ((2 * n + 1) as f64 * (2 * n + 2) as f64);
            s = 1.0 - x * x * s / ((2 * n + 2) as f64 * (2 * n + 3) as f64);
        }
        let s = x * s;
        let (re, im) = [(c, s), (s, c), (-s, c), (-c, s), (-c, -s), (-s, -c), (s, -c), (c, -s)][octant];
        Complex::new(re, im)
    }
}

/// The index of the conjugate embedding.
pub fn conjugate(j: usize) -> usize {
    let at = j / ROW;
    row(at / 60 + 2, at / 10 + 3, at + 5) * ROW + entry(512 - exponent(j % ROW))
}

/// Values with the error bound that holds at each of them.
pub type Embedded = (Vec<Complex>, f64);

/// Kept embeddings in single precision, with their error bound.
pub struct Single {
    parts: [Buffer<f32>; 2],
    pub err: f64,
}

impl Single {
    /// These values, with no error.
    #[cfg(test)]
    pub fn exact(values: &[Complex]) -> Self {
        let mut parts = [Buffer::new(), Buffer::new()];
        values.iter().enumerate().for_each(|(j, x)| (parts[0][j], parts[1][j]) = (x.re as f32, x.im as f32));
        Self { parts, err: 0.0 }
    }

    /// The real parts and the imaginary parts of count values from index j on.
    #[inline(always)]
    pub fn at(&self, j: usize, count: usize) -> [&[f32]; 2] {
        [&self.parts[0][j..j + count], &self.parts[1][j..j + count]]
    }
}

pub struct Embedding {
    /// The matrix of each odd axis, and the powers of e^(i pi/256).
    odd: [Vec<Complex>; 3],
    roots: Vec<Complex>,
}

/// The transform of a real vector in one precision. product(a, b, c) is a b + c, fused or not.
macro_rules! transform {
    ($name:ident, $axis:ident, $product:ident, $t:ty, |$a:ident, $b:ident, $c:ident| $body:expr) => {
        #[inline(always)]
        fn $product($a: $t, $b: $t, $c: $t) -> $t {
            $body
        }

        /// One odd axis of length 2D on rows a stride apart. The roots b and b + D are conjugate.
        #[inline(always)]
        fn $axis<const D: usize>(re: &mut [[$t; ROW]], im: &mut [[$t; ROW]], m: &[Complex], stride: usize) {
            const B: usize = 64;
            for base in (0..KEPT_ROWS).filter(|x| x / stride % (2 * D) == 0) {
                for k0 in (0..ROW).step_by(B) {
                    let mut v = [[[0.0; B]; 4]; D];
                    for b in 0..D {
                        let (p, q) = (base + b * stride, base + (b + D) * stride);
                        for k in 0..B {
                            let (x, y) = ((re[p][k0 + k], im[p][k0 + k]), (re[q][k0 + k], im[q][k0 + k]));
                            (v[b][0][k], v[b][1][k]) = (x.0 + y.0, x.1 + y.1);
                            (v[b][2][k], v[b][3][k]) = (x.0 - y.0, x.1 - y.1);
                        }
                    }
                    for a in 0..D {
                        let mut o = [[0.0; B]; 4];
                        for b in 0..D {
                            let w = [m[a * 2 * D + b].re as $t, m[a * 2 * D + b].im as $t];
                            for i in 0..4 {
                                for k in 0..B {
                                    o[i][k] = $product(v[b][i][k], w[i / 2], o[i][k]);
                                }
                            }
                        }
                        let (p, q) = (base + a * stride, base + (a + D) * stride);
                        for k in 0..B {
                            (re[p][k0 + k], im[p][k0 + k]) = (o[0][k] - o[3][k], o[1][k] + o[2][k]);
                        }
                        for k in 0..B {
                            (re[q][k0 + k], im[q][k0 + k]) = (o[0][k] + o[3][k], o[1][k] - o[2][k]);
                        }
                    }
                }
            }
        }

        impl Embedding {
            /// The real parts and the imaginary parts at the kept embeddings, in the first H places of two
            /// buffers.
            fn $name(&self, x: &[$t]) -> [Buffer<$t>; 2] {
                /// The rows whose transform in X runs side by side.
                const LANES: usize = 8;
                let (x, mut out) = (x.as_chunks::<ROW>().0, [Buffer::<$t>::new(), Buffer::<$t>::new()]);
                let [re, im] = out.each_mut().map(|part| part[..H].as_chunks_mut::<ROW>().0);
                assert_eq!(x.len(), ROWS);
                vectorized(
                    #[inline(always)]
                    || {
                        // The axis of zeta_5 takes real values, and two of its four outputs are kept.
                        for at in 0..KEPT_ROWS {
                            let (c0, c1, r) =
                                (self.odd[0][at / 60 * 4], self.odd[0][at / 60 * 4 + 1], at % 60);
                            let (v0, v1, v2, v3) = (&x[r], &x[60 + r], &x[120 + r], &x[180 + r]);
                            for k in 0..ROW {
                                re[at][k] =
                                    $product(v0[k] + v2[k], c0.re as $t, (v1[k] + v3[k]) * c1.re as $t);
                            }
                            for k in 0..ROW {
                                im[at][k] =
                                    $product(v0[k] - v2[k], c0.im as $t, (v1[k] - v3[k]) * c1.im as $t);
                            }
                        }
                        $axis::<3>(re, im, &self.odd[1], 10);
                        $axis::<5>(re, im, &self.odd[2], 1);
                        let (mut tr, mut ti) = ([[0.0; LANES]; ROW], [[0.0; LANES]; ROW]);
                        for (re, im) in
                            re.as_chunks_mut::<LANES>().0.iter_mut().zip(im.as_chunks_mut::<LANES>().0)
                        {
                            for k in 0..ROW {
                                let (c, s) = (self.roots[k].re as $t, self.roots[k].im as $t);
                                for r in 0..LANES {
                                    let (a, b) = (re[r][k], im[r][k]);
                                    (tr[k][r], ti[k][r]) = ($product(a, c, -(b * s)), $product(a, s, b * c));
                                }
                            }
                            for stage in 0..8 {
                                let len = 128 >> stage;
                                for pair in 0..ROW / 2 {
                                    let (low, t) = (pair / len * 2 * len + pair % len, pair % len);
                                    let (w, high) = (self.roots[t * (ROW / len)], low + len);
                                    let (c, s) = (w.re as $t, w.im as $t);
                                    let (ar, ai, cr, ci) = (tr[low], ti[low], tr[high], ti[high]);
                                    for r in 0..LANES {
                                        let (p, q) = (ar[r] - cr[r], ai[r] - ci[r]);
                                        (tr[low][r], ti[low][r]) = (ar[r] + cr[r], ai[r] + ci[r]);
                                        (tr[high][r], ti[high][r]) =
                                            ($product(p, c, -(q * s)), $product(p, s, q * c));
                                    }
                                }
                            }
                            for k in 0..ROW {
                                for r in 0..LANES {
                                    (re[r][k], im[r][k]) = (tr[k][r], ti[k][r]);
                                }
                            }
                        }
                    },
                );
                out
            }
        }
    };
}
transform!(double, axis_double, product_double, f64, |a, b, c| a * b + c);
transform!(single, axis_single, product_single, f32, |a, b, c| a.mul_add(b, c));

impl Embedding {
    pub fn new() -> Self {
        let entry = |r: usize, k: usize| Complex::root(power_of_generator(r, k / (r - 1) + k % (r - 1)), r);
        let matrix = |r: usize| (0..(r - 1) * (r - 1)).map(|k| entry(r, k)).collect();
        Self { odd: ODD.map(|(r, _)| matrix(r)), roots: (0..ROW).map(|k| Complex::root(k, 512)).collect() }
    }

    /// The kept embeddings of a public real vector of coefficients. Each errs by at most 2^-44 times the l1 norm
    /// of x.
    pub fn embed(&self, x: &[f64]) -> Embedded {
        let [re, im] = self.double(x);
        let values = re.iter().zip(im.iter()).map(|(&re, &im)| Complex::new(re, im)).collect();
        (values, x.iter().map(|v| v.abs()).sum::<f64>() * (1.0 / (1u64 << 44) as f64))
    }

    /// The same for public integers.
    pub fn embed_int(&self, x: &[i64]) -> Embedded {
        self.embed(&Vec::from_iter(x.iter().map(|&v| v as f64)))
    }

    /// The same in single precision, for public fractions of size at most 1/2.
    pub fn embed_fractions(&self, x: &[f32]) -> Single {
        Single { parts: self.single(x), err: DEGREE as f64 / 2.0 * SINGLE_ERROR }
    }

    /// The embeddings of a real polynomial in X.
    pub fn embed_x(&self, x: &[f64]) -> Embedded {
        let mut y = Vec::from_iter(x.iter().zip(&self.roots).map(|(&v, w)| Complex::new(v, 0.0).mul(*w)));
        for len in (0..8).rev().map(|s| 1 << s) {
            for block in y.chunks_mut(2 * len) {
                let (low, high) = block.split_at_mut(len);
                for (t, (u, v)) in low.iter_mut().zip(high).enumerate() {
                    (*u, *v) = (u.add(*v), u.sub(*v).mul(self.roots[t * (ROW / len)]));
                }
            }
        }
        (y, x.iter().map(|v| v.abs()).sum::<f64>() / (1u64 << 44) as f64)
    }
}
