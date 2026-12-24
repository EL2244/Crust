// R_q = Z_q[X]/(X^256+1), q = 1 mod 512, slot k holds the value at psi^ex[k], ex[k] = 2 bitrev(k) + 1. Prototype: not
// constant time.
pub const D: usize = 256;
pub type P = [u64; D];
pub struct Rq {
    pub q: u64,
    mu: u128,
    pub pw: Vec<u64>,
    tw: Vec<(u64, u64)>,
    itw: Vec<(u64, u64)>,
    ninv: u64,
    pub ex: [usize; D],
    pub i512: u64,
}
fn pm(mut b: u64, mut e: u64, q: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = (r as u128 * b as u128 % q as u128) as u64
        }
        b = (b as u128 * b as u128 % q as u128) as u64;
        e >>= 1
    }
    r
}
fn prime(n: u64) -> bool {
    let mut d = n - 1;
    let mut s = 0;
    while d & 1 == 0 {
        d >>= 1;
        s += 1
    }
    'o: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = pm(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 0..s - 1 {
            x = (x as u128 * x as u128 % n as u128) as u64;
            if x == n - 1 {
                continue 'o;
            }
        }
        return false;
    }
    true
}
impl Rq {
    pub fn new(lq: f64) -> Rq {
        let mut q = (lq.exp2() as u64 - 1) / 512 * 512 + 1;
        while !prime(q) {
            q -= 512
        }
        let mut g = 2;
        let psi = loop {
            let p = pm(g, (q - 1) / 512, q);
            if pm(p, 256, q) == q - 1 {
                break p;
            }
            g += 1
        };
        let pw: Vec<u64> = (0..512).map(|i| pm(psi, i, q)).collect();
        let sh = |w: u64| (w, (((w as u128) << 64) / q as u128) as u64);
        let br = |i: usize| (i as u8).reverse_bits() as usize;
        let tw = (0..D).map(|i| sh(pw[br(i)])).collect();
        let itw = (0..D).map(|i| sh(pw[(512 - br(i)) % 512])).collect();
        let mut ex = [0; D];
        for k in 0..D {
            ex[k] = 2 * br(k) + 1
        }
        Rq { q, mu: u128::MAX / q as u128, pw, tw, itw, ninv: pm(256, q - 2, q), ex, i512: pm(512, q - 2, q) }
    }
    #[inline]
    pub fn red(&self, x: u128) -> u64 {
        // x < 2^112
        let (xh, xl) = ((x >> 64) as u64, x as u64);
        let (mh, ml) = ((self.mu >> 64) as u64, self.mu as u64);
        let mid = (xh as u128 * ml as u128) + (xl as u128 * mh as u128) + ((xl as u128 * ml as u128) >> 64);
        let t = (xh.wrapping_mul(mh)).wrapping_add((mid >> 64) as u64);
        let mut r = xl.wrapping_sub(t.wrapping_mul(self.q));
        while r >= self.q {
            r -= self.q
        }
        r
    }
    #[inline]
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        self.red(a as u128 * b as u128)
    }
    #[inline]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        let r = a + b;
        if r >= self.q { r - self.q } else { r }
    }
    #[inline]
    pub fn sub(&self, a: u64, b: u64) -> u64 {
        if a >= b { a - b } else { a + self.q - b }
    }
    #[inline]
    fn sm(&self, a: u64, w: (u64, u64)) -> u64 {
        let t = ((a as u128 * w.1 as u128) >> 64) as u64;
        let r = a.wrapping_mul(w.0).wrapping_sub(t.wrapping_mul(self.q));
        if r >= self.q { r - self.q } else { r }
    }
    pub fn inv(&self, a: u64) -> u64 {
        pm(a, self.q - 2, self.q)
    }
    pub fn ntt(&self, a: &mut P) {
        let mut k = 1;
        let mut l = 128;
        while l >= 1 {
            let mut s = 0;
            while s < D {
                let w = self.tw[k];
                k += 1;
                for j in s..s + l {
                    let t = self.sm(a[j + l], w);
                    a[j + l] = self.sub(a[j], t);
                    a[j] = self.add(a[j], t)
                }
                s += 2 * l
            }
            l >>= 1
        }
    }
    pub fn intt(&self, a: &mut P) {
        let mut l = 1;
        while l < D {
            let mut s = 0;
            let mut k = D / (2 * l);
            while s < D {
                let w = self.itw[k];
                k += 1;
                for j in s..s + l {
                    let (x, y) = (a[j], a[j + l]);
                    a[j] = self.add(x, y);
                    a[j + l] = self.sm(self.sub(x, y), w)
                }
                s += 2 * l
            }
            l <<= 1
        }
        for x in a.iter_mut() {
            *x = self.mul(*x, self.ninv)
        }
    }
    pub fn lift(&self, x: i64) -> u64 {
        x.rem_euclid(self.q as i64) as u64
    }
    pub fn cen(&self, x: u64) -> i64 {
        if x > self.q / 2 { x as i64 - self.q as i64 } else { x as i64 }
    }
    pub fn dot(&self, a: &[P], b: &[P]) -> P {
        let mut acc = [0u128; D];
        for (x, y) in a.iter().zip(b) {
            for k in 0..D {
                acc[k] += x[k] as u128 * y[k] as u128
            }
        }
        let mut r = [0; D];
        for k in 0..D {
            r[k] = self.red(acc[k])
        }
        r
    }
    pub fn padd(&self, a: &mut P, b: &P) {
        for k in 0..D {
            a[k] = self.add(a[k], b[k])
        }
    }
    pub fn psub(&self, a: &mut P, b: &P) {
        for k in 0..D {
            a[k] = self.sub(a[k], b[k])
        }
    }
    // cyclic DFT of size 512, out[i] = sum_j a[j] psi^(+-ij)
    pub fn dft(&self, a: &mut [u64; 512], inv: bool) {
        for i in 0..512usize {
            let j = (i as u16).reverse_bits() as usize >> 7;
            if i < j {
                a.swap(i, j)
            }
        }
        let mut l = 1;
        while l < 512 {
            let st = 256 / l;
            for s in (0..512).step_by(2 * l) {
                for j in 0..l {
                    let e = j * st;
                    let w = self.pw[if inv { (512 - e) % 512 } else { e }];
                    let t = self.mul(a[s + j + l], w);
                    a[s + j + l] = self.sub(a[s + j], t);
                    a[s + j] = self.add(a[s + j], t)
                }
            }
            l <<= 1
        }
    }
}
pub struct Xof {
    r: blake3::OutputReader,
    b: [u8; 1024],
    i: usize,
}
impl Xof {
    pub fn new(dom: &str, x: &[&[u8]]) -> Xof {
        let mut h = blake3::Hasher::new_derive_key(dom);
        for p in x {
            h.update(&(p.len() as u64).to_le_bytes());
            h.update(p);
        }
        Xof { r: h.finalize_xof(), b: [0; 1024], i: 1024 }
    }
    #[inline]
    pub fn u64(&mut self) -> u64 {
        if self.i == 1024 {
            self.r.fill(&mut self.b);
            self.i = 0
        }
        let v = u64::from_le_bytes(self.b[self.i..self.i + 8].try_into().unwrap());
        self.i += 8;
        v
    }
    pub fn unif(&mut self, r: &Rq, n: usize) -> Vec<P> {
        let m = r.q.next_power_of_two() - 1;
        (0..n)
            .map(|_| {
                let mut p = [0; D];
                for x in p.iter_mut() {
                    *x = loop {
                        let v = self.u64() & m;
                        if v < r.q {
                            break v;
                        }
                    }
                }
                p
            })
            .collect()
    }
    // rounded normal sampler (Box-Muller); it is not an exact discrete Gaussian
    pub fn gauss(&mut self, r: &Rq, n: usize, s: f64) -> Vec<P> {
        (0..n)
            .map(|_| {
                let mut p = [0; D];
                for i in 0..D / 2 {
                    let a = ((self.u64() >> 11) as f64 + 0.5) / (1u64 << 53) as f64;
                    let b = (self.u64() >> 11) as f64 / (1u64 << 53) as f64;
                    let m = s * (-2.0 * a.ln()).sqrt();
                    let (y, x) = (6.283185307179586 * b).sin_cos();
                    p[2 * i] = r.lift((m * x).round() as i64);
                    p[2 * i + 1] = r.lift((m * y).round() as i64)
                }
                p
            })
            .collect()
    }
}
