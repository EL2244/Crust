//! A world for tests and benchmarks: a random statement with an honest witness.

use glaze_proof::hash::Digest;
use glaze_proof::proof::any;
use glaze_proof::relation::{NA, NK, kappa_c};
use glaze_proof::{Fp, Params, Pre, Statement, block_commit, leaf};

/// A small deterministic generator for test data.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo + 1) as u64) as i64
    }
    /// sqrt(-2 ln u) cos(2 pi v) for u and v of 53 bits, with 56 bits after the point.
    pub fn normal(&mut self) -> i128 {
        const ONE: i128 = 1 << 56;
        const LN2: i128 = 49_946_518_145_322_874;
        const PI: i128 = 226_375_608_064_910_089;
        let mul = |a: i128, b: i128| (a * b) >> 56;
        let (u, v) = ((self.next() >> 11).max(1) as i128, (self.next() >> 11) as i128);
        // u = m 2^e with m from 1 to 2, and ln m = 2 atanh((m - 1) / (m + 1)).
        let e = u.ilog2() as i128;
        let t = ((((u << 56) >> e) - ONE) << 56) / (((u << 56) >> e) + ONE);
        let sum = (0..18).rev().fold(0, |s, k| ONE / (2 * k + 1) + mul(s, mul(t, t)));
        let radius = ((2 * ((53 - e) * LN2 - 2 * mul(t, sum))).max(0) << 56).isqrt();
        let a = mul((v << 4) - ONE, PI);
        -mul(radius, (1..18).rev().fold(ONE, |c, k| ONE - mul(c, mul(a, a)) / ((2 * k - 1) * (2 * k))))
    }
    pub fn fp(&mut self) -> Fp {
        Fp::new(self.next())
    }
    pub fn seed(&mut self) -> [u8; 32] {
        let mut s = [0u8; 32];
        for i in 0..4 {
            s[8 * i..8 * i + 8].copy_from_slice(&self.next().to_le_bytes());
        }
        s
    }
}

/// A public input with its honest witness.
pub struct World {
    pub p: Params,
    pub rotation: Vec<i16>,
    pub challenge: [i8; 256],
    pub low: [u32; 63],
    pub high: [u32; 63],
    pub pre: Pre,
    pub radius: u32,
    pub shell: usize,
    pub shifts: [u8; 2],
    pub block_seed: [u8; 32],
    pub context: Vec<u8>,
    pub block: Digest,
    pub opened: Vec<Fp>,
    pub link_challenge: [Fp; 4],
    pub sent: Fp,
    pub links: [Fp; 4],
    pub b_scaled: u64,
    pub half_b2: Fp,
    pub multiplier: u64,
    pub seed: [u8; 32],
    /// The honest slack: the sent score less the proved one, in units.
    pub noise: i64,
}

/// A rounded product of random reflections, scaled by 2^14, row-major.
pub fn rotation(r: &mut Rng, reflections: usize) -> Vec<i16> {
    let n = NA;
    let mut m = vec![0f64; n * n];
    for i in 0..n {
        m[i * n + i] = 1.0;
    }
    for _ in 0..reflections {
        let mut v: Vec<f64> = (0..n).map(|_| r.normal() as f64).collect();
        let norm = v.iter().map(|x| x * x).sum::<f64>().sqrt();
        for x in v.iter_mut() {
            *x /= norm;
        }
        // m = (I - 2 v v^T) m
        for c in 0..n {
            let mut dot = 0.0;
            for i in 0..n {
                dot += v[i] * m[i * n + c];
            }
            for i in 0..n {
                m[i * n + c] -= 2.0 * v[i] * dot;
            }
        }
    }
    m.iter().map(|x| (x * 16384.0).round() as i16).collect()
}

/// A signed permutation scaled by 2^14, with each entry moved by -1, 0 or 1: a rotation from integers alone.
fn plain_rotation(r: &mut Rng) -> Vec<i16> {
    let mut order: Vec<usize> = (0..NA).collect();
    for i in (1..NA).rev() {
        order.swap(i, r.below(i as u64 + 1) as usize);
    }
    let mut m: Vec<i16> = (0..NA * NA).map(|_| r.range(-1, 1) as i16).collect();
    for t in 0..NA {
        m[t * NA + order[t]] += if r.below(2) == 0 { 1 << 14 } else { -(1 << 14) };
    }
    m
}

impl World {
    pub fn new(p: Params, seed: u64) -> World {
        World::draw(p, seed, None, false)
    }

    /// A world whose rotation and direction come from small integers: for test vectors.
    pub fn exact(p: Params, seed: u64) -> World {
        World::draw(p, seed, None, true)
    }

    /// A world whose rotation and challenge come from a public seed, and all else from another.
    pub fn apart(p: Params, public: u64, seed: u64) -> World {
        World::draw(p, public, Some(seed), false)
    }

    fn draw(p: Params, seed: u64, then: Option<u64>, exact: bool) -> World {
        let mut r = Rng(seed);
        let rotation = if exact { plain_rotation(&mut r) } else { rotation(&mut r, 6) };
        let mut challenge = [0i8; 256];
        let mut placed = 0;
        while placed < 49 {
            let i = r.below(256) as usize;
            if challenge[i] == 0 {
                challenge[i] = if r.below(2) == 0 { 1 } else { -1 };
                placed += 1;
            }
        }
        r.0 = then.unwrap_or(r.0);
        let a = loop {
            let g: Vec<i128> = (0..NA)
                .map(|_| if exact { r.range(-1000, 1000) as i128 } else { r.normal() >> 12 })
                .collect();
            // 4096 x over the norm, rounded, from the root of its square times 4.
            let square: i128 = g.iter().map(|x| x * x).sum();
            let a: Vec<i32> = g
                .iter()
                .map(|x| (x.signum() * ((((x * x) << 26) / square).isqrt() + 1) / 2) as i32)
                .collect();
            let n2: i64 = a.iter().map(|&x| x as i64 * x as i64).sum();
            if n2 <= 4101 * 4101 {
                break a;
            }
        };
        let mut kappa = [0i32; NK];
        kappa[0] = r.range(-3000, 3000) as i32;
        for t in 1..NK {
            kappa[t] = r.range(-243, 243) as i32 / 2;
        }
        let kc = kappa_c(&challenge);
        let mut k = [0i64; 257];
        let mut kk: i128 = 0;
        for t in 0..256 {
            for j in 0..NK {
                k[t] += kc[t][j] * kappa[j] as i64;
            }
            kk += (k[t] as i128).pow(2);
        }
        let b_scaled = kk.isqrt() as u64 + 5000;
        assert!(b_scaled < 1 << 16);
        k[256] = ((b_scaled as i128).pow(2) - kk).isqrt() as i64;
        // Quantile points on the scale 2^10, rounded outward for each shell as the core's table does.
        let mut low = [0u32; 63];
        let mut high = [0u32; 63];
        for s in 0..63 {
            let (a, b) = if s < 31 {
                (10_000.0 + 300.3 * s as f64, 10_000.0 + 300.3 * (s + 1) as f64)
            } else {
                let top = 10_000.0 + 300.3 * 31.0;
                (top + 10.7 * (s - 31) as f64, top + 10.7 * (s - 30) as f64)
            };
            low[s] = a.floor() as u32;
            high[s] = b.ceil() as u32;
        }
        let shifts = [r.below(32) as u8, r.below(32) as u8];
        let index = r.below(32) as u8;
        let index_top = r.below(32) as u8;
        let t = (index as usize + shifts[0] as usize) % 32;
        let u = (index_top as usize + shifts[1] as usize) % 32;
        let shell = if t < 31 { t } else { 31 + u };
        let (lo, hi) = (low[shell], high[shell]);
        let radius = lo + r.below((hi - lo + 1) as u64) as u32;
        let e = r.fp();
        let mu = [r.fp(), r.fp(), r.fp(), r.fp()];
        let link_challenge = [r.fp(), r.fp(), r.fp(), r.fp()];
        let mut links = [Fp::ZERO; 4];
        for j in 0..4 {
            links[j] = mu[j] + link_challenge[j] * e;
        }
        let mut ip: i128 = 0;
        for t in 0..257 {
            let mut f = 0i64;
            for i in 0..NA {
                f += rotation[t * NA + i] as i64 * a[i] as i64;
            }
            ip += f as i128 * k[t] as i128;
        }
        let n1 = (ip + 265_720).div_euclid(531_441) as i64;
        let multiplier = 10u64;
        let half_b2 = Fp::new(r.below(1 << 40));
        let noise = r.range(-1_000_000_000, 1_000_000_000);
        let score = -Fp::from_i64(multiplier as i64 * radius as i64 * n1) - half_b2 + Fp::from_i64(noise);
        let sent = score + e;
        let pre = Pre { a: a.try_into().unwrap(), kappa, index, index_top, e, mu };
        let block_seed = r.seed();
        let context = b"party 3, pool 1, block 17".to_vec();
        let commit = if p.known() { block_commit } else { any::block_commit };
        let open = if p.known() { leaf } else { any::leaf };
        let block = commit(&p, &context, &block_seed, &pre.kappa).expect("a block");
        let opened = open(&p, &context, &block_seed, &pre).expect("a leaf");
        let seed = r.seed();
        World {
            p,
            rotation,
            challenge,
            low,
            high,
            pre,
            radius,
            shell,
            shifts,
            block_seed,
            context,
            block,
            opened,
            link_challenge,
            sent,
            links,
            b_scaled,
            half_b2,
            multiplier,
            seed,
            noise,
        }
    }

    pub fn statement(&self) -> Statement<'_> {
        Statement {
            party: b"party 3",
            content: b"content digest",
            attempt: 5,
            challenge: &self.challenge,
            rotation: &self.rotation,
            shifts: self.shifts,
            low: &self.low,
            high: &self.high,
            link_challenge: self.link_challenge,
            sent: self.sent,
            links: self.links,
            b_scaled: self.b_scaled,
            half_b2: self.half_b2,
            multiplier: self.multiplier,
            block_context: &self.context,
            block: &self.block,
            opened: &self.opened,
        }
    }
}
