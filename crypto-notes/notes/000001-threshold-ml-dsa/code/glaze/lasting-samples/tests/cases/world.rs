//! A block with one called attempt and a true score, on four kinds of row.
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze::params::{P, UNITS_PER_LN2};
use glaze::rotation::Rotation;
use glaze_lasting_samples::relation::values::{self, Witness};
use glaze_lasting_samples::relation::{Block, Numbers, Pre, Statement, lab};
use glaze_proof::Fp;
use std::f64::consts::LN_2;

pub const CUT: i64 = 1 << 20;

pub struct World {
    pub context: [u8; 70],
    pub binding: [u8; 64],
    pub attempt: u64,
    pub numbers: Numbers,
    pub c: [i64; 256],
    pub rotation: Vec<i16>,
    pub shifts: [u8; 2],
    pub lambda: [Fp; 4],
    pub score: Fp,
    pub link: [Fp; 4],
    pub seed: [u8; 32],
    pub kappa: [i32; 128],
    pub pre: Pre,
    pub radius: i64,
    /// The integer vector k, and the gap between the true and the proved score in units.
    pub k: Vec<i64>,
    pub gap: i64,
}

pub fn f(x: i64) -> Fp {
    Fp::from_i64(x)
}

fn normal(d: &mut Draw) -> f64 {
    glaze::normal::standard(d) as f64 / 2f64.powi(80)
}

/// The numbers of a row with this B, widening and slack in nats, and the scale.
fn numbers(tau: usize, big_b: f64, m1: i64, slack: f64) -> (Numbers, f64) {
    let unit = LN_2 / UNITS_PER_LN2 as f64;
    let m0 = (401.7 * big_b).ceil() as i64;
    let scale = 6.0 * 2f64.powi(21) / (m0 as f64 * LN_2);
    let b = (scale * big_b) as i64;
    let t = 2f64.powi(21) * unit * m1 as f64;
    let constant = 128.5 * t.ln_1p() - (b as f64 / scale).powi(2) / (2.0 * (1.0 + t));
    let (constant, slack) = ((constant / unit).round() as i64, (slack / unit) as i64);
    (Numbers { m0, m1, b, constant, slack, tau: tau as i64 }, scale)
}

const ROWS: [(usize, f64, i64, f64); 4] =
    [(60, 0.0745, 170, 0.0022), (49, 0.1469, 320, 0.0042), (60, 0.039, 0, 0.0014), (49, 0.0905, 300, 0.0027)];

pub fn world(n: u64) -> World {
    let (tau, big_b, m1, slack) = ROWS[n as usize % 4];
    let (numbers, scale) = numbers(tau, big_b, m1, slack);
    let mut d = Draw::new("glaze-samples/test", &[&n.to_le_bytes()]);
    let mut c = [0i64; 256];
    while c.iter().filter(|&&x| x != 0).count() < tau {
        c[d.below(256) as usize] = 1 - 2 * d.below(2) as i64;
    }
    let mut kappa = [0i32; 128];
    kappa[0] = (numbers.b as f64 * 0.8 / (tau as f64).sqrt()) as i32;
    let mut whole = [kappa[0] as i64; 256];
    for t in 1..128 {
        kappa[t] = (normal(&mut d) * kappa[0] as f64 / 100.0).round() as i32;
        (whole[t], whole[256 - t]) = (kappa[t] as i64, -kappa[t] as i64);
    }
    whole[128] = 0;
    let (kc, pad) = glaze::score::pad(&whole, &c, numbers.b).expect("a pad");
    let turn = Rotation::expand(&d.key(), 0, 0);
    let rotation: Vec<i16> = turn.rounded().iter().map(|&x| (x + d.below(2) as i16) >> 1).collect();
    let mut fixed = latent::fix(&mut d);
    let shifts = [d.below(32) as u8, d.below(32) as u8];
    if n % 3 == 1 {
        fixed.j = (63 - shifts[0] as usize) % 32;
    }
    let l =
        latent::draw(&mut d, &fixed, &Toss { shift: shifts[0] as usize, shift2: shifts[1] as usize }, &turn);
    let (rho, g) = (l.rho as f64 / 2f64.powi(64), |i: usize| l.g[i] as f64 / 2f64.powi(80));
    let room = (numbers.b * numbers.b - kc.iter().map(|x| x * x).sum::<i64>()) as f64;
    let inner = (0..256).map(|i| kc[i] as f64 * g(i)).sum::<f64>() + room.sqrt() * g(256);
    let unit = LN_2 / UNITS_PER_LN2 as f64;
    let theta =
        -inner / scale / unit - 2f64.powi(20) * m1 as f64 * rho * rho + normal(&mut d) / 16384.0 / unit;
    let theta = theta.round() as i64 + numbers.constant;
    let mut fp = || Fp::new(d.below(P));
    let (e, mu, lambda) = (fp(), [fp(), fp(), fp(), fp()], [fp(), fp(), fp(), fp()]);
    let link = std::array::from_fn(|j| mu[j] + lambda[j] * e);
    let attempt = 40 + n;
    let pre =
        Pre { a: std::array::from_fn(|i| fixed.a[i] as i32), j: [fixed.j as u8, fixed.j2 as u8], e, mu };
    let radius = ((l.rho + (1 << 53)) >> 54) as i64;
    let mut k = kc.to_vec();
    k.push(pad);
    let mut w = World {
        context: [n as u8; 70],
        binding: [n as u8 ^ 9; 64],
        attempt,
        numbers,
        c,
        rotation,
        shifts,
        lambda,
        score: e + f(theta),
        link,
        seed: d.key(),
        kappa,
        pre,
        radius,
        k,
        gap: 0,
    };
    let n1 = (w.inner(&fixed.a) + CUT / 2).div_euclid(CUT);
    w.gap = theta - numbers.constant + numbers.m0 * radius * n1 + m1 * radius * radius;
    w
}

impl World {
    pub fn statement(&self) -> Statement {
        Statement {
            context: self.context,
            binding: self.binding,
            attempt: self.attempt,
            numbers: self.numbers,
            c: self.c,
            rotation: self.rotation.clone(),
            toss: self.binding,
            shifts: self.shifts,
            lambda: self.lambda,
            score: self.score,
            link: self.link,
        }
    }

    pub fn block(&self) -> Block {
        Block { context: self.context, seed: self.seed, kappa: self.kappa }
    }

    /// <k, O a>.
    pub fn inner(&self, a: &[i64]) -> i64 {
        let row = |t: usize| (0..257).map(|i| self.rotation[257 * t + i] as i64 * a[i]).sum::<i64>();
        (0..257).map(|t| self.k[t] * row(t)).sum()
    }

    /// The honest witness, and whether it fits.
    pub fn witness(&self) -> (Witness, bool) {
        let st = self.statement();
        let (w, off) = values::witness(&st, &lab::parts(&st), &self.kappa, &self.pre, self.radius);
        (w, off == 0)
    }
}
