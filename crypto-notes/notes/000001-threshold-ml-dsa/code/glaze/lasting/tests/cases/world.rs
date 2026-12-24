//! A block with one called attempt and a true score, and its provers on both layouts.
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze::params::{P, UNITS_PER_LN2};
use glaze::rotation::Rotation;
use glaze_lasting::relation::lab::{self, Cheat};
use glaze_lasting::relation::tossed::{self, Fixed, Positions};
use glaze_lasting::relation::{self, Block, Numbers, Opened, PLAIN, Pre, Statement, TOSSED, at};
use glaze_proof::Fp;
use glaze_proof::hash::Transcript;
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
fn numbers(big_b: f64, m1: i64, slack: f64) -> (Numbers, f64) {
    let unit = LN_2 / UNITS_PER_LN2 as f64;
    let m0 = (401.7 * big_b).ceil() as i64;
    let scale = 6.0 * 2f64.powi(21) / (m0 as f64 * LN_2);
    let b = (scale * big_b) as i64;
    let t = 2f64.powi(21) * unit * m1 as f64;
    let constant = 128.5 * t.ln_1p() - (b as f64 / scale).powi(2) / (2.0 * (1.0 + t));
    let n1 = (b * 25_998_000 + CUT - 1) / CUT;
    let (constant, slack) = ((constant / unit).round() as i64, (slack / unit) as i64);
    (Numbers { m0, m1, b, constant, slack, n1 }, scale)
}

const ROWS: [(usize, f64, i64, f64); 4] =
    [(60, 0.0745, 170, 0.0022), (49, 0.1469, 320, 0.0042), (60, 0.039, 0, 0.0014), (49, 0.0905, 300, 0.0027)];

pub fn world(n: u64) -> World {
    let (tau, big_b, m1, slack) = ROWS[n as usize % 4];
    let (numbers, scale) = numbers(big_b, m1, slack);
    let mut d = Draw::new("glaze-lasting/test", &[&n.to_le_bytes()]);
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
            shifts: self.shifts,
            lambda: self.lambda,
            score: self.score,
            link: self.link,
        }
    }

    pub fn block(&self) -> Block {
        Block { context: self.context, seed: self.seed, kappa: self.kappa }
    }

    /// The transcript of a proof up to the salt, formed from the text.
    pub fn opening(&self, block: &[u8], leaf: &[Fp], salt: &[u8]) -> Transcript {
        let (mut t, n) = (Transcript::new(b"glaze-lasting/proof"), &self.numbers);
        t.absorb(b"context", &self.context);
        t.absorb(b"block", &block[..48]);
        t.absorb(b"binding", &self.binding);
        t.absorb_number(b"attempt", self.attempt);
        t.absorb_fps(b"row", &[n.m0, n.m1, n.b, n.constant, n.slack, n.n1].map(f));
        t.absorb(b"challenge", &self.c.map(|x| x as u8));
        t.absorb(b"rotation", &Vec::from_iter(self.rotation.iter().flat_map(|x| x.to_le_bytes())));
        t.absorb(b"shifts", &self.shifts);
        t.absorb_fps(b"lambda", &self.lambda);
        t.absorb_fps(b"score", &[self.score]);
        t.absorb_fps(b"link", &self.link);
        t.absorb_fps(b"leaf", leaf);
        t.absorb(b"salt", salt);
        t
    }

    /// The transpose of the rotation times k.
    pub fn along(&self) -> Vec<i64> {
        (0..257).map(|i| (0..257).map(|t| self.k[t] * self.rotation[t * 257 + i] as i64).sum()).collect()
    }

    pub fn inner(&self, a: &[i64]) -> i64 {
        self.along().iter().zip(a).map(|(x, y)| x * y).sum()
    }

    pub fn witness(&self) -> Vec<Fp> {
        let (w, holds) = lab::witness_of(&self.statement(), &self.block(), &self.pre, self.radius);
        assert!(holds);
        w
    }

    /// Sets the cut, n1 and the score for the residues of the direction in w, with no slack, and says whether n1
    /// lies in its range.
    pub fn fit(&mut self, w: &mut [Fp]) -> bool {
        let inner = lab::products(&self.statement(), w).centered();
        self.cut(w, inner)
    }

    /// The same for a given inner product.
    pub fn cut(&mut self, w: &mut [Fp], inner: i64) -> bool {
        let n1 = (inner + CUT / 2).div_euclid(CUT);
        w[at::N1] = f(n1);
        lab::put(w, &self.numbers, 7, inner - n1 * CUT + CUT / 2);
        lab::put(w, &self.numbers, 8, self.numbers.slack);
        let n = &self.numbers;
        self.score = self.pre.e + f(n.constant) - w[at::RADIUS] * (f(n.m0) * f(n1) + f(n.m1) * w[at::RADIUS]);
        lab::put(w, &self.numbers, 6, n1 + self.numbers.n1)
    }

    pub fn gamma(&self, n: u8) -> Vec<Vec<Fp>> {
        tossed::coefficients(&[n; 64], &self.context)
    }

    /// Whether the plain verifier takes the cheater's proof for the digests that the cheater listed. The
    /// block holds the kappa of this world, changed only by the cheat's mask. Held entries of w are not read.
    pub fn passes_plain(&self, w: &[Fp], cheat: &Cheat) -> bool {
        let (listed, proof) = lab::prove(&PLAIN, &self.statement(), &self.block(), w, cheat);
        let seen = if cheat.lucky.is_some() || cheat.untested {
            lab::verify(&PLAIN, &self.statement(), &proof, cheat)
        } else {
            relation::verify(&self.statement(), &proof)
        };
        seen == Some(listed)
    }

    /// The same in two parts.
    pub fn passes_tossed(&self, w: &[Fp], cheat: &Cheat) -> bool {
        let (st, gamma) = (self.statement(), self.gamma(0));
        let (root, listed, fixed) = tossed::lab::fix(&st, &self.block(), &gamma, w, cheat);
        let string = fixed.string;
        let proof = fixed.open(&places(0));
        tossed::verify(&st, &root, &gamma, &places(0), &proof) == Some((listed, string))
    }

    /// Both verdicts.
    pub fn passes(&self, w: &[Fp], cheat: &Cheat) -> [bool; 2] {
        [self.passes_plain(w, cheat), self.passes_tossed(w, cheat)]
    }

    pub fn honest(&self) -> (Opened, Vec<u8>) {
        let (block, cap) = relation::commit(&self.block());
        let leaf = relation::leaves(&PLAIN, &self.block(), self.attempt, std::slice::from_ref(&self.pre))[0];
        let proof = relation::prove(&self.statement(), &self.block(), &cap, &self.pre, self.radius, &[7; 32]);
        (Opened { block, leaf }, proof.expect("a proof"))
    }

    /// The root, what List binds, and the first part.
    pub fn honest_tossed(&self) -> ([u8; 64], Opened, Fixed) {
        let (root, cap) = tossed::root(&self.block());
        let block = tossed::digest(&self.block(), &root, &self.gamma(0));
        let leaf = relation::leaves(&TOSSED, &self.block(), self.attempt, std::slice::from_ref(&self.pre))[0];
        let (st, gamma) = (self.statement(), self.gamma(0));
        let fixed = tossed::fix(&st, &self.block(), &cap, &gamma, &self.pre, self.radius, &[7; 32]);
        (root, Opened { block, leaf }, fixed.expect("a first part"))
    }
}

pub fn places(n: u8) -> Positions {
    tossed::positions(&[n; 64], 0, &[1; 64], &[2; 32], 0).expect("eleven words")
}
