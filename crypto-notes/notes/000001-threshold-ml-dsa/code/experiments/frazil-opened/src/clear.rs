//! Values in the clear: interpolation, and the formulas of proofs/frazil.md on opened values.
use frazil::profile::{BOTH, CIRCLE, Form, PLACES, Profile, Row};
use seed_engine::program::members;
use seed_engine::{Set, gr, large};

const Q: f64 = mldsa::Q as f64;

/// x modulo m, in the range around zero.
pub fn centred(x: i128, m: i128) -> i128 {
    (x + m / 2).rem_euclid(m) - m / 2
}

/// The same on reals.
pub fn around(x: f64, m: f64) -> f64 {
    (x + m / 2.0).rem_euclid(m) - m / 2.0
}

/// The integer next to m x / under, a half up.
pub fn scaled(x: u64, m: u64, under: u64) -> u64 {
    ((2 * m as u128 * x as u128 + under as u128) / (2 * under as u128)) as u64
}

fn inverse(x: i128, m: i128) -> i128 {
    let (mut a, mut b) = ((x.rem_euclid(m), 1), (m, 0));
    while b.0 != 0 {
        (a, b) = (b, (a.0 % b.0, a.1 - a.0 / b.0 * b.1));
    }
    a.1.rem_euclid(m)
}

/// The values modulo m at the point -at. The points come by rank in the panel.
pub fn modulo(panel: Set, at: usize, m: u64, points: impl Fn(usize) -> Vec<u64>) -> Vec<u64> {
    let (all, m, mut sum) = (members(panel), m as i128, vec![0; points(0).len()]);
    for (rank, &j) in all.iter().enumerate() {
        let others = || all.iter().filter(move |&&u| u != j).map(|&u| u as i128);
        let below = others().fold(1, |s, u| s * (u - j as i128) % m);
        let weight = others().fold(inverse(below, m), |s, u| s * (u + 1 + at as i128) % m);
        sum.iter_mut().zip(points(rank)).for_each(|(s, x)| *s = (*s + weight * x as i128) % m);
    }
    sum.into_iter().map(|x| x as u64).collect()
}

/// The values modulo 2^n in a slot, and whether all planes but the first vanish.
pub fn ring<'a>(
    p: &Profile,
    (panel, slot, n): (Set, usize, usize),
    points: impl Fn(usize) -> &'a [u64],
) -> (Vec<u64>, bool) {
    let (e, mut sum) = (p.small(), vec![0; points(0).len()]);
    for (rank, &j) in members(panel).iter().enumerate() {
        gr::add_scaled(e, &mut sum, points(rank), &gr::lagrange(e, panel, j, p.slot(slot)), n);
    }
    let (first, others) = sum.split_at(sum.len() / e.m);
    (first.iter().map(|x| x & gr::mask(n)).collect(), others.iter().all(|x| x & gr::mask(n) == 0))
}

/// The same for bits, 64 to a word.
pub fn bits<'a>(
    p: &Profile,
    (panel, slot): (Set, usize),
    points: impl Fn(usize) -> &'a [u64],
) -> (Vec<u64>, bool) {
    let (e, mut sum) = (p.small(), vec![0; points(0).len()]);
    let words = sum.len() / e.m;
    for (rank, &j) in members(panel).iter().enumerate() {
        e.add_scaled(&mut sum, points(rank), words, e.lagrange_at(panel, j, p.slot(slot)));
    }
    (sum[..words].to_vec(), sum[words..].iter().all(|x| *x == 0))
}

/// A residue modulo 2^n as a signed number.
pub fn signed(x: u64, n: usize) -> i64 {
    centred(x as i128, 1 << n) as i64
}

/// a b modulo X^256 + 1.
pub fn times(a: &[i64], b: &[i64]) -> Vec<i64> {
    let mut out = vec![0; 256];
    for i in (0..256).filter(|&i| a[i] != 0) {
        (0..256).for_each(|j| out[(i + j) % 256] += if i + j < 256 { a[i] * b[j] } else { -a[i] * b[j] });
    }
    out
}

/// The sum over all polynomials of x s*, where those of the second part count weight times.
pub fn star(x: &[i64], s: &[i64], weight: i64) -> Vec<i64> {
    let mut out = vec![0; 256];
    for l in 0..x.len() / 256 {
        let (s, by) = (&s[256 * l..], if l < 5 { 1 } else { weight });
        let conjugate: Vec<i64> = (0..256).map(|i| if i == 0 { s[0] } else { -s[256 - i] }).collect();
        out.iter_mut().zip(times(&conjugate, &x[256 * l..])).for_each(|(y, z)| *y += by * z);
    }
    out
}

/// T(c) modulo m, and the sum of the squares of its weights.
pub fn number(c: &[i64], u: &[u64], gamma: &[u64], m: u64) -> (u64, f64) {
    let cc = star(c, c, 0);
    let weights = c.iter().copied().chain((0..128).map(|i| cc[i] << (i > 0) as u32));
    let both = weights.zip(u.iter().chain(gamma));
    let (sum, squares) = both.fold((0, 0), |s, (w, x)| (s.0 + w as i128 * *x as i128, s.1 + w * w));
    (sum.rem_euclid(m as i128) as u64, squares as f64)
}

/// The constants of a profile as reals. The variances are those of Table 1 of the proof.
pub struct Model {
    /// The profile.
    pub p: Profile,
    /// v_1 and v_2.
    pub variance: [f64; 2],
    /// Delta_1 and Delta_2.
    pub step: [f64; 2],
    /// The variance of the noise of Commit on y and on the commitment, with the roundings of its digits.
    pub noise: [f64; 2],
    /// The circle L, in nats.
    pub circle: f64,
    /// The level with its margin.
    pub level: f64,
    /// The margin eta.
    pub margin: f64,
    /// How far the threshold lies over the level less the log-ratio, for values spread evenly over the circle.
    pub over: Vec<f64>,
    /// The mean chance of a pass.
    pub aim: f64,
}

impl Model {
    /// For a profile on all sets.
    pub fn new(p: &Profile) -> Model {
        let (small, sets, m) = (p.row == Row::Small, p.sets() as f64, p.modulus() as f64);
        let variance = if small { [6.8 / 3.0, 6.8] } else { [8.0 / 3.0, 8.0] };
        let step = [0, 1].map(|a| p.scale(a) as f64 * Q / (1 << p.ring(a)) as f64);
        let (hidden, smooth) =
            (if small { [3.1, 1.72] } else { [2.6, 1.7] }, [32.0 * 1183.0 * 1183.0, 1.44e6]);
        let panel = p.panels.map(|t| t as f64);
        let each = |a: usize| (hidden[a] * step[a] * step[a] + smooth[a]) / (panel[a] - p.f as f64);
        let cut = |bits: usize| (Q / (1 << bits) as f64).powi(2) / 12.0;
        let noise = [panel[0] * each(0), panel[1] * (each(1) + cut(p.digits)) + cut(14)];
        let circle = (1 << p.ring(0)) as f64 / (variance[0] * step[0]);
        let margin = match p.form {
            Form::Three => circle * (10.9 * sets.sqrt() / 4194304.0 + 25.0 * (sets + 1.0) / m),
            Form::Two => circle * (10.9 * (sets * (0.5f64.powi(44) + 7450.0 / (m * m))).sqrt() + 448.0 / m),
        };
        let (level, count) = (p.level as f64 * 0.5f64.powi(40) * circle, 1u128 << 18);
        let over = |i: u128| {
            let v = ((2 * i + 1) * p.modulus() as u128 / (2 * count)) as u64;
            let cell = cell(p, v, p.level) as f64 / p.cells() as f64;
            around((cell - v as f64 / m) * circle - level, circle)
        };
        let over: Vec<f64> = (0..count).map(over).collect();
        let aim = over.iter().map(|x| (-level - x).exp()).sum::<f64>() / count as f64;
        Model { p: *p, variance, step, noise, circle, level, margin, over, aim }
    }

    /// The log-ratio theta of section 4, from the nonce, the key and the challenge.
    pub fn theta(&self, x: &[i64], s: &[i64], c: &[i64]) -> f64 {
        let one = |l: usize| {
            let (a, nu) = ((256 * l >= PLACES[0]) as usize, times(c, &s[256 * l..]));
            let dot: i64 = nu.iter().zip(&x[256 * l..]).map(|(a, b)| a * b).sum();
            let (norm, step) = (nu.iter().map(|x| x * x).sum::<i64>(), self.step[a]);
            -(2.0 * step * dot as f64 + norm as f64) / (2.0 * self.variance[a] * step * step)
        };
        (0..BOTH / 256).map(one).sum()
    }

    /// Nats in a step of the coin.
    pub fn nat(&self) -> f64 {
        self.circle / (1 << CIRCLE) as f64
    }
}

/// The index of the verdict bit for an opened number under a level: j_0 in three rounds, and arc(d'(v)) in two.
pub fn cell(p: &Profile, v: u64, level: u64) -> usize {
    let (above, below) = if p.form == Form::Three {
        (v, large::P)
    } else {
        let (m, last) = (p.modulus(), p.last as u64);
        let share = |prime: u64| {
            let y = v % prime * inverse((m / prime) as i128, prime as i128) as u64 % prime;
            (2 * last * y + prime) / (2 * prime)
        };
        (2 * (p.primes().iter().map(|&x| share(x as u64)).sum::<u64>() % last) + 5, 2 * last)
    };
    let (cells, below) = (p.cells() as u128, below as u128);
    ((cells * (((above as u128) << 40) + level as u128 * below)).div_ceil(below << 40) % cells) as usize
}

/// A kit in the clear.
pub struct Kit {
    /// The mask modulo m_0.
    pub mask: u64,
    /// o.
    pub o: u64,
    /// The low part of the coin.
    pub low: u64,
    /// The verdict bits.
    pub bits: Vec<bool>,
}

impl Kit {
    /// The high part of the coin, which the count of ones gives.
    pub fn high(&self, p: &Profile) -> i64 {
        self.bits.iter().filter(|b| **b).count() as i64 - p.ahead() as i64 - 1
    }

    /// The coin E, in steps.
    pub fn coin(&self, p: &Profile) -> i64 {
        self.low as i64 + (self.high(p) << (CIRCLE - p.cell_bits()))
    }

    /// The threshold of verdict bit j in steps: the way from o less the low part up to cell j, which wraps k_0 cells
    /// under the cell of o.
    pub fn threshold(&self, p: &Profile, j: usize) -> i64 {
        let (cells, shift, ahead) = (p.cells() as i64, CIRCLE - p.cell_bits(), p.ahead() as i64);
        let up = (j as i64 - (self.o >> shift) as i64 + ahead).rem_euclid(cells) - ahead;
        (up << shift) - (self.o % (1 << shift)) as i64 + self.low as i64
    }
}
