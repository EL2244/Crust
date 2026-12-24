//! The circuits on bits in the clear, 64 cases to a word.
use super::*;

#[derive(Default)]
pub struct Clear {
    pub bits: Vec<(u64, usize)>,
    pub kept: usize,
}

impl Clear {
    pub fn put(&mut self, x: u64, ready: usize) -> usize {
        self.bits.push((x, ready));
        self.bits.len() - 1
    }

    /// The low n digits of 64 numbers.
    pub fn word(&mut self, v: &[u64; 64], n: usize) -> Vec<usize> {
        (0..n).map(|b| self.put(plane(v, b), 0)).collect()
    }

    pub fn number(&self, digits: &[usize], lane: usize) -> u64 {
        digits.iter().enumerate().map(|(i, &d)| (self.bits[d].0 >> lane & 1) << i).sum()
    }
}

pub fn plane(v: &[u64; 64], b: usize) -> u64 {
    (0..64).map(|i| (v[i] >> b & 1) << i).sum()
}

impl Gates for Clear {
    type Bits = usize;
    type Shown = u64;
    fn ready(&self, a: usize) -> usize {
        self.bits[a].1
    }
    fn xor(&mut self, a: usize, b: usize) -> usize {
        self.sum(&[a, b], false)
    }
    fn not(&mut self, a: usize) -> usize {
        self.sum(&[a], true)
    }
    fn and(&mut self, a: usize, p: u64) -> usize {
        self.put(self.bits[a].0 & p, self.ready(a))
    }
    fn flip(&mut self, a: usize, p: u64) -> usize {
        self.put(self.bits[a].0 ^ p, self.ready(a))
    }
    fn keep(&mut self, products: Vec<(usize, usize)>, linear: Option<usize>) -> usize {
        self.kept += 1;
        let start = linear.map_or((0, 0), |l| self.bits[l]);
        let (x, ready) = products.iter().fold(start, |(x, r), &(a, b)| {
            (x ^ (self.bits[a].0 & self.bits[b].0), r.max(self.ready(a)).max(self.ready(b)))
        });
        self.put(x, ready + 1)
    }
}

impl Sums for Clear {
    fn sum(&mut self, parts: &[usize], one: bool) -> usize {
        let start = ((one as u64).wrapping_neg(), 0);
        let (x, ready) = parts.iter().fold(start, |(x, r), &a| (x ^ self.bits[a].0, r.max(self.ready(a))));
        self.put(x, ready)
    }
}

pub fn draws(i: u64) -> impl FnMut() -> u64 {
    let mut s = seed_engine::hash::oracle("serac/test", &[&i.to_le_bytes()]);
    move || u64::from_le_bytes(core::array::from_fn(|_| s.byte()))
}

/// The value of a cell for a number, by the rule.
pub fn pick(cells: &[Cell], j: usize, x: u64) -> u64 {
    if x < cells[j].0 { j as u64 } else { cells[j].1 as u64 }
}

/// Numbers at, just under and far from the threshold of their cells.
pub fn near(cells: &[Cell], index: &[u64; 64], bits: usize, next: &mut impl FnMut() -> u64) -> [u64; 64] {
    core::array::from_fn(|i| {
        let (t, flip) = (cells[index[i] as usize].0, 1 << (next() % bits as u64));
        [t, t.wrapping_sub(1), t ^ flip, next()][(next() % 4) as usize] & ((1 << bits) - 1)
    })
}

#[test]
fn each_table_is_drawn_by_its_rule() {
    let mut all: Vec<(&[Cell], usize, usize, usize)> = vec![(&NONCE, 60, 91, 64)];
    all.extend(DIGITS.iter().flatten().map(|t| (&t[..], 47, 62, 50)));
    for (number, (cells, bits, gates, rounds)) in all.into_iter().enumerate() {
        for run in 0..20 {
            let (mut c, mut next) = (Clear::default(), draws(100 * number as u64 + run));
            let index: [u64; 64] = core::array::from_fn(|i| i as u64 % cells.len() as u64);
            let x = near(cells, &index, bits, &mut next);
            let (j, fair) =
                (c.word(&index, cells.len().trailing_zeros() as usize), c.word(&x.map(|x| !x), bits));
            let products = products(&mut c, &j);
            let keep = below(&mut c, cells, &products, &fair);
            let forms = choice(&mut c, cells, &products, keep, &[]);
            let out: Vec<_> = forms.into_iter().map(|(a, b, l)| c.keep(vec![(a, b)], l)).collect();
            (0..64).for_each(|i| assert_eq!(c.number(&out, i), pick(cells, index[i] as usize, x[i])));
            assert!(c.kept <= gates && c.kept + 2 >= gates && out.iter().all(|&o| c.ready(o) <= rounds));
        }
    }
}

#[test]
fn the_masses_of_the_nonce_are_those_of_the_gaussian() {
    let mut mass = [0u128; 32];
    for (j, &(t, alias)) in NONCE.iter().enumerate() {
        mass[j] += t as u128;
        mass[alias as usize] += (1 << 60) - t as u128;
    }
    let norm: f64 = (-60..61).map(|x| (-(x * x) as f64 / 18.0).exp()).sum();
    for m in 0..32 {
        let want = (1.0 + (m > 0) as u8 as f64) * (-((m * m) as f64) / 18.0).exp() / norm * 2f64.powi(65);
        assert!((mass[m] as f64 - want).abs() <= 16.0 + want * 1e-12);
    }
}

#[test]
fn the_masses_of_the_coin_are_those_of_its_scale() {
    for scale in [320, 384, 480] {
        let rate = 2f64.powi(34 - 41) / (9.0 * scale as f64 * mldsa::Q as f64);
        for (g, cells) in DIGITS[row(scale)].iter().enumerate() {
            let mut mass = [0u64; 16];
            for (j, &(t, alias)) in cells.iter().enumerate() {
                mass[j] += t;
                mass[alias as usize] += (1 << 47) - t;
            }
            let weight = |j: usize| (-rate * (j << (4 * g)) as f64).exp();
            let sum: f64 = (0..16).map(weight).sum();
            let near = |j: usize| (mass[j] as f64 - weight(j) / sum * 2f64.powi(51)).abs() < 1.0;
            assert!((1..16).all(near) && mass.iter().sum::<u64>() == 1 << 51);
        }
        assert!((TOP[row(scale)] as f64 - weight_of_top(rate)).abs() < 1.0);
    }
}

fn weight_of_top(rate: f64) -> f64 {
    (-rate * 2f64.powi(40)).exp() * 2f64.powi(47)
}
