//! Formats and the parameters of their levels (Lemma B3).
use crate::layout::Layout;

/// One level of a shape: 2^fold rows (2^7 at level 0), the length in cosets (level 0) or its logarithm over 16 (later),
/// all grinding bits of the queries, and the grinding bits above the margin of pins and folds.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Step {
    pub fold: usize,
    pub length: usize,
    pub grind_q: u32,
    pub grind_f: u32,
}

/// Lane l has 8 a_l 2^g slots, and every round is ground to an error of 2^-(128 + x).
#[derive(Clone, PartialEq, Debug)]
pub struct Format {
    pub g: usize,
    pub a: [usize; 2],
    pub x: u32,
    pub shape: Vec<Step>,
    /// test at the unique-decoding radius, without pins, taking a fold's error as (n + 2) / 2^128
    pub unique: bool,
}
impl Format {
    /// "g,a0,a1,x:(1,cosets,gq,gf)(fold,rate,gq,gf)..", with a leading u for unique decoding
    pub fn parse(s: &str) -> Format {
        let (head, shape) = s.trim_start_matches('u').split_once(':').unwrap();
        let num = |s: &str| -> Vec<usize> { s.split(',').map(|x| x.parse().unwrap()).collect() };
        let h = num(head);
        let shape = shape
            .trim_matches(['(', ')'])
            .split(")(")
            .map(num)
            .map(|v| Step { fold: v[0], length: v[1], grind_q: v[2] as u32, grind_f: v[3] as u32 })
            .collect();
        Format { g: h[0], a: [h[1], h[2]], x: h[3] as u32, shape, unique: s.starts_with('u') }
    }
    pub fn shape_text(&self, add: u32) -> String {
        self.shape.iter().map(|s| format!("({},{},{},{})", s.fold, s.length, s.grind_q, s.grind_f + add)).collect()
    }
    pub fn text(&self) -> String {
        format!(
            "{}{},{},{},{}:{}",
            if self.unique { "u" } else { "" },
            self.g,
            self.a[0],
            self.a[1],
            self.x,
            self.shape_text(0)
        )
    }
    pub fn slots(&self, lane: usize) -> usize {
        8 * self.a[lane] << self.g
    }
    /// Bits of a slot's index.
    pub fn slot_bits(&self, lane: usize) -> usize {
        self.slots(lane).next_power_of_two().trailing_zeros() as usize
    }
}

#[derive(Clone, Debug, Default)]
pub struct Level {
    pub rounds: usize,
    pub cosets: usize,
    /// a coset has 2^log points
    pub log: usize,
    pub dim: u64,
    pub queries: usize,
    pub pins: usize,
    pub grind_q: u32,
    pub grind_f: u32,
    /// a = a0 + R d
    pub agree: u64,
    pub a0: u64,
    pub d: u64,
    pub big_d: u64,
    pub list: u64,
    pub bits_q: f64,
    pub bits_f: f64,
}
impl Level {
    pub fn len(&self) -> u64 {
        (self.cosets as u64) << self.log
    }
    /// Height of a tree; the level has cosets / 2^(height - log) of them.
    pub fn height(&self) -> usize {
        self.log + self.cosets.trailing_zeros() as usize
    }
    pub fn roots(&self) -> usize {
        self.cosets >> self.cosets.trailing_zeros()
    }
    pub fn column_bytes(&self, l: usize) -> usize {
        if l == 0 {
            512
        } else {
            16 << self.rounds
        }
    }
}
#[derive(Clone, Debug)]
pub struct Levels {
    pub lv: Vec<Level>,
    /// elements of the last vector
    pub tail: usize,
    /// variables of a symbol's index
    pub vars: usize,
}

fn list_size(n: u64, k: u64, a: u64) -> Option<u128> {
    let de = (a as u128 * a as u128).checked_sub(n as u128 * (k - 1) as u128).filter(|x| *x > 0)?;
    Some(n as u128 * (a - k + 1) as u128 / de)
}
/// q times the error of a fold: n/d + D + 2 + q theta
fn fold_error(n: u64, r: usize, nv: usize, list: u64, d: u64, big_d: u64) -> f64 {
    let lp = 3. * (128. + (list as f64).log2() - (big_d as f64).log2()) - (r + 3) as f64 * (128. - (nv as f64).log2());
    n as f64 / d as f64 + big_d as f64 + 2. + (1..=r).map(|i| (128. + lp / i as f64).exp2()).sum::<f64>()
}
/// The least agreement that meets the fold's target, and the queries that test it.
pub fn level(l: usize, s: &Step, log: usize, dim: u64, x: u32, unique: bool) -> Option<Level> {
    let mut v = Level {
        rounds: if l == 0 { 7 } else { s.fold },
        cosets: if l == 0 { s.length } else { 16 << s.length },
        log,
        dim,
        grind_f: s.grind_f,
        ..Default::default()
    };
    let (n, k, r, room) = (v.len(), v.dim, v.rounds, (s.grind_f as f64).exp2());
    let nv = r - 1 + log + 4;
    let mut err = 0.;
    v.agree = n;
    if n > 1 << 30 || n <= k || s.grind_q.max(x + s.grind_f).max(x + 8) > 30 {
        return None;
    }
    if unique {
        err = n as f64 + 2.;
        if err <= room {
            (v.agree, v.list) = ((n + k) / 2 + 1, 1);
        }
    } else {
        v.pins = r + 3 + 3 * (l == 0) as usize;
        for e in 2..9 {
            for ll in 2..=40 {
                let (big_d, list) = (room as u64 >> e, (ll as f64 / 2.).exp2() as u64);
                if big_d == 0 {
                    continue;
                }
                let left = room - fold_error(0, r, nv, list, 1, big_d);
                if left < 1. {
                    continue;
                }
                let d = (n as f64 / left).ceil() as u64;
                let (mut lo, mut hi) = (((n as u128 * (k - 1) as u128).isqrt()) as u64, n);
                while hi - lo > 1 {
                    let a = (lo + hi) / 2;
                    if list_size(n, k, a).is_some_and(|x| x <= list as u128) {
                        hi = a
                    } else {
                        lo = a
                    }
                }
                let a = hi + r as u64 * d;
                if a < v.agree && a >= k + 2 * r as u64 * d {
                    (v.agree, v.a0, v.d, v.big_d, v.list, err) =
                        (a, hi, d, big_d, list, fold_error(n, r, nv, list, d, big_d));
                }
            }
        }
    }
    v.bits_f = 128. + (x + s.grind_f) as f64 - f64::log2(err);
    (v.agree < n && s.grind_q > x).then(|| v.ground(s.grind_q, x))
}
/// Elements of the last vector, and the dimensions follow: None if the shape does not fit.
pub fn levels(f: &Format, lay: &Layout) -> Option<Levels> {
    let top = lay.ln() + 5;
    let last = top.checked_sub(f.shape[1..].iter().map(|s| s.fold).sum())?;
    if f.shape[0].fold != 1 || !(2..=9).contains(&last) || f.shape.len() > 7 {
        return None;
    }
    let tail = ((lay.blocks() as u64) << 8).div_ceil(1 << (top - last));
    let mut log = top;
    let lv = f
        .shape
        .iter()
        .enumerate()
        .map(|(l, s)| {
            if l > 0 {
                log -= s.fold;
            }
            level(l, s, log, tail << (log - last), f.x, f.unique)
        })
        .collect::<Option<_>>()?;
    Some(Levels { lv, tail: tail as usize, vars: lay.ln() + 16 })
}
impl Level {
    /// The level with g bits of grinding at the queries.
    pub fn ground(&self, g: u32, x: u32) -> Level {
        let hit = ((self.agree - 1) as f64 * (1. / self.len() as f64 + (-64f64).exp2())).log2();
        let bits = |q: usize| g as f64 + 128. - ((128. + hit * q as f64).exp2() + 1.).log2();
        let queries = (1..).find(|q| bits(*q) >= 128. + x as f64).unwrap();
        Level { queries, grind_q: g, bits_q: bits(queries), ..self.clone() }
    }
    /// Expected bytes.
    pub fn bytes(&self, l: usize, x: u32) -> f64 {
        let nonce = |g: u32| {
            if g <= 10 {
                2.
            } else if g <= 18 {
                3.
            } else {
                4.
            }
        };
        let (q, fold) = (self.queries as f64, nonce(self.grind_f + x));
        let hit = |m: f64| m * (1. - (1. - 1. / m).powf(q)); // nodes hit among m
        32. * self.roots() as f64
            + (self.pins > 0) as u8 as f64 * fold
            + 16. * (self.pins * (self.rounds + 1)) as f64
            + self.rounds as f64 * (32. + fold)
            + nonce(self.grind_q)
            + hit(self.len() as f64) * self.column_bytes(l) as f64
            + (0..self.height())
                .map(|h| {
                    let m = (self.len() >> h) as f64;
                    32. * (2. * hit(m / 2.) - hit(m))
                })
                .sum::<f64>()
    }
    /// Expected hashes spent on nonces.
    pub fn grinding(&self, x: u32) -> f64 {
        (self.grind_q as f64).exp2()
            + (self.rounds + (self.pins > 0) as usize) as f64 * ((self.grind_f + x) as f64).exp2()
    }
}
impl Levels {
    pub fn bits(&self) -> f64 {
        self.lv.iter().map(|v| v.bits_q.min(v.bits_f)).fold(f64::MAX, f64::min)
    }
    pub fn numbers(&self) -> Vec<u32> {
        self.lv
            .iter()
            .flat_map(|v| {
                [v.rounds as u32, v.cosets as u32, v.log as u32, v.queries as u32, v.pins as u32, v.grind_q, v.grind_f]
            })
            .chain([self.tail as u32])
            .collect()
    }
}
/// The listed formats for r = 3, in order. One holds a full range, and the last has the largest lanes.
pub fn listed() -> Vec<Format> {
    let v: Vec<Format> = include_str!("../formats.txt").lines().map(Format::parse).collect();
    let last = v.last().unwrap();
    assert!(v.iter().all(|f| f.x >= 4 && !f.unique && (0..2).all(|l| f.slots(l) <= last.slots(l))));
    assert!(v.iter().any(|f| f.slots(0) >= 2304 && f.slots(1) >= 832));
    v
}
