//! What the runs share: words of the command, threads, the normal tail and seeded coins.
use glaze::fips::{GAMMA2, Public};
use glaze::params::Format;
use mldsa::keccak::Xof;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

pub fn word(name: &str) -> Option<Vec<i64>> {
    let text = std::env::args().find_map(|a| Some(a.strip_prefix(name)?.strip_prefix('=')?.to_string()))?;
    Some(text.split(',').map(|x| x.parse().expect("a number")).collect())
}

/// Whether the word of this name, if it is given, keeps this value.
pub fn kept(name: &str, value: i64) -> bool {
    word(name).is_none_or(|list| list.contains(&value))
}

/// The results of all jobs, in their order.
pub fn spread<J: Sync, T: Send>(jobs: &[J], work: impl Fn(&J) -> T + Sync) -> Vec<T> {
    let all = std::thread::available_parallelism().map_or(1, |n| n.get());
    let (next, done) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    std::thread::scope(|s| {
        for _ in 0..word("threads").map_or(all, |x| x[0] as usize) {
            s.spawn(|| {
                let mut at = next.fetch_add(1, Ordering::Relaxed);
                while at < jobs.len() {
                    let result = work(&jobs[at]);
                    done.lock().expect("no job failed").push((at, result));
                    at = next.fetch_add(1, Ordering::Relaxed);
                }
            });
        }
    });
    let mut done = done.into_inner().expect("no job failed");
    done.sort_by_key(|x| x.0);
    done.into_iter().map(|x| x.1).collect()
}

pub fn number(format: Format) -> u8 {
    if format == Format::MlDsa65 { 65 } else { 87 }
}

/// The matrix of a key, with t = 0.
pub fn matrix(format: Format, key: u8) -> Public {
    let zero = vec![[0; 256]; format.k()];
    Public::from_parts(format, [key; 32], &zero, &zero)
}

pub fn read(folder: &str, name: &str) -> Vec<u8> {
    std::fs::read(format!("{folder}/{name}.bin")).expect("the mode files has made this file")
}

/// The upper tail of the normal distribution at multiples of 1/256 from -10, by sums of its density.
pub struct Tails(Vec<f64>);

impl Tails {
    pub fn new() -> Tails {
        let density = |x: f64| (-x * x / 2.0).exp() / (2.0 * core::f64::consts::PI).sqrt();
        let mut out = vec![0.0; 5121];
        for i in (0..5120).rev() {
            let x = i as f64 / 256.0 - 10.0;
            let part = density(x) + 4.0 * density(x + 1.0 / 512.0) + density(x + 1.0 / 256.0);
            out[i] = out[i + 1] + part / 1536.0;
        }
        Tails(out)
    }

    /// The chance that a standard normal value exceeds x.
    pub fn tail(&self, x: f64) -> f64 {
        let p = ((x + 10.0) * 256.0).clamp(0.0, 5119.0);
        self.0[p as usize] + (self.0[p as usize + 1] - self.0[p as usize]) * p.fract()
    }

    /// The chance that a normal value of this centre and deviation lies beyond the bound in size.
    pub fn beyond(&self, centre: f64, bound: f64, dev: f64) -> f64 {
        self.tail((bound - centre) / dev) + self.tail((bound + centre) / dev)
    }

    /// Adds the places of one row to the distribution of the count of hints, which is cut at its length, and gives their
    /// mean count. low is what the verifier sees before the noise, less the centre of the interval that w1 names.
    pub fn add(&self, ones: &mut [f64], low: &[i64; 256], dev: i64) -> f64 {
        let mut mean = 0.0;
        for &x in low {
            let q = self.beyond(x as f64, GAMMA2 as f64, dev as f64);
            if q > 1e-9 {
                (1..ones.len()).rev().for_each(|n| ones[n] = ones[n] * (1.0 - q) + ones[n - 1] * q);
                ones[0] *= 1.0 - q;
            }
            mean += q;
        }
        mean
    }
}

/// xoshiro256**, with normal values by the polar method.
pub struct Coins([u64; 4], Option<f64>);

impl Coins {
    pub fn new(seed: u64) -> Coins {
        let b = Xof::shake256().with(b"rng").with(&seed.to_le_bytes()).digest32();
        Coins(
            core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes"))),
            None,
        )
    }

    pub fn word(&mut self) -> u64 {
        let s = &mut self.0;
        let (out, t) = (s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9), s[1] << 17);
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = s[3].rotate_left(45);
        out
    }

    pub fn normal(&mut self) -> f64 {
        if let Some(kept) = self.1.take() {
            return kept;
        }
        loop {
            let [u, v] = [0, 1].map(|_| ((self.word() >> 11) as f64 + 0.5) / (1u64 << 52) as f64 - 1.0);
            let s = u * u + v * v;
            if s < 1.0 && s > 0.0 {
                let m = (-2.0 * s.ln() / s).sqrt();
                self.1 = Some(v * m);
                return u * m;
            }
        }
    }
}
