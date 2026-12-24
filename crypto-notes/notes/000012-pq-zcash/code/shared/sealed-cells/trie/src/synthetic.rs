//! Witnesses with paths of full depth for sets too large to store.
use crate::wire::{write, Source};
use crate::*;


/// SplitMix64.
struct Mix(u64);
impl Mix {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        z ^ z >> 31
    }
    /// Binomial(n, 1/2): exact up to 4,096, and by the normal law above.
    fn half(&mut self, n: u64) -> u64 {
        if n <= 4096 {
            return (0..n.div_ceil(64)).map(|i| (self.word() >> (64 - (n - 64 * i).min(64))).count_ones() as u64).sum();
        }
        let mut u = || (self.word() >> 11) as f64 / (1u64 << 53) as f64;
        let g = (-2. * (1. - u()).ln()).sqrt() * (std::f64::consts::TAU * u()).cos();
        (n as f64 / 2. + g * (n as f64).sqrt() / 2.).round() as u64
    }
}

enum Tree {
    Hash(Dg),
    End(Option<Dg>),
    Inner(Dg, Box<[Tree; 2]>),
}

impl Tree {
    fn grow(n: u64, keys: &[Dg], d: usize, rng: &mut Mix) -> Tree {
        if keys.is_empty() {
            return Tree::Hash(if n == 0 { Z } else { std::array::from_fn(|_| rng.word()) });
        }
        if n <= 1 {
            let mut k: Dg = std::array::from_fn(|_| rng.word());
            for i in 0..d {
                let (w, m) = (3 - i / 64, 1 << (63 - i % 64));
                k[w] = k[w] & !m | keys[0][w] & m;
            }
            return Tree::End((n == 1).then_some(k));
        }
        let (left, (a, b)) = (rng.half(n), split(keys, d));
        let kids = [Tree::grow(left, a, d + 1, rng), Tree::grow(n - left, b, d + 1, rng)];
        Tree::Inner(node(&(&kids[0]).hash(), &(&kids[1]).hash()), Box::new(kids))
    }
}

impl Source for &Tree {
    fn open(self, _: &[Dg], _: usize) -> Result<[Self; 2], Option<Dg>> {
        match self {
            Tree::Inner(_, kids) => Ok([&kids[0], &kids[1]]),
            Tree::End(k) => Err(*k),
            Tree::Hash(_) => unreachable!(),
        }
    }
    fn hash(&self) -> Dg {
        match self {
            Tree::Hash(h) | Tree::Inner(h, _) => *h,
            Tree::End(k) => k.as_ref().map_or(Z, leaf),
        }
    }
}

/// A root and a witness for `nullifiers`, as if `n` uniform keys had been filed. The number
/// of keys under each node on a path is sampled, and the hashes beside the paths are random.
pub fn synthetic(n: u64, nullifiers: &[Dg], seed: u64) -> (Dg, Witness) {
    let keys = sorted(nullifiers);
    let tree = Tree::grow(n, &keys, 0, &mut Mix(seed));
    ((&tree).hash(), write(&tree, &keys))
}
