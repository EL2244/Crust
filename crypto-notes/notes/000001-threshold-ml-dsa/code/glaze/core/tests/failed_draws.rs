//! The samplers of the nonce on tables that fail at a chosen draw. No seed is known on which a true draw fails, so
//! this crate stands in for gauss and reads src/nonce.rs by path.
extern crate gauss as sampler;
extern crate self as gauss;
#[allow(dead_code)]
#[path = "../src/nonce.rs"]
mod nonce;

use glaze::draw::Draw;
use glaze::{draw, fips, fixed, latent, list, normal, params, ring};
use sampler::{Block, Poly};
use std::cell::Cell;

thread_local! {
    /// The draws that fail, as bits from draw 0 on, and the count of draws so far.
    static FAILS: Cell<(u32, u32)> = const { Cell::new((0, 0)) };
}

/// The verdict of a draw that wrote its values and passed.
fn verdict(passed: bool) -> bool {
    let (fails, seen) = FAILS.get();
    FAILS.set((fails, seen + 1));
    passed && fails >> seen & 1 == 0
}

struct Shape(sampler::Shape);

impl Shape {
    fn new(one: (u64, u64), two: (u64, u64), l: usize, k: usize) -> Shape {
        Shape(sampler::Shape::new(one, two, l, k))
    }

    fn blocks(&self) -> usize {
        self.0.blocks()
    }

    fn sample(&self, blocks: &[Block], one: &mut [Poly], two: &mut [Poly]) -> bool {
        verdict(self.0.sample(blocks, one, two))
    }
}

struct Planes(sampler::Planes);

impl Planes {
    fn new(variance: (u64, u64), l: usize) -> Planes {
        Planes(sampler::Planes::new(variance, l))
    }

    fn words(&self) -> usize {
        self.0.words()
    }

    fn sample(&self, planes: &[u64], out: &mut [Poly]) -> bool {
        verdict(self.0.sample(planes, out))
    }
}

mod key {
    pub use glaze::key::*;
    use glaze::ring::{Int, Wide};

    /// No test here forms centres.
    pub fn weigh_rest(_: usize, _: &[Int], _: &[Int], _: &[(i64, i64); 2], _: (i64, i64), _: i128) -> Wide {
        unreachable!()
    }
}

/// After failed draws of both parts, or of the wide polynomial of a centred row (Sample1), the values are those of the
/// next bytes of the stream, and the stream stands behind them.
#[test]
fn a_failed_draw_is_dropped() {
    for number in [17, 112, 26] {
        let d = params::derive(&list::row(number).unwrap());
        let (l, k, v) =
            (d.format.l(), d.format.k(), key::three_variances(&d).map(|v| (v.0 as u64, v.1 as u64)));
        let (both, wide) = (sampler::Shape::new(v[0], v[2], l, k), sampler::Planes::new(v[1], 1));
        let (samplers, centred) = (nonce::Samplers::new(&d), number != 112);
        for (first, second) in [(0, 0), (1, 0), (0, 1), (2, 3)] {
            let (mut made, mut again) = (Draw::new("glaze/test", &[]), Draw::new("glaze/test", &[]));
            FAILS.set((((1 << first) - 1) | ((1 << second) - 1) << (first + 1), 0));
            let x = samplers.draw(&mut made);
            assert_eq!(FAILS.get().1, first + 1 + centred as u32 * (second + 1));
            let (mut one, mut two) = (vec![[0; 256]; l], vec![[0; 256]; k]);
            let mut blocks = vec![[0; 136]; both.blocks()];
            for _ in 0..=first {
                blocks.iter_mut().for_each(|b| again.fill(b));
            }
            assert!(both.sample(&blocks, &mut one, &mut two));
            for _ in 0..centred as u32 * (second + 1) {
                let words: Vec<u64> = (0..wide.words()).map(|_| again.u64()).collect();
                assert!(wide.sample(&words, &mut two[..1]));
            }
            let kept: Vec<[i64; 256]> = one.iter().chain(&two).map(|p| p.map(i64::from)).collect();
            assert!(x == kept && made.key() == again.key(), "row {number}, {first} and {second} failures");
        }
    }
}
