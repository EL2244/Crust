// Time of the norm tests of one node at all 512 points, by degree: twice one call (witness and remainder) on random
// 20-bit parts.
#![allow(dead_code)]
#[path = "../../../laconic/src/ring.rs"]
mod ring;
#[path = "../tree.rs"]
mod tree;
use ring::*;
use tree::*;
fn main() {
    let tb: Vec<C> = (0..512)
        .map(|i| {
            let (s, c) = (std::f64::consts::PI * i as f64 / 256.0).sin_cos();
            (c, s)
        })
        .collect();
    let mut x = Xof::new("t", &[]);
    for d in [1usize, 63, 511] {
        let h: Vec<Z> =
            (0..d).map(|_| (0..N).map(|_| [0i64; D].map(|_| (x.u64() >> 44) as i64 - (1 << 19))).collect()).collect();
        let t = std::time::Instant::now();
        for _ in 0..20 {
            std::hint::black_box(norms(&h, &tb));
        }
        println!("degree {}: both tests {:.1} ms", d, t.elapsed().as_secs_f64() * 1e3 * 2.0 / 20.0)
    }
}
