//! Median times on one thread.
use key_proof::{format::*, hash::*, signer::*, verify::*};
use std::time::Instant;

fn median(n: usize, mut f: impl FnMut(u64)) -> f64 {
    let mut time = |i| {
        let t = Instant::now();
        f(i);
        t.elapsed().as_secs_f64() * 1e3
    };
    let mut v: Vec<f64> = (0..n as u64).map(&mut time).collect();
    v.sort_by(f64::total_cmp);
    v[n / 2]
}

fn main() {
    for shape in [Shape::STANDARD, Shape::SHORT] {
        let fmt = Format::new(Chain::TEST, shape);
        let id = Account { shared: false, alg: 1, label: [0; 4] };
        let input = |i| Input { alpha: [1; 4], omega: [i; 4], f: [3; 4], code: [4; 4], noise: [5; 4] };
        let (u, p) = sign(&fmt, &[9; 4], &id, &input(0)).unwrap();
        let s = median(301, |i| assert!(sign(&fmt, &[9; 4], &id, &input(i)).is_some()));
        let v = median(301, |_| verify(&fmt, &[3; 4], &u, &p).unwrap());
        println!("{} bytes: sign {s:.2} ms, verify {v:.2} ms", p.len());
    }
}
