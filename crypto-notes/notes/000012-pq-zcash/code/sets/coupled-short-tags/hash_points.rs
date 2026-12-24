// Times the tag calls of one shape: one keyed BLAKE3 compression per point, on a 768-bit input (key and block),
// with the point's address (j, i) in the counter. The inputs are random strings in place of the code's values.
// rustc --edition 2021 -O -C target-cpu=native hash_points.rs && ./hash_points C65
#[path = "../../shared/blake3-lanes/compress.rs"]
#[allow(dead_code)]
mod compress;
use compress::*;
use std::arch::x86_64::*;
use std::time::Instant;

type Input = [u64; 12];

fn one(x: &Input, j: usize, i: usize) -> Dg {
    compress(x[..4].try_into().unwrap(), x[4..].try_into().unwrap(), (j as u64) << 32 | i as u64, LF)
}

/// The first 32 output bits for 16 consecutive points of stratum j, from point i on.
unsafe fn sixteen(x: &[Input], j: usize, i: usize, out: &mut [u32]) {
    let mut k: [V; 16] =
        std::array::from_fn(|r| _mm512_zextsi256_si512(_mm256_loadu_si256(x[r].as_ptr() as *const __m256i)));
    let mut m: [V; 16] = std::array::from_fn(|r| _mm512_loadu_si512(x[r].as_ptr().add(4) as *const _));
    transpose16(&mut k);
    transpose16(&mut m);
    let (lo, hi) = tw16((j as u64) << 32 | i as u64);
    let o = compress16(&std::array::from_fn(|w| k[w]), &m, lo, hi);
    _mm512_storeu_si512(out.as_mut_ptr() as *mut _, o[0]);
}

/// All tags, stratum by stratum. Tags of more than 32 bits and the last few points of a stratum take single calls.
fn tags(shape: &[(usize, u32)], x: &[Input], short: &mut [u32], long: &mut Vec<Dg>, lanes: bool) {
    let mut at = 0;
    long.clear();
    for (j, &(n, tau)) in shape.iter().enumerate() {
        let mut i = 0;
        if lanes && tau <= 32 {
            while i + 16 <= n {
                unsafe { sixteen(&x[at + i..], j, i, &mut short[at + i..at + i + 16]) };
                i += 16;
            }
        }
        while i < n {
            let d = one(&x[at + i], j, i);
            short[at + i] = d[0] as u32;
            if tau > 32 {
                long.push(d)
            }
            i += 1;
        }
        let mask = if tau >= 32 { !0 } else { (1u32 << tau) - 1 };
        short[at..at + n].iter_mut().for_each(|t| *t &= mask);
        at += n;
    }
}

fn main() {
    let name = std::env::args().nth(1).unwrap_or("C65".into());
    let text = std::fs::read_to_string("shapes.txt").unwrap();
    let line = text.lines().find(|l| l.split(' ').next() == Some(&name)).expect("no such shape");
    let mut shape: Vec<(usize, u32)> = line
        .split(':')
        .nth(1)
        .unwrap()
        .split_whitespace()
        .map(|s| {
            let (n, t) = s.split_once('x').unwrap();
            (n.parse().unwrap(), t.parse().unwrap())
        })
        .collect();
    shape.reverse();
    let n: usize = shape.iter().map(|s| s.0).sum();
    let mut s = 1u64; // SplitMix64
    let x: Vec<Input> = (0..n)
        .map(|_| {
            std::array::from_fn(|_| {
                s = s.wrapping_add(0x9e3779b97f4a7c15);
                let z = (s ^ s >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
                let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
                z ^ z >> 31
            })
        })
        .collect();
    let (mut a, mut b, mut long) = (vec![0; n], vec![0; n], vec![]);
    tags(&shape, &x, &mut a, &mut long, false);
    tags(&shape, &x, &mut b, &mut long, true);
    assert!(a == b, "the two versions disagree");
    println!("shape {name}: {} strata, {n} points, {:.1} MB of inputs", shape.len(), n as f64 * 96e-6);
    for (label, lanes) in [("one call at a time", false), ("16 calls at a time", true)] {
        let mut t: Vec<f64> = (0..41)
            .map(|_| {
                let t0 = Instant::now();
                tags(&shape, &x, &mut b, &mut long, lanes);
                std::hint::black_box(&b);
                t0.elapsed().as_secs_f64()
            })
            .collect();
        t.sort_by(|p, q| p.partial_cmp(q).unwrap());
        println!("{label}: median of 41 runs {:.2} ms, {:.1} ns per call", t[20] * 1e3, t[20] * 1e9 / n as f64);
    }
}
