//! Search for the shortest hiding shape with 128-bit round errors and a bounded amount of hashing.
use prover::circuit::{Level, Shape};

/// Mean words of a path of depth d. Ternary trees take 16 words for three levels, and one time in
/// four leave out an unused slot of 4.
fn path(d: usize, binary: bool) -> usize {
    if binary {
        4 * d
    } else {
        15 * (d / 3) + 4 * (d % 3)
    }
}

fn leaf(s: &Shape, l: usize) -> usize {
    if l == 0 {
        s.rows + 3 + s.ns
    } else {
        3 << s.lv[l].k
    }
}

/// Mean bytes of a proof, counted from the verifier's reads.
pub fn bytes(s: &Shape) -> usize {
    let last = s.lv.len() - 1;
    let sumchecks = 3 * (63 + 2 * (s.nb + 8) + 2 + 6 + 2 * 14 + 1 + 64 + 2 * s.k0() + 2);
    let mut words = leaf(s, 0) + 3 + sumchecks + 3 * s.nfin + 6 * s.m(last);
    for (l, v) in s.lv.iter().enumerate() {
        words += v.t * (leaf(s, l) + path(v.d, s.bin > 0)) + 1;
        if l > 0 {
            words += 7 + 6 * v.k;
        }
    }
    8 * words
}

/// The prover's hash calls for leaves, trees and grinding, which stand for its time.
pub fn work(s: &Shape) -> usize {
    let tree = |l: usize, v: &Level| (v.t << v.d) * ((leaf(s, l) + 3) / 8 + 1 + (l == 0) as usize);
    s.lv.iter().enumerate().map(|(l, v)| tree(l, v) + (1 << v.g)).sum()
}

/// For each depth and grinding, the least number of openings that gives level l its 128 bits.
/// The levels below l must have theirs already.
fn options(s: &Shape, l: usize) -> Vec<Level> {
    let mut x = s.clone();
    x.nfin = s.dim(l);
    x.lv.truncate(l + 1);
    let mut found = vec![];
    for (d, g) in (4..=20).flat_map(|d| (0..=22).map(move |g| (d, g))) {
        let enough = |t: &usize| {
            x.lv[l] = Level { k: s.lv[l].k, d, t: *t, g };
            t << d >= x.nfin + 2 && x.bits() >= 128.
        };
        found.extend((2..=64).find(enough).map(|t| Level { k: s.lv[l].k, d, t, g }));
    }
    found
}

/// The shortest shape with one or two levels that has room for the calls and keeps to the budget.
pub fn best(calls: usize, binary: bool, budget: usize) -> Option<Shape> {
    let mut best: Option<((usize, usize), Shape)> = None;
    for (k0, rows) in [(4, 16), (5, 25), (6, 49)] {
        let blocks: usize = (1 << k0) + 1 + calls;
        let nb = (blocks.next_power_of_two().trailing_zeros() as usize).max(6).max(k0 + 1);
        for k1 in 0..=5 {
            // the message fills whole blocks and whole entries of the final vector
            let len = (blocks << (8 - k0)).next_multiple_of(1 << k1);
            let lv = [k0, k1].iter().filter(|&&k| k > 0).map(|&k| Level { k, d: 0, t: 0, g: 0 }).collect();
            let mut s =
                Shape { nb, rows, lanes: 1, zk: true, ns: 8, bin: binary as usize, nfin: len >> k1, dom: 0, lv };
            let first = options(&s, 0);
            s.lv[0] = first[0];
            let second = if k1 > 0 { options(&s, 1).into_iter().map(Some).collect() } else { vec![None] };
            for (a, b) in first.iter().flat_map(|a| second.iter().map(move |b| (a, b))) {
                s.lv[0] = *a;
                if let Some(b) = b {
                    s.lv[1] = *b;
                }
                let cost = (bytes(&s), work(&s));
                if cost.1 <= budget && best.as_ref().map_or(true, |x| cost < x.0) {
                    best = Some((cost, s.clone()));
                }
            }
        }
    }
    best.map(|x| x.1)
}

pub fn show(s: &Shape) -> String {
    let head = [s.nb, s.rows, s.lanes, s.zk as usize, s.ns, s.bin, s.nfin];
    let levels = s.lv.iter().flat_map(|v| [v.k, v.d, v.t, v.g as usize]);
    head.into_iter().chain(levels).map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}
