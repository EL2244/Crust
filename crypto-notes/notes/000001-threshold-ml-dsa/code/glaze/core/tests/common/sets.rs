//! The rests of one party of rime-wider's big deal in all signer sets of a row's size, by sums over subsets. The deal
//! itself adds all pieces again for each set, which is out of reach at 17 of 25. tests/all_sets.rs compares the two.
use crate::common::spec;
use gauss::Shape;
use glaze::key::{self, Rest};
use glaze::params::{self, Row};
use glaze::ring::Int;
use mldsa::Xof;
use rime_wider::big::{self, Spec};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

const BITS: u32 = 30;
/// Coefficients in one pass of the sums.
const WIDE: usize = 16;

fn ratio(x: (u64, u64)) -> f64 {
    x.0 as f64 / x.1 as f64
}

fn choose(n: i64, k: i64) -> i128 {
    if k < 0 || k > n { 0 } else { (0..k).fold(1, |c, j| c * (n - j) as i128 / (j + 1) as i128) }
}

/// The key of the deal's streams.
fn streams(spec: &Spec, seed: &[u8; 64]) -> [u8; 64] {
    let mut x = Xof::labelled(b"rime-wider/big-spec").with(&[spec.set]);
    x = x.with(&spec.t.to_le_bytes()).with(&spec.n.to_le_bytes());
    let (head, last) = ([spec.rho2[0], spec.rho2[1], spec.alpha], spec.recentre.unwrap_or((0, 0)));
    for v in head.iter().chain(&spec.noise).chain([&last]) {
        x = x.with(&v.0.to_le_bytes()).with(&v.1.to_le_bytes());
    }
    Xof::labelled(b"rime-wider/big-streams").with(seed).with(&x.digest64()).digest64()
}

/// Runs work on each place below count, on so many threads, and gives the results in order.
fn spread<T: Send>(count: usize, threads: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let part = &|from| (from..count).step_by(threads).map(|x| (x, work(x))).collect::<Vec<_>>();
    let mut all: Vec<(usize, T)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads).map(|from| scope.spawn(move || part(from))).collect();
        handles.into_iter().flat_map(|h| h.join().expect("a thread of the check")).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// Calls each on the set and the rest of the party (from 0) for all sets that hold it, until a call gives false. At
/// 17 of 25 it takes up to 21 GB, and 250 MB for each thread.
pub fn rests(
    row: &Row,
    seed: &[u8; 64],
    u0: Option<&[Int]>,
    party: usize,
    threads: usize,
    each: &(dyn Fn(u64, Rest) -> bool + Sync),
) -> bool {
    let spec = spec(row).expect("a budget");
    let (n, m, l, k) = (row.n, row.n - row.t + 1, row.format.l(), row.format.k());
    let (out, coefficients) = (n - row.signers, 256 * (l + k));
    // Sets of up to m - 1 other parties by size: one of m - 1 names a piece, a smaller one the noise of a group.
    let mut family: Vec<u32> = (0..1u32 << (n - 1)).filter(|v| (v.count_ones() as usize) < m).collect();
    family.sort_by_key(|v| v.count_ones());
    let upto = |size: usize| family.partition_point(|v| v.count_ones() as usize <= size);
    let mut place = vec![0u32; 1 << (n - 1)];
    (0..family.len()).for_each(|x| place[family[x] as usize] = x as u32);
    let mut edges: Vec<Vec<[u32; 2]>> = vec![Vec::new(); n - 1];
    for (v, &set) in family.iter().enumerate() {
        for x in (0..n - 1).filter(|x| set >> x & 1 == 1) {
            edges[x].push([v as u32, place[(set ^ 1 << x) as usize]]);
        }
    }
    let low = (1u64 << party) - 1;
    let whole = |v: u32| (v as u64 & low) | (v as u64 & !low) << 1;
    // The draws.
    let drawn = |x, part: usize| ((ratio(x) * ratio(spec.rho2[part]) * 65536.0).round() as u64, 65536);
    let variances = spec.noise.iter().chain([&spec.alpha]);
    let shapes: Vec<Shape> = variances.map(|&x| Shape::new(drawn(x, 0), drawn(x, 1), l, k)).collect();
    let stream = streams(&spec, seed);
    let draws: Vec<Vec<i16>> = spread(family.len(), threads, |x| {
        let size = family[x].count_ones() as usize;
        let (label, mask) = (if size == m - 1 { b"piece" } else { b"noise" }, whole(family[x]) | 1 << party);
        let (mut blocks, mut value) = (vec![[0; 136]; shapes[size].blocks()], vec![[0; 256]; l + k]);
        let good = [mask, mask ^ 1 << 63].iter().any(|mask| {
            let named = Xof::labelled(b"rime-wider/big").with(&stream).with(label);
            let mut xof = named.with(&mask.to_le_bytes()).finish();
            blocks.iter_mut().for_each(|b| xof.squeeze(b));
            let (one, two) = value.split_at_mut(l);
            shapes[size].sample(&blocks, one, two)
        });
        assert!(good, "two draws of one sample failed");
        value.iter().flatten().map(|&v| i16::try_from(v).expect("a short value")).collect()
    });
    // The weight of a draw in D times the estimate less 2^30 times the share, by its members outside the set.
    let noise: Vec<f64> = spec.noise.iter().map(|&v| ratio(v)).collect();
    let (alpha, centre) = (ratio(spec.alpha), spec.recentre.map(ratio));
    let weights = big::weights(spec.n, spec.t, row.signers as u16, alpha, &noise, centre).0;
    let beta = |s: i64, a: i64| {
        let found = weights.iter().find(|w| (w.0, w.1) == (s, a));
        found.map_or(0, |w| (w.2 * (1u64 << BITS) as f64).round() as i128)
    };
    let scale = glaze::list::scale(row);
    let (d, top) = (scale as i128, m as i64);
    let weight = |size: i64, x: i64| {
        if size < top - 1 {
            return d * beta(size + 1, size - x);
        }
        let held = top - x;
        let groups = (1..top).flat_map(|s| (0..s).map(move |a| (s, a)));
        let omega = groups.map(|(s, a)| beta(s, a) * choose(held - 1, a) * choose(top - held, s - 1 - a));
        d * omega.sum::<i128>() - ((d / held as i128) << BITS)
    };
    // The same weight as a sum over subsets of these members. Sums wrap, and the last value fits.
    let step = |size, j: i64| -> i128 {
        (0..=j).map(|y| (1 - (j - y) % 2 * 2) as i128 * choose(j, y) * weight(size, y)).sum()
    };
    let steps: Vec<Vec<i64>> =
        (0..top).map(|size| (0..=size).map(|j| step(size, j) as i64).collect()).collect();
    let (first, last) = (if out == 0 { 0 } else { upto(out - 1) }, upto(out));
    let parts: Vec<Vec<[i32; WIDE]>> = spread(coefficients / WIDE, threads, |b| {
        let (mut sums, mut above) = (vec![[0i64; WIDE]; last], vec![[0i32; WIDE]; family.len()]);
        for size in 0..m {
            let (from, end) = (if size == 0 { 0 } else { upto(size - 1) }, upto(size));
            above[..from].fill([0; WIDE]);
            for v in from..end {
                above[v] = core::array::from_fn(|c| draws[v][b * WIDE + c] as i32);
            }
            for list in &edges {
                for &[v, w] in &list[..list.partition_point(|e| (e[0] as usize) < end)] {
                    let x = above[v as usize];
                    (0..WIDE).for_each(|c| above[w as usize][c] += x[c]);
                }
            }
            for v in 0..end.min(last) {
                let by = steps[size][family[v].count_ones() as usize];
                (0..WIDE)
                    .for_each(|c| sums[v][c] = sums[v][c].wrapping_add(by.wrapping_mul(above[v][c] as i64)));
            }
        }
        for list in &edges {
            for &[v, w] in &list[..list.partition_point(|e| (e[0] as usize) < last)] {
                let x = sums[w as usize];
                (0..WIDE).for_each(|c| sums[v as usize][c] = sums[v as usize][c].wrapping_add(x[c]));
            }
        }
        let public = |c: usize| u0.map_or(0, |u| (d * beta(0, 0) * u[c / 256][c % 256] as i128) as i64);
        let more: [i64; WIDE] = core::array::from_fn(|c| public(b * WIDE + c).wrapping_add(1 << (BITS - 1)));
        let rest = |x: i64| i32::try_from(-(x >> BITS)).expect("a short rest");
        sums[first..].iter().map(|s| core::array::from_fn(|c| rest(s[c].wrapping_add(more[c])))).collect()
    });
    drop(draws);
    let failed = AtomicBool::new(false);
    spread(last - first, threads, |x| {
        if !failed.load(Ordering::Relaxed) {
            let value = |c: usize| parts[c / WIDE][x][c % WIDE] as i64;
            let rest = (0..l + k).map(|j| core::array::from_fn(|i| value(256 * j + i))).collect();
            let set = ((1 << n) - 1) ^ whole(family[first + x]);
            failed.fetch_or(!each(set, Rest { x: rest, scale }), Ordering::Relaxed);
        }
    });
    !failed.into_inner()
}

/// The count of the rests of all parties in all sets of the row's size, if all pass the key check, for the key of
/// common::big_key.
pub fn all_pass(row: &Row, seed: u8, u0: Option<&[Int]>, threads: usize) -> Option<usize> {
    let (derived, count) = (params::derive(row), AtomicUsize::new(0));
    let passes = |_, rest: Rest| {
        count.fetch_add(1, Ordering::Relaxed);
        key::passes(row, &derived, &rest).is_ok()
    };
    let all = (0..row.n).all(|party| rests(row, &[seed; 64], u0, party, threads, &passes));
    all.then(|| count.into_inner())
}

/// Counts a seed as tried and as passed at each size, from the last one down to the first at which it fails. So a size
/// counts passes and failures on the same seeds. It gives whether none failed.
pub fn tally(counts: &mut [[usize; 2]], check: impl Fn(usize) -> bool) -> bool {
    for (x, [tried, passed]) in counts.iter_mut().enumerate().rev() {
        let pass = check(x);
        (*tried, *passed) = (*tried + 1, *passed + pass as usize);
        if !pass {
            return false;
        }
    }
    true
}
