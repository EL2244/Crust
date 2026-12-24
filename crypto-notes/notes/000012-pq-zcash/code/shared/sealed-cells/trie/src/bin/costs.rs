//! Sizes, hash counts and times of the trie: costs fit|synthetic|holder|growth|flood [LOG2_KEYS].
//! Lines that end in "us" or "s" are times on one core.
use base::Rng;
use sc_trie::*;
use std::time::Instant;

fn fresh(g: &mut Rng, n: usize) -> Vec<Dg> {
    (0..n).map(|_| g.dg()).collect()
}

/// 2^lg uniform keys, loaded in 256 sorted batches, and the time spent on sorting and hashing.
fn load(lg: usize) -> (Holder, f64) {
    let (mut g, mut drawing) = (Rng::new(1), 0.);
    let start = Instant::now();
    let h = Holder::load_batches(64, 8, &mut |i| {
        let t = Instant::now();
        let mut keys = fresh(&mut g, 1 << (lg - 8));
        keys.iter_mut().for_each(|k| k[3] = k[3] >> 8 | (i as u64) << 56);
        drawing += t.elapsed().as_secs_f64();
        sorted(&keys)
    });
    (h, start.elapsed().as_secs_f64() - drawing)
}

fn micros(n: usize, f: impl FnOnce()) -> f64 {
    let t = Instant::now();
    f();
    t.elapsed().as_secs_f64() * 1e6 / n as f64
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.total_cmp(b));
    v[v.len() / 2]
}

/// Least-squares line through (x, y).
fn line(p: &[(f64, f64)]) -> (f64, f64) {
    let n = p.len() as f64;
    let (mx, my) = (p.iter().map(|q| q.0).sum::<f64>() / n, p.iter().map(|q| q.1).sum::<f64>() / n);
    let a = p.iter().map(|q| (q.0 - mx) * (q.1 - my)).sum::<f64>() / p.iter().map(|q| (q.0 - mx).powi(2)).sum::<f64>();
    (a, my - a * mx)
}

/// Checks a witness, and returns hashes and the median time per nullifier.
fn checked(old: &Dg, keys: &[Dg], w: &Witness) -> (f64, f64) {
    let mut c = Check::new(old, keys);
    assert!(w.top.as_ref().is_none_or(|t| c.top(t)) && w.parts.iter().all(|p| c.part(p)));
    let new = c.new_root().unwrap();
    let hashes = count(|| assert_eq!(check(old, &new, keys, w), Verdict::Valid)).1;
    let runs = (0..5).map(|_| micros(keys.len(), || assert_eq!(check(old, &new, keys, w), Verdict::Valid))).collect();
    (hashes as f64 / keys.len() as f64, median(runs))
}

fn fit(lg: usize) {
    let (h, secs) = load(lg);
    println!("real trie of 2^{lg} keys: {:.1} bytes per key", h.bytes() as f64 / h.len() as f64);
    println!("loading: {:.2} us", secs * 1e6 / h.len() as f64);
    let (mut g, mut points) = (Rng::new(2), vec![]);
    for n in [150usize, 500, 1500, 5000, 15000, 50000, 150000] {
        let rounds = (30000 / n).max(1);
        let bytes: usize = (0..rounds).map(|_| h.witness(&fresh(&mut g, n)).len()).sum();
        let (x, y) = ((h.len() as f64 / n as f64).log2(), bytes as f64 / (n * rounds) as f64);
        println!("n {n}: log2(N/n) {x:.2}, {y:.1} bytes per nullifier");
        points.push((x, y));
    }
    let (a, b) = line(&points);
    println!("fit: {a:.2} log2(N/n) {b:+.1}");
}

/// Year 10 has 4.2 million blocks of 75 s.
fn synthetic_paths() {
    let (mut g, mut points) = (Rng::new(3), vec![]);
    for years in [1u64, 10] {
        for n in [150usize, 1500, 15000, 150000, 500000] {
            let (blocks, rounds) = (years * 420_768, (15000 / n).max(1));
            let (mut bytes, mut hashes, mut times) = (0, 0., vec![]);
            for r in 0..rounds {
                let keys = fresh(&mut g, n);
                let (old, w) = synthetic(blocks * n as u64, &keys, r as u64 + 1000 * years + n as u64);
                let c = checked(&old, &keys, &w);
                (bytes, hashes) = (bytes + w.len(), hashes + c.0);
                times.push(c.1);
            }
            let (x, y) = ((blocks as f64).log2(), bytes as f64 / (n * rounds) as f64);
            println!("year {years}, n {n}: log2(N/n) {x:.2}, {y:.1} bytes and {:.1} hashes per nullifier", hashes / rounds as f64);
            println!("year {years}, n {n}: checking {:.1} us", median(times));
            points.push((x, y));
        }
    }
    let (a, b) = line(&points);
    println!("fit: {a:.2} log2(N/n) {b:+.1}");
}

/// A holder's work for a block: entry to the mempool, one template, the witness and the filing.
fn holder(lg: usize) {
    let (mut h, _) = load(lg);
    let mut g = Rng::new(4);
    // At 2^26 keys, n = 16 has the ratio N/n of year 10.
    for n in [16usize, 150, 1500, 15000, 150000] {
        let mut t: [Vec<f64>; 6] = Default::default();
        let mut hashes = [0; 4];
        let rounds = if n < 100 { 999 } else { 9 };
        for _ in 0..rounds {
            let keys = fresh(&mut g, n);
            let mut w = Witness::default();
            let mut stage = |i: usize, f: &mut dyn FnMut()| {
                let (us, k) = count(|| micros(n, f));
                t[i].push(us);
                hashes[i] += k;
            };
            stage(0, &mut || keys.iter().for_each(|k| assert!(h.enter(k))));
            stage(1, &mut || assert!(h.root_after(&keys).is_some()));
            stage(2, &mut || w = h.witness(&keys));
            let old = h.root();
            stage(3, &mut || assert!(h.apply(&keys)));
            t[4].push(checked(&old, &keys, &w).1);
            // Rewinding one block and making its witness again, with nothing cached.
            t[5].push(micros(n, || {
                h.undo(&keys);
                assert!(h.witness(&keys) == w);
            }));
            assert!(h.apply(&keys));
        }
        let per = hashes.map(|k| format!("{:.1}", k as f64 / (n * rounds) as f64)).join(", ");
        println!("n {n}: hashes per nullifier for entry, template, witness, filing: {per}");
        let m = t.map(median);
        let all = m[0] + m[1] + m[2] + m[3];
        println!("n {n}: entry {:.1}, template {:.1}, witness {:.1}, filing {:.1}, in all {all:.1} us", m[0], m[1], m[2], m[3]);
        println!("n {n}: checking {:.1}, rewinding and remaking a witness {:.1} us", m[4], m[5]);
    }
    println!("after these blocks: {:.1} bytes per key", h.bytes() as f64 / h.len() as f64);
}

/// Bytes per key as a trie grows from 2^lg to 2^(lg+1) keys by blocks.
fn growth(lg: usize) {
    let (mut h, _) = load(lg);
    let (mut g, mut range) = (Rng::new(5), (f64::MAX, 0f64));
    while h.len() < 2 << lg {
        assert!(h.apply(&fresh(&mut g, 1 << (lg - 6))));
        let b = h.bytes() as f64 / h.len() as f64;
        range = (range.0.min(b), range.1.max(b));
    }
    println!("growing from 2^{lg} keys to twice that: {:.1} to {:.1} bytes per key", range.0, range.1);
}

/// Case N4 of E.7.
fn flood() {
    let (mut h, _) = load(21);
    let mut g = Rng::new(6);
    let chain: Vec<Vec<Dg>> = (0..128).map(|_| fresh(&mut g, 1500)).collect();
    chain.iter().for_each(|b| assert!(h.apply(b)));
    let two = fresh(&mut g, 2);
    for below in [0, 1, 128] {
        let t = Instant::now();
        let (w, k) = count(|| h.witness_below(&chain[128 - below..], &two));
        println!("two nullifiers, parent {below} below the tip: {} bytes, {k} hashes", w.len());
        println!("two nullifiers, parent {below} below the tip: {:.4} s", t.elapsed().as_secs_f64());
    }
    // 7,500 pairs of keys that differ in the last bit only, against 15,000 uniform keys.
    let honest = fresh(&mut g, 15000);
    let pairs: Vec<Dg> = fresh(&mut g, 7500).iter().flat_map(|k| [*k, [k[0] ^ 1, k[1], k[2], k[3]]]).collect();
    for (name, keys) in [("15,000 uniform keys", honest), ("7,500 pairs", pairs)] {
        let (old, w) = (h.root(), h.witness(&keys));
        println!("{name}: checking takes {:.0} hashes", checked(&old, &keys, &w).0 * keys.len() as f64);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let lg = args.get(2).map_or(26, |s| s.parse().unwrap());
    match args.get(1).map(|s| s.as_str()) {
        Some("fit") => fit(lg),
        Some("synthetic") => synthetic_paths(),
        Some("holder") => holder(lg),
        Some("growth") => growth(lg),
        Some("flood") => flood(),
        _ => eprintln!("costs fit|synthetic|holder|growth|flood [LOG2_KEYS]"),
    }
}
