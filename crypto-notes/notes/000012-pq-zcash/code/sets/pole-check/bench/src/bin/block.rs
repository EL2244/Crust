// args: VALUES LOG_H LOG_V0 LOG_V1 B_U. Times the work of a block other than the probes, the right side and the
// insertions:
// sorting the 32-byte values and building R_t (N1, N2), sorting the records and building J_t (N1, N2),
// and comparing four probes per value with D (G2 to G4). Prints the fastest of three passes.
#![allow(dead_code)]
include!("../field.rs");
include!("../tree.rs");
fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    if a.len() != 5 || a[0] < 2 {
        eprintln!("usage: block VALUES LOG_H LOG_V0 LOG_V1 B_U");
        std::process::exit(2)
    }
    let (n, lh, l0, l1, bu) = (a[0], a[1], a[2], a[3], a[4]);
    let (h, depth, rb) = (1usize << lh, (n - 1).ilog2() + 1, (1 + lh + l0 + bu + 7) / 8);
    let t0 = 1u64 << (11 + bu);
    let mut g = R(1);
    let mut best = [f64::MAX; 5];
    let (mut dup, mut busy, mut same) = (0, 0, true);
    for _ in 0..3 {
        let vals: Vec<[u64; 4]> = (0..n).map(|_| [g.n(), g.n(), g.n(), g.n()]).collect();
        // about one row in 15 has a term
        let d: Vec<u64> = (0..h + 256).map(|_| if g.n() % 15 == 0 { t0 | g.n() & (t0 - 1) } else { 0 }).collect();
        let f = |e: &[u64; 4], l: usize| {
            (e[l] as usize & (h - 1), (e[l] >> lh) & ((1 << [l0, l1][l]) - 1), e[2] & ((1 << bu) - 1))
        };
        let mut tm = [0.0; 5];
        let t = Instant::now();
        let mut v = vals.clone();
        v.sort_unstable();
        dup += v.windows(2).filter(|w| w[0] == w[1]).count();
        tm[0] = t.elapsed().as_secs_f64();
        let t = Instant::now();
        let mut items = vec![0u8; 64 * n]; // value, range and exceptions, padded to one block
        for (o, e) in items.chunks_mut(64).zip(&v) {
            for j in 0..4 {
                o[8 * j..8 * j + 8].copy_from_slice(&e[j].to_le_bytes())
            }
            o[32] = 1
        }
        let r = root(many::<64>(0, &items), depth);
        tm[1] = t.elapsed().as_secs_f64();
        let t = Instant::now();
        let mut rec: Vec<u128> = v
            .iter()
            .map(|e| {
                let (x, y, u) = f(e, 0);
                ((y as u128) << lh | x as u128) << bu | u as u128
            })
            .collect();
        rec.sort_unstable();
        dup += rec.windows(2).filter(|w| w[0] >> bu == w[1] >> bu).count();
        tm[2] = t.elapsed().as_secs_f64();
        let t = Instant::now();
        let cb = if rb == 8 { 128 } else { 192 }; // a chunk of 16 records, padded to whole blocks
        let mut ch = vec![0u8; (n + 15) / 16 * cb];
        for (i, q) in rec.iter().enumerate() {
            let o = i / 16 * cb + i % 16 * rb;
            ch[o..o + rb].copy_from_slice(&q.to_le_bytes()[..rb])
        }
        let lv = if rb == 8 { many::<128>(0, &ch) } else { many::<192>(0, &ch) };
        same &= lv[..32] == one(0, &ch[..cb]);
        let j = root(lv, depth - 4);
        tm[3] = t.elapsed().as_secs_f64();
        let t = Instant::now();
        for i in 0..n {
            if i + 16 < n {
                pf(&d[f(&v[i + 16], 0).0]);
                pf(&d[f(&v[i + 16], 1).0])
            }
            for l in 0..2 {
                let (x, y, u) = f(&v[i], l);
                let p = t0 | (y & 2047) << bu | u;
                for z in 0..2 {
                    let s = d[x + z];
                    busy += (s >> bu == p >> bu) as usize + (s == p) as usize
                }
            }
        }
        tm[4] = t.elapsed().as_secs_f64();
        same &= many::<64>(0, &items[..64])[..] == one(0, &items[..64]) && r != j;
        for k in 0..5 {
            best[k] = best[k].min(tm[k] * 1e9 / n as f64)
        }
    }
    println!(
        "block n={} sort values {:.0} R_t {:.0} sort records {:.0} J_t {:.1} rules {:.1} total {:.0} ns/value; batched hash equals keyed BLAKE3 {}; clashes in the block {}, tag matches {}",
        n,
        best[0],
        best[1],
        best[2],
        best[3],
        best[4],
        best.iter().sum::<f64>(),
        same,
        dup,
        busy
    );
    assert!(same);
}
