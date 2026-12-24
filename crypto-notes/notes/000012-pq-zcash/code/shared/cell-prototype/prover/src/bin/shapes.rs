//! shapes nb,rows,lanes,zk,ns,bin BLOCKS GRIND LEVELS [pin]: parameter sets with at least BLOCKS blocks and 132 bits a round.
//! Each level takes the fewest queries for its depth. Printed are the sets that no other beats in bytes, calls and hashing by the prover.
use prover::circuit::*;
use rayon::prelude::*;

/// bits of level l alone
fn level_bits(s: &Shape, l: usize) -> f64 {
    let mut u = s.clone();
    for (i, v) in u.lv.iter_mut().enumerate() { if i != l { (v.t, v.d, v.g) = (1000, lg(s.dim(i)).saturating_sub(5), 0); } }
    if l + 1 < u.lv.len() { u.pin = None; }
    u.bits()
}
fn fewest(s: &mut Shape, l: usize, most: usize) -> bool {
    let least = (s.dim(l) + 2).div_ceil(1 << s.lv[l].d).max(2);
    (least..=most).any(|t| { s.lv[l].t = t; level_bits(s, l) >= 132. })
}
/// the pinned last level: fewest queries for rho seeds, with the best threshold
fn pinned(s: &mut Shape, rho: usize, mm: usize) -> bool {
    let l = s.lv.len() - 1;
    (2..=64).any(|t| {
        s.lv[l].t = t;
        let (n, lo) = (t << s.lv[l].d, s.nfin + 3 * rho - 2);
        s.pin = Some(Pin { rho, a: lo, mm });
        if n < 1 << s.mp() { return false; }
        (lo..n.min(lo + 400)).any(|a| { s.pin = Some(Pin { rho, a, mm }); level_bits(s, l) >= 132. })
    })
}
fn cost(s: &Shape) -> (usize, usize) {
    let count = |s: &Shape| { let mut c = Cx::native(); prover::verify::verify_in(&mut c, &Circuit::empty(s), Default::default(), &Default::default(), &[]); c.n };
    let least = if s.bin == 0 { count(&Shape { bin: 2, ..s.clone() }).read } else { count(s).read };
    (8 * least + 6 * s.slack(), count(s).hash)
}
/// hash calls in the prover's commitments, in thousands
fn work(s: &Shape) -> usize { s.lv.iter().enumerate().map(|(l, v)| (v.t << v.d) * (1 + if l == 0 { s.rows + 11 * s.zk as usize } else { 3 << v.k } / 8)).sum::<usize>() / 1000 }
fn show(s: &Shape) -> String {
    let lv: Vec<String> = s.lv.iter().map(|v| format!("{},{},{},{}", v.k, v.d, v.t, v.g)).collect();
    let pin = s.pin.map_or(String::new(), |p| format!("/{},{},{}", p.rho, p.a, p.mm));
    format!("{},{},{},{},{},{},{},{}{pin}", s.nb, s.rows, s.lanes, s.zk as u8, s.ns, s.bin, s.nfin, lv.join(","))
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize| -> usize { a[i].parse().unwrap() };
    let (blocks, g, levels, pin) = (num(1), num(2) as u32, num(3), a.len() > 4);
    let head = Shape::parse(&format!("{},1,6,12,2,0@1", a[0]));
    let k0 = lg(head.rows);
    let mut ks = vec![vec![k0]];
    for _ in 1..levels { ks = ks.iter().flat_map(|k| (3..=5).map(move |x| [&k[..], &[x]].concat())).collect(); }
    let mut todo = vec![];
    for k in ks {
        let mut s = Shape { lv: k.iter().map(|&k| Level { k, d: 12, t: 2, g }).collect(), ..head.clone() };
        let unit = if s.wide() { 2048 } else { 1 };
        let step = 1 << (s.m(0) - s.m(levels - 1));
        let need = (blocks.next_multiple_of(unit) << s.lo()).div_ceil(step);
        for mm in if pin { 2..=5 } else { 0..=0 } {
            s.nfin = need.next_multiple_of(1 << mm);
            if s.nfin > 1 << s.m(levels - 1) || s.cap() % unit > 0 || mm >= s.m(levels - 1) { continue; }
            // depths for each level with the fewest queries
            let mut v = vec![s.clone()];
            for l in 0..levels - pin as usize {
                let most = if s.zk && l == 0 { 63 } else { 512 };
                let ds = if s.wide() && l == 0 { 9..=12 } else { 6..=15 };
                v = v.iter().flat_map(|s| ds.clone().filter_map(move |d| { let mut u = s.clone(); u.lv[l].d = d; fewest(&mut u, l, most).then_some(u) })).collect();
            }
            todo.extend(v.into_iter().map(|s| (s, mm)));
        }
    }
    let mut last = std::collections::HashMap::new();
    let mut all = vec![];
    for (s, mm) in todo {
        if !pin { all.push(s); continue; }
        let key = (s.nfin, s.lv.iter().map(|v| v.k).collect::<Vec<_>>(), mm);
        let ends: &Vec<(Level, Pin)> = last.entry(key).or_insert_with(|| {
            let grid: Vec<(usize, usize)> = (7..=14).flat_map(|d| (8..=120).map(move |r| (d, r))).collect();
            let mut best = std::collections::BTreeMap::new();
            let found: Vec<(Level, Pin)> = grid.par_iter().filter_map(|&(d, rho)| { let mut u = s.clone(); u.lv[levels - 1].d = d; pinned(&mut u, rho, mm).then(|| (u.lv[levels - 1], u.pin.unwrap())) }).collect();
            for e in found { best.entry((e.0.d, e.0.t)).or_insert(e); }
            best.into_values().collect()
        });
        for (l, p) in ends { let mut u = s.clone(); u.lv[levels - 1] = *l; u.pin = Some(*p); all.push(u); }
    }
    std::panic::set_hook(Box::new(|_| {}));
    let valid = |s: &Shape| std::panic::catch_unwind(|| s.check()).is_ok() && s.bits() >= 132.;
    // a cheap estimate of the bytes orders the sets, and the six best of each list of level (k, d) are counted exactly
    let guess = |s: &Shape| s.lv.iter().enumerate().map(|(l, v)| v.t * (if l == 0 { s.rows + 11 * s.zk as usize } else { 3 << v.k } + 4 * v.d + 3 * (v.d / 3) * (s.bin == 0) as usize)).sum::<usize>() + s.pin.map_or(3 * s.nfin, |p| s.k1() + s.k2() + 3 * (s.nfin >> p.mm));
    all.retain(valid);
    all.sort_by_key(guess);
    let mut seen = std::collections::HashMap::new();
    all.retain(|s| { let n = seen.entry(s.lv.iter().map(|v| (v.k, v.d)).collect::<Vec<_>>()).or_insert(0); *n += 1; *n <= 6 });
    let mut r: Vec<_> = all.par_iter().map(|s| (cost(s), work(s), s)).collect();
    r.sort_by_key(|x| (x.0, x.1));
    for (i, x) in r.iter().enumerate() {
        if r[..i].iter().any(|y| y.0 .1 <= x.0 .1 && y.1 <= x.1) { continue; }
        // spend no more grinding than the bound needs
        let mut s = x.2.clone();
        for l in 0..levels { while s.lv[l].g > 0 { s.lv[l].g -= 1; if s.bits() < 132. { s.lv[l].g += 1; break; } } }
        println!("{} {:.2} bits, {} blocks, {} B, {} calls, work {}", show(&s), s.bits(), s.cap(), x.0 .0, x.0 .1, x.1);
    }
}
