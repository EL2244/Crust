use reproof::{circuit::*, reprove::*}; use std::time::Instant;
/// Peak resident memory of the process, in MB.
fn peak() -> f64 { let s = std::fs::read_to_string("/proc/self/status").unwrap(); s.lines().find(|l| l.starts_with("VmHWM")).unwrap().split_whitespace().nth(1).unwrap().parse::<f64>().unwrap() * 1.024e-3 }
/// reprove (id:k:child:cb:depth:SHAPE)*  -- every type: base proof, then a step with one child and with all slots filled
fn main() { let a: Vec<String> = std::env::args().skip(1).collect(); let ty = parse(&a.iter().map(|s| &s[..]).collect::<Vec<_>>()); let reps = std::env::var("REPS").map_or(9, |s| s.parse().unwrap());
    let ms = |t: Instant| t.elapsed().as_secs_f64() * 1e3; let median = |v: &mut Vec<f64>| { v.sort_by(f64::total_cmp); v[v.len() / 2] };
    let t = Instant::now(); let s = setup(ty.clone(), Par::real()); assert!(production(&s)); println!("setup {:.0} ms dims {:?}", ms(t), s.dm);
    for (i, t) in &ty { println!("id {} bits {:.2} cap {} used {:?} nnz {}", i, t.sh.bits(), t.sh.cap() - t.sh.zb() - 1, s.r.n[*i], s.r.c[*i].as_ref().unwrap().nnz()); }
    for (i, t) in &ty { for n in [1, 2] { if n > t.k || std::env::var("ONLY").map_or(false, |s| s != i.to_string()) { continue; } let b = prove_base(&s, t.child, &App::default()).unwrap(); assert!(check(&s, &b));
        let (mut p, mut v, mut d, mut mx, mut cb) = (vec![], vec![], vec![], 0, 0); let mut cn = Count::default();
        for r in 0..reps { let t0 = Instant::now(); let mut hk = Hook::default(); if std::env::var("TRUE").is_ok() && t.sh.zk { hk = true_coins(&s, *i); cb = 8 * (hk.coins.len() + hk.dbg.pool.len()); d.push(ms(t0)); }
            let t0 = Instant::now(); let o = step_hook(&s, *i, &vec![&b; n], &App::default(), &fresh(), &mut hk, r + 1 == reps).unwrap(); p.push(ms(t0));
            let t0 = Instant::now(); let mut c = Cx::native(); assert_eq!(check_parts(&s, &o, &mut c), (true, true)); v.push(ms(t0)); let m = o.bytes() + 32 * c.unsent; assert!(r == 0 || m == mx); mx = m; cn = c.n; }
        if cb > 0 { let m = median(&mut d); println!("true coins {} B in {:.0} ms, {:.1} MB/s", cb, m, cb as f64 / m / 1e3); }
        // in a ternary tree, one in four groups of three index bits sends one digest fewer
        let mean = mx - if t.sh.bin > 0 { 0 } else { t.sh.lv.iter().map(|l| 8 * l.t * (l.d / 3)).sum() };
        println!("id {} inputs {} step {:.0} ms check {:.1} ms bytes {} in the mean, {} at most; check {:?}", i, n, median(&mut p), median(&mut v), mean, mx, cn); } }
    println!("peak memory {:.0} MB", peak());
    if std::env::var("PADS").is_ok() { let u = setup(ty.clone(), Par { hide: false, ..Par::real() }); for (i, t) in &ty { if t.sh.zk && t.k > 0 { println!("id {} hash calls for padding {}", i, s.r.n[*i].hash - u.r.n[*i].hash); } } } }
