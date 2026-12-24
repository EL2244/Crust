//! [REPS=n] [SHAPE=..] bench wide|narrow64|narrow32|narrow16 PAYMENTS: merges real wallet proofs (scale S, two inputs, two outputs, two signature checks) on one core, under a registry with all twelve wallet circuits.
//! The wallet proofs are kept in the temporary folder; REPS=0 only makes them, on all cores. Each line gives sizes, then times after a bar.
use merge::*; use payment::{leaf::*, sample::*}; use std::time::Instant;
fn median(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] } fn least(v: &[f64]) -> f64 { v.iter().copied().fold(1e9, f64::min) }
extern "C" { fn mallopt(k: i32, v: i32) -> i32; fn malloc_trim(n: usize) -> i32; }
fn main() { unsafe { mallopt(-8, 1); mallopt(-4, 0); mallopt(-1, -1); } // one heap that keeps its pages between proofs
    let a: Vec<String> = std::env::args().collect(); let (mut cfg, n) = (Config::of(&a[1]), a[2].parse::<usize>().unwrap()); let reps = std::env::var("REPS").map_or(3, |s| s.parse().unwrap()); if let Ok(s) = std::env::var("SHAPE") { cfg.merge = s.leak(); }
    let (p, mut id) = (params(Scale::S, Signing::default()), 0); let cs: Vec<(&str, Vec<_>)> = all_classes(Scale::S).into_iter().map(|(sh, v)| (sh, v.iter().map(|c| { id += 1; setup_id(&p, c, &narrow::circuit::Shape::parse(sh), id).0 }).collect())).collect();
    let t = Tower::new(cs.iter().map(|(sh, v)| v.iter().map(|c| wallet::circuit(sh, c)).collect()).collect(), &cfg); let (ci, file) = (&cs[0].1[0], format!("{}/wallets-{:016x}-{n}", std::env::temp_dir().display(), t.r.key[0]));
    let l = wallet::load(&file).filter(|l| l.len() == n).unwrap_or_else(|| { let s = Sample::new(Scale::S, Signing::default(), 2, 2, n); let l = wallet::prove(&t, ci, n, |i| witness(&p, &Class { ins: 2, outs: 2, bus: false }, ci, &s.jobs[i].1).0); wallet::store(&file, &l); l }); if reps == 0 { return; }
    println!("registry: {} circuits; calls used by the merges {}", t.r.c.iter().flatten().count(), (1..256).filter(|i| t.r.node[*i].is_some()).map(|i| format!("{}/{}", t.r.n[i].hash, t.circuit(i).sh.cap() - 1)).collect::<Vec<_>>().join(" "));
    rayon::ThreadPoolBuilder::new().num_threads(std::env::var("THREADS").map_or(1, |s| s.parse().unwrap())).build().unwrap().install(|| {
    let check = |s: &Stamp| { let (e, act) = (s.encode(), s.active()); median((0..4 * reps + 1).map(|_| { let x = Instant::now(); assert!(t.verify(&e, &act)); x.elapsed().as_secs_f64() * 1e3 }).collect()) };
    let calls = |s: &Stamp| prover::verify::verify(t.circuit(s.agg.id), &[1, 0, 0, 0, 0, 0, 0, 0], &s.agg.proof).1;
    let show = |name: &str, s: &Stamp, v: &[f64]| { let (c, m, u) = (t.circuit(s.agg.id), &t.r.n[s.agg.id], calls(s));
        println!("{name}: height {}, calls {} of {}, bits {:.2}, {} B; its verifier: calls {}, glue words {} | {}check {:.1} ms", s.height(), m.hash, c.sh.cap() - 1, c.sh.bits(), s.encode().len(), u.hash, u.aux, if v.is_empty() { String::new() } else { format!("prove median {:.0} ms, least {:.0} ms; ", 1e3 * median(v.to_vec()), 1e3 * least(v)) }, check(s)); };
    show("wallet proof", &l[0], &[]);
    let kb = |k: &str| -> f64 { std::fs::read_to_string("/proc/self/status").unwrap().lines().find(|l| l.starts_with(k)).unwrap().split_whitespace().nth(1).unwrap().parse().unwrap() };
    unsafe { malloc_trim(0); } std::fs::write("/proc/self/clear_refs", "5").unwrap(); let (before, ch) = (kb("VmRSS"), l.iter().take(cfg.first[0]).collect::<Vec<_>>());
    let one = t.step(t.ids.first[0], &ch).unwrap(); let mem = (kb("VmHWM") - before) * 1024. / 1e9; let mut parts = vec![vec![]; 3];
    let (mut first, mut upper, mut all, mut root) = (vec![], vec![], vec![], None);
    for r in 0..=reps { let x = Instant::now(); root = t.merge(0, &l, |id, s| if r > 0 { if id == t.ids.upper { upper.push(s) } else { first.push(s); let v = prover::prove::LAPS.take(); let sum = |k: &[&str]| v.iter().filter(|x| k.is_empty() || k.contains(&x.0)).map(|x| x.1).sum::<f64>(); for (p, x) in parts.iter_mut().zip([s - sum(&[]), sum(&["top", "low", "commit0"]), sum(&["skip", "H"])]) { p.push(x); } } }); if r > 0 { all.push(x.elapsed().as_secs_f64()); } }
    let mut s = root.unwrap(); show("first merge", &one, &first);
    println!("  its parts | memory {mem:.2} GB; {}", ["witness", "level-0 commitment", "skip round (W2, W3)"].iter().zip(parts).map(|(n, p)| format!("{n} median {:.0} ms, least {:.0} ms", 1e3 * median(p.clone()), 1e3 * least(&p))).collect::<Vec<_>>().join("; "));
    if !upper.is_empty() { show("upper merge", &s, &upper); }
    let (mean, mut close) = (all.iter().sum::<f64>() / reps as f64, 0.); println!("{n} payments merged | mean {:.1} ms per payment, median {:.1}, least {:.1}", 1e3 * mean / n as f64, 1e3 * median(all.clone()) / n as f64, 1e3 * least(&all) / n as f64);
    for id in t.closing() { let mut v = vec![]; let mut o = None; for _ in 0..=reps { let x = Instant::now(); o = t.step(id, &[&s]); v.push(x.elapsed().as_secs_f64()); } s = o.unwrap(); close += median(v[1..].to_vec()); show(if id == t.ids.last { "final proof" } else if id == t.ids.wrap { "wrap" } else { "down" }, &s, &v[1..]); }
    println!("from the last merge to the final proof | {:.2} s, in all {:.1} ms per payment", close, 1e3 * (mean + close) / n as f64);
    }); }
