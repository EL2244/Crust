//! Times the wide prover and verifier on the batches of Section J. Arguments: the number of runs, then batches as kind:n:shape.
use std::time::Instant;
use wide::{merge::*, prove::*, transcript::*, verify::*};
fn main() { let a: Vec<String> = std::env::args().collect(); let runs: u64 = a.get(1).and_then(|x| x.parse().ok()).filter(|&r| r > 0).expect("usage: wide RUNS KIND:N:SHAPE .."); keep_memory();
    let tr = Transcript::new(Tweaks { tier: 1, shape: 1 }, [1; 4]); let t = Instant::now(); let n: u64 = (0..40).map(|i| tr.grind(&[i], 22).unwrap() + 1).sum(); let g = t.elapsed().as_secs_f64() * 1e9 / n as f64;
    let d = vec![7; 8 << 20]; let t = Instant::now(); let n = wide::circuit::digest(&d).1; println!("grinding trial {g:.1} ns, call of the description chain {:.0} ns", t.elapsed().as_secs_f64() * 1e9 / n as f64); drop(d);
    for b in &a[2..] { let p: Vec<&str> = b.split(':').collect(); let (kind, n) = (p[0], p[1].parse().unwrap());
        let m = Merge::new(wallet_circuit(&wallet_shape(kind)), n, p[2].parse().unwrap()); let c = m.circuit(); let proofs = wallet_proofs(m.wallet(), WALLET, 3);
        // each run takes the three proofs in another order, so that the challenges and nonces differ
        let tables: Vec<_> = (0..3).map(|s| { let (w, a) = m.witness(&(0..n).map(|i| &proofs[(i + s) % 3]).collect::<Vec<_>>()).unwrap(); (table(c, &w), a) }).collect();
        let before = resident(); let mut pr = Prover::new(c); let (mut tp, mut tg, mut tv, mut td, mut steps, mut last) = (vec![], vec![], vec![], vec![], vec![], None);
        for r in 0..=runs { let (mut t, mut agg) = tables[r as usize % 3].clone(); let s = Instant::now(); agg.proof = pr.prove(&m.desc.digest, c, &mut t).unwrap(); let e = s.elapsed().as_secs_f64();
            let s = Instant::now(); let v = verify(&m.desc, &t.x, &agg.proof).unwrap(); let f = s.elapsed().as_secs_f64(); let s = Instant::now(); assert!(m.decide(&agg.acc)); let g = s.elapsed().as_secs_f64();
            assert!(m.statement(&agg.stmt, &agg.acc) == t.x); if r > 0 { tp.push(e); tg.push(pr.grinding()); tv.push(f); td.push(g); steps.push(pr.times.clone()); } last = Some((v, agg.proof.len())); }
        let (v, words) = last.unwrap(); let t = &tables[0].0; let mem = resident() - before + (8 * t.w.len() + 384 * t.a.len() + 32 * c.entries()) as f64 / 1e6;
        println!("{n} {kind}: shape {} prove {:.3} s grinding {:.4} s verify {:.1} ms calls {} bytes {} memory {:.0} MB products {} accumulated claim {:.1} ms steps: {}", c.shape.id, med(tp), tg.iter().sum::<f64>() / runs as f64, med(tv) * 1e3, v.calls, 8 * words, mem, v.products, med(td) * 1e3,
            (0..steps[0].len()).map(|i| format!("{} {:.1} ms", steps[0][i].0, med(steps.iter().map(|s| s[i].1).collect()) * 1e3)).collect::<Vec<_>>().join("; ")); } }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
/// resident memory in MB
fn resident() -> f64 { std::fs::read_to_string("/proc/self/statm").unwrap().split(' ').nth(1).unwrap().parse::<f64>().unwrap() * 4096. / 1e6 }
