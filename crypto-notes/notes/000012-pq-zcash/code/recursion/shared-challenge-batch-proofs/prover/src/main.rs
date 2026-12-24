//! Arguments: d3 d4 t caps e g kap t2 e2 n groups s defectors defect_step seeded shuffle seed. Counts go to stdout, times to stderr.
use shared_batch::{batch::*, client::*, common::*};
fn main() { let a: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    if a.len() != 17 { eprintln!("usage: shared_batch d3 d4 t caps e g kap t2 e2 n groups s defectors defect_step seeded shuffle seed"); std::process::exit(2); }
    let p = Par { d3: a[0], d4: a[1], t: a[2], cp: a[3], e: a[4], g: a[5] as u32, kap: a[6], t2: a[7], e2: a[8], s0: a[11], gmax: 128, seeded: a[14] == 1, shuffle: a[15] == 1 }; let (n, ng) = (a[9], a[10]); let (nd, ds) = (a[12], a[13]);
    println!("{:?} n={} G={} k={} N={} rate bits={:.3} query bits={:.1}; oracle rate bits={:.2}", p, n, ng, p.k(), p.n(), (p.n() as f64 / p.k() as f64).log2(), p.t as f64 * (p.n() as f64 / (p.k() + 2 * p.s0) as f64).log2(), ((p.t2 * 3usize.pow(p.e2 as u32)) as f64).log2() - p.kap as f64);
    fr(); shared_batch::block::mats(); let mut st = Stats::default(); let (mut cl, mut caps) = (vec![], vec![]);
    for i in 0..n { let (z, x) = witness(&p, &[i as u64, 1, 2, 3]); let t = Instant::now(); let (c, k) = Client::new(p, x, z, [i as u64, 7, 7, a[16] as u64], None); st.client_s[0] += t.elapsed().as_secs_f64(); cl.push(c); caps.push(k); }
    let pfs = run_retry(&p, &mut cl, &caps, ng, true, &|i, r| i < nd && r >= ds, true, &|_, _, _| (), &mut st);
    for pf in &pfs { let mut best = 1e9f64; let mut k = Calls::default(); let mut r = None; for _ in 0..3 { k = Calls::default(); let t = Instant::now(); r = verify(&p, pf, &mut k); best = best.min(t.elapsed().as_secs_f64()); }
      eprintln!("verify (min of 3) {:.3}s", best); println!("G={} accepted {:?} {:?} total {}", pf.ng, r.map(|v| v.len()), k, k.leaf + k.column + k.per_slot_tr + k.shared + k.oracles + k.f_clear + k.pin_xof); }
    eprintln!("client ms/step {:?} total {:.0}", st.client_s.map(|x| (x * 1e3 / n as f64).round()), st.client_s.iter().sum::<f64>() * 1e3 / n as f64);
    println!("upload {} B", st.up); eprintln!("aggregator native: {:.2} ms/leaf + {:.1} ms/batch without grinding; grinding {:.1} ms for {} tries", st.agg_leaf_s * 1e3 / n as f64, st.agg_shared_s * 1e3, st.grind_s * 1e3, st.tries);
    eprintln!("{}", std::fs::read_to_string("/proc/self/status").unwrap_or_default().lines().find(|l| l.starts_with("VmHWM")).unwrap_or("")); }
