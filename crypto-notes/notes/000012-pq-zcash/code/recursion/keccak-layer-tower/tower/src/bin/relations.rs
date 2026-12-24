//! relations: times right and pull for the circuits of the test case. Set RAYON_NUM_THREADS=1 for one thread.
use std::time::Instant;
use tower::{blake2s::*, field::*, relation::Layered, trace::Trace};

fn random(n: usize, f: &Gf) -> Vec<El> {
    (1..=n as u128).map(|x| x.wrapping_mul(0x2360ed051fc65da44385df649fccf645) & f.mask).collect()
}
fn time<R: Layered>(name: &str, r: &R, w: &R::Wires, e: &Gf, claim: impl Fn() -> Vec<El>, wires: usize) {
    let (phi, s) = (LinMap::new(&random(e.s as usize, e)), e.s as usize);
    let mut best = [f64::MAX; 3];
    for _ in 0..5 {
        let t = Instant::now();
        let (mut a, mut v) = (claim(), 0);
        let mut spent = [t.elapsed().as_secs_f64(), 0., 0.];
        for d in (1..=r.depth()).rev() {
            let wu = random(r.operands(d).div_ceil(s), e);
            let t = Instant::now();
            drop(r.right(w, d, &a));
            spent[1] += t.elapsed().as_secs_f64();
            let t = Instant::now();
            a = r.pull(e, d, a, &phi, &wu, &wu, &mut v);
            spent[2] += t.elapsed().as_secs_f64();
        }
        for i in 0..3 {
            best[i] = best[i].min(spent[i]);
        }
    }
    println!(
        "{name}: claim {:.1} ms, right {:.1} ms, pull {:.1} ms, {:.2} ns for each of {wires} gate outputs",
        1e3 * best[0],
        1e3 * best[1],
        1e3 * best[2],
        1e9 * best[2] / wires as f64
    );
}
fn main() {
    for (calls, schedule, s, inv) in [(217, vec![(4, 8); 2], 106, 35), (217, vec![(4, 8); 2], 106, 22), (306, vec![(1, 2); 8], 120, 35)] {
        let (e, t) = (Gf::new(s), Trace::new(calls, &schedule, 24, inv));
        let w = t.wires(&vec![[7; 25]; calls]);
        let (tau, io) = (random(t.junctions(s), &e), random(1600 * calls, &e));
        time(
            &format!("{calls} Keccak calls, {} states, inv {inv}", schedule.len()),
            &t,
            &w,
            &e,
            || t.claim(&e, &tau, &io, &io),
            3200 * t.depth() * schedule.len() * calls,
        );
    }
    if std::env::args().len() > 1 {
        return;
    }
    let (e, msg) = (Gf::new(120), vec![5; 33856]);
    let r = Blake2s::new(529, blake2s(&msg));
    let tau = random(r.equations().div_ceil(120), &e);
    time("529 BLAKE2s blocks", &r, &r.wires(&msg), &e, || r.claim(&e, &tau, &mut 0), r.equations());
}
