//! Rows: the time of open under an expanded key, and over four keys the signatures and time that each solver needs.
use fips204::ml_dsa_65::{KG, PrivateKey};
use fips204::traits::{KeyGen, SerDes, Signer};
use harness::bench::{Row, Setting, quick};
use harness::meter::thread_time;
use harness::seed::Seeds;
use mldsa::{PublicKey, Set};
use rayon::prelude::*;
use t0_recovery::{B, K, N, Opened, Projection, Search, Verdict, open};

const DESIGN: &str = "t0-recovery";

fn generate(seeds: Seeds) -> ([u8; 1952], PrivateKey) {
    let (pk, sk) = KG::keygen_from_seed(&seeds.get("key", 0, 0));
    (pk.into_bytes(), sk)
}

/// The numbered message of a run, with its hedged signature.
fn signed(seeds: Seeds, sk: &PrivateKey, number: u64) -> ([u8; 64], [u8; 3309]) {
    let message = seeds.get("message", 0, number);
    (message, sk.try_sign_with_seed(&seeds.get("hedge", 0, number), &message, &[]).unwrap())
}

/// The signatures after which each solver first has t0, in steps of 16,384, and the processor time of its calls
/// until then, in seconds.
fn run(seeds: Seeds) -> [(f64, f64); 2] {
    let (pk, sk) = generate(seeds);
    let public = PublicKey::expand(Set::MlDsa65, &pk).unwrap();
    let parts = mldsa::encode::sk_decode(Set::MlDsa65, &sk.clone().into_bytes());
    let t0 = parts.t0.map(|p| mldsa::ring::centred(&p));
    let mut solvers: Vec<_> = (0..K).map(|_| (Search::new(B), Projection::new(B))).collect();
    let (mut seen, mut done, mut cost) = (0, [false; 2], [(0.0, 0.0); 2]);
    while done != [true; 2] {
        assert!(seen < 1 << 22, "a solver has not found t0 after {seen} signatures");
        let step = if seen == 0 { 256 } else { seen.min(16384) };
        let read = |(m, s): ([u8; 64], [u8; 3309])| open(&public, &m, &s).filter(|o| o.valid).unwrap();
        let numbers = (seen..seen + step).into_par_iter();
        let opened: Vec<Opened> = numbers.map(|n| read(signed(seeds, &sk, n as u64))).collect();
        seen += step;
        let each = solvers.par_iter_mut().enumerate().map(|(i, (search, projection))| {
            let pinned = thread_time(|| {
                done[0] || {
                    opened.iter().for_each(|o| search.add(&o.c, &o.u[i]));
                    search.refine();
                    matches!(search.verdict(), Verdict::Pinned(x) if *x == t0[i])
                }
            });
            let rounds = thread_time(|| {
                for o in &opened {
                    projection.add(&o.c, &o.u[i]);
                }
                (0..N).all(|j| projection.point()[j].round() as i32 == t0[i][j])
            });
            [pinned, rounds]
        });
        let each: Vec<_> = each.collect();
        for n in 0..2 {
            if !done[n] {
                cost[n] = (seen as f64, cost[n].1 + each.iter().map(|e| e[n].1).sum::<f64>());
                done[n] = each.iter().all(|e| e[n].0);
            }
        }
    }
    cost
}

fn main() {
    let (pk, sk) = generate(Seeds::Run(0));
    let public = PublicKey::expand(Set::MlDsa65, &pk).unwrap();
    let (message, sig) = signed(Seeds::Run(0), &sk, 0);
    harness::stock::assert_verifies(&pk, &[], &message, &sig);
    Row::time(DESIGN, &Setting::default(), "open-time", || open(&public, &message, &sig)).print();
    if quick() {
        return;
    }
    let runs: Vec<_> = (0..4).map(|repeat| run(Seeds::Run(repeat))).collect();
    for (n, solver) in ["program", "projection"].into_iter().enumerate() {
        let setting = Setting::default().with_text("solver", solver);
        let (counts, times): (Vec<_>, Vec<_>) = runs.iter().map(|r| ((r[n].0, 1), (r[n].1, 1))).unzip();
        Row::mean(DESIGN, &setting, "signatures", "count", &counts).print();
        Row::median(DESIGN, &setting, "cpu", &times).print();
    }
}
