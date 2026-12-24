//! Sizes on standard output and times on standard error, for full batches on a synthetic table.

use crate::aggregator::*;
use crate::note::*;
use crate::oracle::*;
use crate::params::*;
use crate::signature::*;
use crate::validator::*;
use crate::world::*;
use rayon::prelude::*;
use std::time::Instant;

fn seconds<T>(f: impl FnOnce() -> T) -> (f64, T) {
    let start = Instant::now();
    let result = f();
    (start.elapsed().as_secs_f64(), result)
}

/// The median of five runs, in ms.
fn median(mut f: impl FnMut()) -> f64 {
    let mut t: Vec<f64> = (0..5).map(|_| seconds(&mut f).0).collect();
    t.sort_by(f64::total_cmp);
    1e3 * t[2]
}

fn single_items() {
    let mut c = coins(&[1; 4]);
    let family = [1, 2, 8].map(|s| median(|| drop(Family::new(&mut c, s))));
    eprintln!("ms to make a family of 1, 2, 8 notes: {:.2} {:.2} {:.2}", family[0], family[1], family[2]);
    let key = SigningKey::from_seed(&[1; 6]);
    let signature = key.sign(&[2; 4]);
    let times = [
        median(|| drop(SigningKey::from_seed(&[1; 6]))),
        median(|| drop(key.sign(&[2; 4]))),
        median(|| (0..100).for_each(|_| assert!(verify(&key.public(), &[2; 4], &signature)))) / 100.0,
    ];
    eprintln!("ms for SLH-DSA-SHA2-128s key, signature, verification: {:.1} {:.0} {:.3}", times[0], times[1], times[2]);
    let (t, calls) =
        seconds(|| (0..8).map(|i| grind(Type::Positions, 0, &[i; 4], 19, |a| a.raw()[2] == 0)).sum::<u64>());
    eprintln!("ns per call while grinding: {:.2}", 1e9 * t / calls as f64);
}

/// Arguments: the shape (26 or 32), "unsigned" or "seeded", then batches such as clear:10:1, which
/// names the session, the logarithm of the number of slots and the trees per slot. The table has
/// almost 2^26 rows for both shapes.
pub fn run(args: &[String]) {
    let (shape, seeded) = (if args[0] == "26" { ROWS_26 } else { ROWS_32 }, args[1] == "seeded");
    let batch = |a: &String| {
        let a: Vec<&str> = a.split(':').collect();
        let sessions = [("clear", Session::Clear), ("compressed", Session::Compressed), ("either", Session::Either)];
        let session = sessions.iter().find(|s| s.0 == a[0]).unwrap().1;
        (Params::new(shape, a[1].parse().unwrap(), session, seeded, 14, 28), a[2] == "1")
    };
    let (allowed, one_tree): (Vec<Params>, Vec<bool>) = args[2..].iter().map(batch).unzip();
    let one_thread = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    let threads = rayon::current_num_threads();
    eprintln!("\nshape for 2^{} rows, {}, threads {threads}", args[0], args[1]);
    one_thread.install(single_items);
    let mut w = World::new(allowed.clone(), (1 << 26) - (1 << 16));
    let (validator, wallet) = (w.ledger.sketch.bytes(), w.sketch.bytes());
    println!("\nshape for 2^{} rows, {}; {} synthetic rows", args[0], args[1], w.table.len());
    println!(
        "sketch and secret: validator {} and {} bytes, wallet {} and {}",
        validator.0, validator.1, wallet.0, wallet.1
    );
    for (number, p) in allowed.iter().enumerate() {
        let n = p.slots();
        w.new_wallets(n);
        let notes = w.fund(one_tree[number]);
        let payments: Vec<_> = notes.iter().map(|x| w.payment(*x, [35_000, 200_557], 10)).collect();
        let (start, mut spends) =
            seconds(|| payments.into_iter().enumerate().map(|(i, x)| w.spend(number, i, x)).collect::<Vec<_>>());
        let batch = w.run(&mut spends, HONEST);
        let (direct, _) = seconds(|| (0..n).into_par_iter().for_each(|i| batch.admits(i).unwrap()));
        let parts: Vec<Vec<u8>> = (0..n).map(|i| batch.part(&[i], true)).collect();
        let height = w.ledger.tip().height;
        let (release, releases) = seconds(|| {
            let all = spends.par_iter_mut().zip(&mut w.wallets).enumerate();
            all.map(|(i, (s, wallet))| (i, s.release(wallet, &PAYEE, &parts[i], height).unwrap())).collect::<Vec<_>>()
        });
        let (matching, _) = seconds(|| releases.par_iter().for_each(|(i, r)| batch.accepts(*i, r).unwrap()));
        let grinding: u64 = spends.iter().map(|s| s.link.counter as u64 + 1).sum();

        let name = format!("{:?} session, {n} slots, {} tree(s) per slot", p.session, 2 - one_tree[number] as usize);
        println!("\n{name}");
        print!(
            "  t {} n_f {} s {} N' {} D {}, zero bits {} {} ",
            p.shown, p.wires, p.multiplier, p.positions, p.degree, p.z_rho0, p.z_delta
        );
        println!("{:?} {} {} {}", p.z_fold, p.z_lambda, p.z_zeta, p.z_x);
        if p.has_sigma() {
            print!("  Sigma: packing 2^{}, rate 2^-{}, {} queries, ", p.log_pack, p.log_rate, p.queries);
            println!("zero bits {} and {}, {} entries per slot", p.z_sigma, p.z_q, p.widths().iter().sum::<usize>());
        }
        let release_bytes = releases.iter().map(|r| r.1.len()).sum::<usize>() / n;
        print!("  wallet: uploads {} in steps 1 to 7 and {release_bytes} in step 8; ", batch.upload);
        println!("downloads {} of F_J and {} in step 8", 16 * batch.folded.len(), parts[0].len());
        println!("  wallet: log of the mean number of calls to grind Delta {:.2}", (grinding as f64 / n as f64).log2());
        eprintln!("\n{name}");
        let per_slot = |t: f64| 1e3 * t * threads as f64 / n as f64;
        let steps: Vec<String> =
            WALLET_STEPS.iter().zip(batch.wallet_seconds).map(|(s, t)| format!("{s} {:.2}", per_slot(t))).collect();
        let all = 1e3 * start / n as f64 + per_slot(batch.wallet_seconds.iter().sum::<f64>() + release);
        eprint!("  wallet, ms: start {:.2}, {}, ", 1e3 * start / n as f64, steps.join(", "));
        eprintln!("check and release {:.2}; in all {all:.1}", per_slot(release));
        let tasks: Vec<String> = TASKS.iter().zip(batch.seconds).map(|(s, t)| format!("{s} {t:.2}")).collect();
        eprint!("  aggregator, s: {} (2^{:.1} calls), ", tasks.join(", "), (batch.calls as f64).log2());
        eprintln!("direct check {direct:.2}, check of releases {matching:.2}");

        let mut postings = vec![];
        if p.has_clear() {
            postings.extend([(Posting::Hinted, &releases[..1]), (Posting::Clear, &releases[..])]);
        }
        if p.has_sigma() {
            postings.extend([(Posting::Compressed, &releases[1..]), (Posting::Compressed, &releases[..])]);
        }
        let mut last = vec![];
        for (form, releases) in postings {
            let (t, posted) = seconds(|| batch.post(number, form, releases));
            let k = releases.len();
            print!(
                "  {form:?} posting of {k}: {} bytes, {} per payment = slot {} + ",
                posted.bytes.len(),
                posted.bytes.len() / k,
                posted.slots / k
            );
            println!(
                "messages {} + (session {} + table or proof {}) / {k}",
                posted.messages / k,
                posted.session,
                posted.table
            );
            let mut runs: Vec<[f64; 4]> =
                (0..5).map(|_| one_thread.install(|| w.ledger.verify(&posted.bytes).unwrap().seconds)).collect();
            runs.sort_by(|a, b| a.iter().sum::<f64>().total_cmp(&b.iter().sum()));
            let v = runs[2].map(|x| 1e3 * x / k as f64);
            let (ground, calls) = posted.grinding;
            eprint!(
                "  {form:?} posting of {k}: aggregator {:.2} s and {ground:.2} s for 2^{:.1} calls; ",
                t - ground,
                (1.0 + calls as f64).log2()
            );
            eprint!("validator, ms per payment: releases {:.3}, states {:.3}, signatures {:.3}, ", v[0], v[1], v[2]);
            eprintln!("checks {:.3}; in all {:.3}", v[3], v.iter().sum::<f64>());
            last = posted.bytes;
        }
        w.wallets.clear();
        assert!(w.post(&last).unwrap().nullifiers.len() == 2 * n);
    }
}
