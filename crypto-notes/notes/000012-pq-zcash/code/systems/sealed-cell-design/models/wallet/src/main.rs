//! A model of the wallet rules (A.7). Usage: wallet-model worlds|clauses|retries [RUNS].
mod chain;
mod host;
mod retry;
mod rng;
mod world;
use host::{Rules, CLAUSES};
use retry::Case::*;

fn worlds(rules: Rules, n: u64) -> world::Report {
    let mut all = world::Report::default();
    std::thread::scope(|s| {
        let part = move |k: u64| {
            let mut r = world::Report::default();
            (k..n).step_by(8).for_each(|i| r.join(&world::World::new(i, rules).run()));
            r
        };
        let jobs: Vec<_> = (0..8).map(|k| s.spawn(move || part(k))).collect();
        jobs.into_iter().for_each(|j| all.join(&j.join().unwrap()));
    });
    all
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let runs = |d: u64| args.get(2).map_or(d, |s| s.parse().unwrap());
    match args.get(1).map(|s| s.as_str()) {
        Some("worlds") => {
            let (n, r) = (runs(32_000), worlds(Rules::default(), runs(32_000)));
            println!("{n} worlds, failed checks: {:?}", r.failed());
            r.count.iter().for_each(|(k, v)| println!("  {k}: {v}"));
            println!("  a refusal of a live try ends by x + {} at class 0 and x + {} otherwise", r.live_end[0], r.live_end[1]);
            println!("  a refusal by the sent test ends by x + {}", r.sent_end);
        }
        Some("clauses") => {
            let twice = |r: &world::Report| r.count.iter().filter(|c| c.0.starts_with("paid twice")).map(|c| c.1).sum::<u64>();
            println!("one clause switched off, {} worlds each: checks that fail, and in brackets the debts paid twice", runs(8000));
            println!("after a loss or on the shared account, which is {} with all clauses", twice(&worlds(Rules::default(), runs(8000))));
            for i in 0..CLAUSES.len() {
                let r = worlds(Rules(&CLAUSES[i..=i]), runs(8000));
                let failed: Vec<String> = r.failed().iter().map(|k| format!("{} ({})", &k[5..], r.count[k])).collect();
                let failed = if failed.is_empty() { "none".into() } else { failed.join("; ") };
                println!("  {}: {failed} [{}]", CLAUSES[i], twice(&r));
            }
        }
        Some("retries") => {
            let tests = Rules(&["w2.read", "w2.mined", "w2.live", "w2.show", "w2.show.log", "w2.entry", "txid.own", "txid.other"]);
            let cases = [
                (Intact, "the host is intact"),
                (Mined, "the first try is mined, and the caller reads no history"),
                (Clone, "a clone has taken one of the inputs"),
                (OtherAccount, "the retry comes from another account"),
                (Restored, "the host is restored, and does not read the mempool"),
                (RestoredReads, "the host is restored, and reads the mempool"),
                (RestoredSlow, "the host is restored after a try of class 1, dated 200 blocks ahead"),
                (RolledBack, "the host is rolled back to before an earlier retry"),
                (RolledBackMined, "the same, with that retry mined and no history read"),
            ];
            println!("percent of runs that pay twice, for reorganizations of depth 0 / 3 / 10 / 127;");
            println!("mean wait of a retry that is signed, in blocks; percent of those that repeat a nullifier");
            let sets = [
                ("with the rules", Rules::default()),
                ("without step 3 of W2 and the clauses on ids", tests),
                ("W1 takes no note from an entry that is not live", Rules(&["w1.dead"])),
            ];
            for (busy, (title, rules)) in [false, true].into_iter().flat_map(|b| sets.map(|s| (b, s))) {
                println!("\n{} wallet, {title}", if busy { "busy" } else { "quiet" });
                for (case, name) in cases {
                    let mut o = retry::Outcome::default();
                    (0..runs(5000)).for_each(|i| retry::run(case, busy, rules, 7 + i, &mut o));
                    let twice = o.twice.map(|k| format!("{:.1}", 100. * k as f64 / o.runs as f64)).join(" / ");
                    let per = |x: f64| x / o.signed.max(1) as f64;
                    println!("  {name}: {twice} of {} runs; {} signed, wait {:.0}, repeat {:.0}", o.runs, o.signed, per(o.waited as f64), per(100. * o.repeats as f64));
                }
            }
        }
        _ => {
            eprintln!("wallet-model worlds|clauses|retries [RUNS]");
            std::process::exit(2)
        }
    }
}
