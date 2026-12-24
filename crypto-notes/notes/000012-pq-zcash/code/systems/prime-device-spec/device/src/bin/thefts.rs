//! The two thefts, each under the weaker rule and under the rule that answers it.
use prime_device::account::*;
use prime_device::device::*;
use prime_device::host::*;
use prime_device::kem::Kem;
use prime_device::net::Net;
use prime_device::scheme::*;
use prime_device::screen::*;
use prime_device::wallet::*;
use prime_device::world::*;
use prime_ledger::check::without;
use prime_ledger::word::{int, Word};
use prime_signer::graft::{doubled, landing_cost, share_under, Doubled, Opened};
use prime_signer::{Hedge, Key, Params, Signature};
use rayon::prelude::*;
use std::sync::Arc;

/// O6, for the loads that the honest members read: one account as meant, and as many seats as they mean to hold.
fn confirms(loads: &[Screens], t_meant: u8, n_meant: u8) -> bool {
    let read = |s: &Screens| match s.shown[1] {
        Shown::Loaded { avk, t, n, seat } => (avk, t, n, seat),
        _ => unreachable!(),
    };
    let read: Vec<_> = loads.iter().map(read).collect();
    let agree = read.iter().all(|r| (r.0, r.1, r.2) == (read[0].0, t_meant, n_meant));
    agree && prime_ledger::word::distinct(read.iter().filter_map(|r| r.3))
}

/// A chain on which `payer` has shielded a coin and paid most of it to `payee`, whose wallet is returned.
fn paid_to(fw: &Firmware, payer: &Person, payee: &Export) -> (Net, Wallet) {
    let export = payer.export().unwrap();
    let (mut net, coins) = funded(fw, &export, 1);
    let mut theirs = Wallet::new(fw, vec![payee.clone()], 0, 2);
    let pays = vec![Pay { address: theirs.issue(0, 1).1, v: 90_000_000, text: vec![] }];
    pay(&mut net, payer, &mut Wallet::new(fw, vec![export], 0, 1), Order { coins, pays, ..Default::default() })
        .unwrap();
    theirs.sync(&net).unwrap();
    (net, theirs)
}

/// A plan that pays all but the fee to `thief`.
fn sweep(net: &Net, victim: &mut Wallet, thief: &mut Wallet) -> Plan {
    let pays = vec![Pay { address: thief.issue(0, 1).1, v: victim.balance(net, 0) - 2 * UNIT, text: vec![] }];
    victim.plan(net, 0, Order { pays, ..Default::default() }).unwrap().seal()
}

fn outcome(mut net: Net, plan: &Plan, victim: &mut Wallet, thief: &mut Wallet) -> String {
    let mined = plan.prove(&net, None).and_then(|tx| net.mine(&[1; 4], &[tx]));
    net.wait(10);
    victim.sync(&net).unwrap();
    thief.sync(&net).unwrap();
    format!("{mined:?}; the account holds {}, the thief {}", victim.balance(&net, 0), thief.balance(&net, 0))
}

fn founding(title: &str, seeds: [u64; 2], founder_seats: usize) {
    let (fw, label) = (standard(), int(1));
    println!("## {title}");
    let mut alice = seeds.map(|s| Person::new(&fw, s, CHECKED));
    let mut founder = [3, 4].map(|s| Person::new(&fw, s, CHECKED));
    let seats = alice[..3 - founder_seats].iter().chain(&founder[..founder_seats]).map(|p| p.found(&label));
    let copy = copy(&label, 2, seats.collect());
    alice.iter_mut().chain(&mut founder).for_each(|p| p.join(&copy));
    let loads: Vec<_> = alice.iter().map(Person::load).collect();
    for l in &loads {
        println!("Alice reads: {}", l.as_ref().map_or_else(|e| format!("refused by {e}"), |s| s.shown[1].to_string()));
    }
    let Ok(loads) = loads.into_iter().collect::<Result<Vec<_>, _>>() else { return };
    if !confirms(&loads, 2, 3) {
        return println!("Alice does not confirm, and no address is issued");
    }
    let shared = alice[0].export().unwrap();
    let (net, mut wallet) = paid_to(&fw, &Person::new(&fw, 1, CHECKED), &shared);
    let mut thief = Wallet::new(&fw, vec![Person::new(&fw, 3, CHECKED).export().unwrap()], 0, 3);
    println!("Alice confirms, and pays {} into the account", wallet.balance(&net, 0));
    let mut plan = sweep(&net, &mut wallet, &mut thief);
    for (i, p) in founder[..founder_seats].iter().enumerate() {
        let replies = p.approve(&plan.request(0, 0, false, false)).unwrap().1;
        plan.take(0, (3 - founder_seats + i) as u8, &[], replies);
    }
    println!("the founder spends alone: {}", outcome(net, &plan, &mut wallet, &mut thief));
}

const BUDGET: u64 = 1 << 26;

/// Alice approves one payment twice under the same name, first on `old` and then after `update`.
fn two_builds(title: &str, old: Build, update: Option<Firmware>) {
    println!("## {title}");
    let small = HashSigner::small(old);
    let params = small.params.clone();
    let fw = firmware(vec![Arc::new(small)], version(1, Kem::MlKem768, 10, false));
    let mut alice = Person::new(&fw, 1, CHECKED);
    let export = alice.export().unwrap();
    let (net, mut wallet) = paid_to(&fw, &Person::new(&fw, 2, CHECKED), &export);
    let mut thief = Wallet::new(&fw, vec![Person::new(&fw, 3, CHECKED).export().unwrap()], 0, 3);
    let pays = vec![Pay { address: thief.issue(0, 1).1, v: 1_000, text: vec![] }];
    let honest = wallet.plan(&net, 0, Order { pays, ..Default::default() }).unwrap().seal();
    let approve = |p: &Person| {
        let (screens, replies) = p.approve(&honest.request(0, 0, false, false)).unwrap();
        let Reply::Signature(bytes) = &replies[0] else { unreachable!() };
        (screens.names(), Signature::from_bytes(&params, bytes).unwrap())
    };
    let first = approve(&alice);
    if let Some(new) = update {
        println!("update: {:?}", alice.device.update(new));
    }
    let second = approve(&alice);
    let m = honest.message(0);
    let mut weak = doubled(&params, (&m, &first.1), (&m, &second.1));
    println!("same name on both screens: {}; one-time keys that signed twice: {}", first.0 == second.0, weak.len());
    weak.sort_by(|a, b| a.cost(&params).total_cmp(&b.cost(&params)));
    let target = weak.into_iter().next().unwrap_or_else(|| Doubled::once(&params, &m, &first.1, 0));
    forge_sweep(&params, &target, &first.1, net, &mut wallet, &mut thief);
}

/// The host lays out a sweep and forges its signature under a weakened one-time key.
fn forge_sweep(params: &Params, target: &Doubled, seen: &Signature, net: Net, wallet: &mut Wallet, thief: &mut Wallet) {
    let mut plan = sweep(&net, wallet, thief);
    let (forged, calls) = target.forge(params, seen, &plan.message(0), &int(5), BUDGET);
    println!("layer {}, mean cost 2^{:.1}, {calls} calls spent", target.layer, target.cost(params).log2());
    match forged {
        Some(s) => {
            plan.take(0, 0, &[], vec![Reply::Signature(s.to_bytes())]);
            println!("forged sweep: {}", outcome(net, &plan, wallet, thief));
        }
        None => println!("no forgery"),
    }
}

/// Alice approves many different payments on one build of the 29 kB signer.
fn many_approvals(title: &str, approvals: u64) {
    println!("## {title}");
    let signer = HashSigner { build: Build::HedgedCounters, ..HashSigner::full() };
    let params = signer.params.clone();
    let fw = firmware(vec![Arc::new(signer)], version(1, Kem::MlKem768, 10, false));
    let alice = Person::new(&fw, 1, CHECKED);
    let (net, mut wallet) = paid_to(&fw, &Person::new(&fw, 2, CHECKED), &alice.export().unwrap());
    let mut thief = Wallet::new(&fw, vec![Person::new(&fw, 3, CHECKED).export().unwrap()], 0, 3);
    let mut opened = Opened::default();
    for v in 1..=approvals {
        let pays = vec![Pay { address: thief.issue(0, 1).1, v, text: vec![] }];
        let mut plan = wallet.plan(&net, 0, Order { pays, ..Default::default() }).unwrap().seal();
        alice.sign(&mut plan).unwrap();
        let bytes = &plan.witness.as_ref().unwrap().groups[0].signatures[0].1;
        opened.add(&params, &plan.message(0), &Signature::from_bytes(&params, bytes).unwrap());
    }
    let (target, seen) = opened.weakest(&params);
    forge_sweep(&params, target, seen, net, &mut wallet, &mut thief);
}

/// The cost of a forgery that fits the circuit, as signatures of the 29 kB set accumulate.
fn accumulation() {
    let (params, keys, most) = (HashSigner::full().params, 120, 256);
    let costs = |hedged: bool, i: u64| {
        let (key, mut opened, mut out) = (Key::new(&params, &[i, 7, 8, 9]), Opened::default(), vec![]);
        let mut g = Random::new(i);
        for n in 1..=most {
            let (m, first_counter) = (int(n), if hedged { g.word()[0] as u32 } else { 1 << 30 });
            opened.add(&params, &m, &key.sign_hedged(&m, &Hedge { first_counter, ..Default::default() }).unwrap());
            if !hedged {
                opened.add(&params, &m, &key.sign(&m).unwrap());
            }
            if n.is_power_of_two() && n >= 8 {
                out.push(opened.weakest(&params).0.cost(&params).log2());
            }
        }
        out
    };
    println!(
        "## the 29 kB set: log2 of the median over {keys} keys of the mean cost, after 8, 16, ..., {most} messages"
    );
    for (hedged, what) in
        [(false, "each signed by two fixed builds"), (true, "each signed once by a build that hedges")]
    {
        let all: Vec<_> = (0..keys).into_par_iter().map(|i| costs(hedged, i)).collect();
        let medians = (0..all[0].len()).map(|j| format!("{:.1}", median(all.iter().map(|c| c[j]).collect())));
        println!("{what}: {}", medians.collect::<Vec<_>>().join(" "));
    }
}

fn with_build(build: Build) -> Firmware {
    let fw = firmware(vec![Arc::new(HashSigner::small(build))], version(1, Kem::MlKem768, 10, false));
    Firmware { version: 2, ..fw }
}

/// The chance that a search with success rate `a` and then one with rate `b` end within `n` tries in all.
fn within(a: f64, b: f64, n: f64) -> f64 {
    let miss = |p: f64| ((-p).ln_1p() * n).exp();
    1.0 - (a * miss(b) - b * miss(a)) / (a - b)
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

/// The one-time keys that two builds double on one common message.
fn doubled_by_builds<'a>(params: &'a Params, seed: &Word) -> (Key<'a>, Signature, Vec<Doubled>) {
    let (key, m) = (Key::new(params, seed), int(1));
    let a = key.sign(&m).unwrap();
    let b = key.sign_hedged(&m, &Hedge { first_counter: 1 << 30, ..Default::default() }).unwrap();
    let all = doubled(params, (&m, &a), (&m, &b));
    (key, a, all)
}

fn rates() {
    let params = HashSigner::small(Build::Specified).params;
    let (keys, top) = (2000, 22);
    println!("## forgeries against {keys} keys of the small set, after one common message");
    let run = |i: u64| {
        let (key, seen, all) = doubled_by_builds(&params, &[i, 1, 2, 3]);
        let target = all.into_iter().min_by(|x, y| x.cost(&params).total_cmp(&y.cost(&params))).unwrap();
        let (forged, calls) = target.forge(&params, &seen, &int(2), &[i, 4, 5, 6], 1 << top);
        let good = forged.is_some_and(|s| prime_signer::verify(&params, &key.public, &int(2), &s.to_bytes()));
        (good.then_some(calls), 1.0 / landing_cost(&params, target.layer), share_under(&params, &target.ceiling, true))
    };
    let runs: Vec<_> = (0..keys).into_par_iter().map(run).collect();
    println!("log2 of the budget, share forged, share that the count predicts");
    for bits in (10..=top).step_by(2) {
        let forged = runs.iter().filter(|r| r.0.is_some_and(|c| c <= 1 << bits)).count() as f64;
        let predicted: f64 = runs.iter().map(|r| within(r.1, r.2, (1u64 << bits) as f64)).sum();
        println!("{bits} {:.3} {:.3}", forged / keys as f64, predicted / keys as f64);
    }
    let cost = median(runs.iter().map(|r| (1.0 / r.1 + 1.0 / r.2).log2()).collect());
    let spent = median(runs.iter().map(|r| r.0.map_or(f64::MAX, |c| (c as f64).log2())).collect());
    println!("median over keys of the mean cost 2^{cost:.2}; median of the calls spent 2^{spent:.2}");

    let params = HashSigner::full().params;
    println!("## the 29 kB set, from the signatures of {keys} keys");
    let all: Vec<_> = (0..keys).into_par_iter().map(|i| doubled_by_builds(&params, &[i, 1, 2, 3]).2).collect();
    for (windows, what) in [(false, "that verifies"), (true, "that fits the circuit")] {
        let rate = |d: &Doubled| (1.0 / landing_cost(&params, d.layer), share_under(&params, &d.ceiling, windows));
        let cost = |r: &(f64, f64)| 1.0 / r.0 + 1.0 / r.1;
        let best = |key: &Vec<Doubled>| key.iter().map(rate).min_by(|x, y| cost(x).total_cmp(&cost(y))).unwrap();
        let best: Vec<_> = all.iter().map(best).collect();
        let half = |bits: &f64| best.iter().map(|r| within(r.0, r.1, bits.exp2())).sum::<f64>() >= keys as f64 / 2.0;
        let spent = (4000..7000).map(|x| x as f64 / 100.0).find(half).unwrap();
        let mean = median(best.iter().map(|r| cost(r).log2()).collect());
        println!(
            "a forgery {what}: median over keys of the mean cost 2^{mean:.2}; half are forged within 2^{spent:.2}"
        );
    }
}

fn main() {
    without(&["V4.seat"], || founding("founding: one seed, loads that do not show the seat", [1, 1], 2));
    founding("founding: one seed, loads that show the seat", [1, 1], 2);
    founding("founding: two seeds, and a founder who takes two seats", [1, 2], 2);
    founding("founding: two seeds, and an honest copy", [1, 2], 1);
    let other = || Some(with_build(Build::OtherStart(1 << 20)));
    without(&["V1.update-bytes"], || {
        two_builds("an update that searches from another start", Build::Specified, other())
    });
    two_builds("the same update, under V1", Build::Specified, other());
    without(&["V2.no-randomness"], || two_builds("one build that hedges its searches", Build::HedgedCounters, None));
    two_builds("the same build, under V2", Build::HedgedCounters, None);
    without(&["V2.no-randomness"], || {
        two_builds("one build that hedges only the message digest", Build::HedgedDigest, None)
    });
    let mut added = with_build(Build::Specified);
    added.schemes.push(Arc::new(HashSigner { alg: 4, ..HashSigner::small(Build::OtherStart(1 << 20)) }));
    added.branches[0].schemes.push(4);
    let key = |scheme| {
        let mut p = Person::new(&added, 1, CHECKED);
        p.entered.scheme = scheme;
        p.export().unwrap().leaves[0].0
    };
    println!("## the other build as a new scheme\nsame key under one seed: {}", key(0) == key(1));
    without(&["V2.no-randomness"], || many_approvals("the 29 kB signer, hedged, after 256 approvals", 256));
    many_approvals("the same, under V2", 256);
    rates();
    accumulation();
}
