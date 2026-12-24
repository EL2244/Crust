//! fuzz DESIGN HISTORIES MUTANT_HISTORIES: random histories, then the same with checks of the chain, the mempool, the log and the device's outputs deleted in turn.
use rayon::prelude::*;
use sc_ledger::{attack, fuzz::*, rules::*, setups};

const PARTS: [&str; 12] = ["C2", "C4", "C5", "X.", "final", "R", "bundle", "W", "release", "joint", "A3", "A5"];

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (design, r) = if a[1] == "standard" { (Design::Standard, 3) } else { (Design::Sealed, 0) };
    let (n, m): (u64, u64) = (a[2].parse().unwrap(), a[3].parse().unwrap());
    let run = |seed| history::<kem::Toy>(&setups::ideal(design, Form::Tower, r), seed, 200);
    let out: Vec<_> = (1..=n).into_par_iter().map(run).collect();
    for (i, e) in out.iter().enumerate() { if let Err(e) = e { println!("history {}: {e}", i + 1); } }
    let sum = |f: fn(&Tally) -> u64| out.iter().flatten().map(f).sum::<u64>();
    println!("{n} histories of 200 steps, {} with a violation; {} blocks, {} transactions, {} joint, {} retries, {} blocks undone, {} requests refused, {} requests paid twice after a lost log",
        out.iter().filter(|x| x.is_err()).count(), sum(|t| t.blocks), sum(|t| t.mined), sum(|t| t.joint), sum(|t| t.retries), sum(|t| t.undone), sum(|t| t.refused), sum(|t| t.twice_after_loss));
    std::panic::set_hook(Box::new(|_| ()));
    let pairs = [["W1.named", "W2.live"], ["A3.own.cm", "A3.pay.cm"], ["W2.mined", "W2.live"], ["W2.sent", "release.rival"], ["W.lock", "release.rival"]].map(|p| p.map(String::from).to_vec());
    let sets: Vec<Vec<String>> = attack::checks().into_iter().filter(|c| PARTS.iter().any(|p| c.starts_with(p))).map(|c| vec![c]).chain(pairs).collect();
    let seen: Vec<_> = sets.par_iter().filter_map(|s| {
        let names: Vec<&str> = s.iter().map(|x| x.as_str()).collect();
        (1..=m).find_map(|seed| match std::panic::catch_unwind(|| base::without(&names, || run(seed))) {
            Ok(Ok(_)) => None, Ok(Err(e)) => Some(e), Err(_) => Some("a panic"),
        }.map(|e| format!("without {}: {e}, in history {seed}", s.join(" and "))))
    }).collect();
    for l in &seen { println!("{l}"); }
    println!("{} of {} deletions noticed within {m} histories", seen.len(), sets.len());
    std::process::exit(out.iter().any(|x| x.is_err()) as i32);
}
