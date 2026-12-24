//! Runs the attacks and prints, for each, the checks that refuse it and what follows when they are deleted.
//! With the argument `real` the proofs are real, and otherwise ideal.
use prime_ledger::attacks::{all, Proofs, World};
use prime_ledger::proof::{Ideal, Recursive};
use prime_ledger::word::int;
use std::collections::{BTreeMap, BTreeSet};

const LEAN: &str = include_str!("../../../../../../lean/systems/prime-lean-checks/ExecutableRuns/NegativeVectors.lean");

/// Whether the Lean vector of this name, if there is one, must be accepted.
fn lean_verdict(name: &str) -> Option<bool> {
    let after = |s: &str| LEAN.contains(&format!("\"{name}\"{s}"));
    [(" true", true), (" false", false), (", fun x", false), (", List.", false)]
        .iter()
        .find(|v| after(v.0))
        .map(|v| v.1)
}

fn main() {
    let start = || {
        if std::env::args().any(|a| a == "real") {
            let prover = Recursive::new(prime_rows::circuits::registry());
            let key = prover.key();
            run(World::new(prover, key));
        } else {
            run(World::new(Ideal::new(int(7)), int(7)));
        }
    };
    std::thread::Builder::new().stack_size(256 << 20).spawn(start).unwrap().join().unwrap();
}

fn run<R: Proofs>(world: World<R>) {
    let (mut reached, mut alone, mut with_others) = (BTreeSet::new(), BTreeMap::new(), BTreeMap::new());
    let (mut counts, mut wrong, mut lean) = ([0; 3], 0, 0);
    for (group, attacks) in all() {
        println!("## {group}");
        for a in attacks {
            let o = a.run(&world);
            let mut line = format!("{}{}: ", a.name, if a.unproved { " [any proof taken]" } else { "" });
            if !o.stops.is_empty() {
                line += &format!("refused by {}; without, ", o.stops.join(", "));
            }
            match o.end {
                Ok(()) if o.harm.is_empty() => line += "accepted",
                Ok(()) => line += &format!("accepted ({})", o.harm.join(", ")),
                Err(r) => line += &format!("refused: {r}"),
            }
            if [&o.stops[..], o.end.err().map(|r| r.0).as_slice()].concat().join(" ") != a.stops {
                line += &format!(" UNEXPECTED, listed {}", a.stops);
                wrong += 1;
            }
            if let Some(accepted) = lean_verdict(a.name) {
                assert_eq!(accepted, o.stops.is_empty() && o.end.is_ok(), "the Lean validator judges otherwise");
                line += " [Lean]";
                lean += 1;
            }
            println!("{line}");
            counts[if !o.stops.is_empty() {
                0
            } else if o.end.is_err() {
                1
            } else {
                2
            }] += 1;
            for s in &o.stops {
                *(if o.stops.len() == 1 { &mut alone } else { &mut with_others }).entry(*s).or_insert(0) += 1;
            }
            reached.extend(o.reached);
        }
    }
    println!("## totals");
    println!(
        "refused by a check {}, refused as malformed or unprovable {}, controls {}",
        counts[0], counts[1], counts[2]
    );
    let list = |f: &dyn Fn(&str) -> bool| reached.iter().copied().filter(|c| f(c)).collect::<Vec<_>>();
    let shared = list(&|c| !alone.contains_key(c) && with_others.contains_key(c));
    let idle = list(&|c| !alone.contains_key(c) && !with_others.contains_key(c));
    println!("checks {}, of which {} alone stop some attack", reached.len(), alone.len());
    println!("checks that stop attacks only beside others: {}", shared.join(" "));
    println!("checks that stop none: {}", idle.join(" "));
    println!("cases with a Lean vector of the same name, all with the same verdict: {lean}");
    assert!(wrong == 0 && idle.is_empty());
}
