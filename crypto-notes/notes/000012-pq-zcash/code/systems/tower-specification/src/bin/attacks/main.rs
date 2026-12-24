//! Plays attacks on the rules, each with all checks on and then with the named checks off.
//! A trace ends in a block, request or state that must be refused. WINS means that it was taken.
mod device;
mod history;
mod kit;
mod rules;
mod slots;

use kit::*;
use ledger::checks::Ck;
use ledger::net::{Net, Params};

pub type Attack = Box<dyn Fn(&Ch, &[Nt]) -> Outcome>;
pub struct Trace(&'static str, &'static str, Vec<Ck>, Attack);

pub fn tr(kind: &'static str, name: &'static str, off: &[Ck], f: Attack) -> Trace {
    Trace(kind, name, off.to_vec(), f)
}

/// Epochs of four blocks and groups of two.
fn small(two_word: bool) -> Params {
    Params {
        lg_e: 2, margin: 1, lag: 0, two_word, c: 2, d_i: 4, d_h: 6, room: 16, max: 1 << 61, max_n: 5, m: 2, k: 8, depth: 2,
        ..Params::standard()
    }
}

fn play(p: &Params, off: &[Ck], f: &Attack) -> String {
    let net = Net::new(p.clone()).without(off);
    match world(&net).and_then(|(c, n)| f(&c, &n)) {
        Ok(()) => "WINS".into(),
        Err(e) => e,
    }
}

fn main() {
    let settings = [Params::standard(), small(false), small(true)];
    assert!(settings.iter().all(|p| p.ok()));
    let traces: Vec<Trace> = [rules::traces(), history::traces(), device::traces(), slots::traces()].into_iter().flatten().collect();
    println!("kind | trace | refused by: standard, small, small two-word | checks off | then");
    let mut unexpected = 0;
    for Trace(kind, name, off, f) in &traces {
        let on: Vec<String> = settings.iter().map(|p| play(p, &[], f)).collect();
        let without: Vec<String> = settings.iter().map(|p| play(p, off, f)).collect();
        let bad = on.iter().any(|r| r == "WINS") || without.iter().any(|r| r != "WINS");
        unexpected += bad as usize;
        println!("{kind} | {name} | {} | {off:?} | {}{}", on.join(", "), without.join(", "), if bad { " UNEXPECTED" } else { "" });
    }
    let honest = |p: &Params| world(&Net::new(p.clone())).is_ok_and(|(c, n)| slots::controls(&c, &n));
    println!("an honest STEP, LOCK and spread quorum pass: {}", settings.iter().all(honest));
    println!("{} traces, {unexpected} unexpected", traces.len());
    std::process::exit((unexpected > 0) as i32);
}
