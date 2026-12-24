//! Key generation and resharing under repeated or known sources, copies and later reads, the findings of an honest
//! coordinator, and the duties of hosts around a move. Parties run the crate's code. So does the coordinator, but
//! for its side of the sealed layer, which is the module desk's outside the function led. Hosts are those of the module
//! world: they keep approvals, one share and a mark with no tag, erase the share alone when they retire, and have no
//! clock, no store of key files and no test of order numbers before a run. Places count the parties of a run
//! from 0, old before new.
#![allow(clippy::result_large_err, clippy::type_complexity)]
mod blame;
mod hosts;
mod pke;
mod routes;
mod sources;

use attacks_moulin_majority::desk::{End, Ran, Session, run};
use attacks_moulin_majority::world::{Draw, World, life};
use moulin_majority::committee::{Shared, Task};

const FORMS: [(bool, &str); 2] = [(false, "no layer"), (true, "sealed")];

fn gain(forged: bool) -> &'static str {
    if forged { "a forgery" } else { "no forgery" }
}

/// A key on the first n machines, made with no lie, and the draw of its run.
fn made(w: &World, t: usize, n: usize) -> (Shared, Ran, Draw) {
    let session = Session::keygen(w, &w.committee(t, 0..n), 0);
    let one = |draw| (run(w, &session, &vec![draw; n], &mut |_, _| {}), draw);
    let key = |(ran, draw): (Ran, Draw)| {
        if let End::Key(on, _) = &ran.end { Some((on.clone(), ran, draw)) } else { None }
    };
    (100..108).map(life).map(one).find_map(key).unwrap()
}

/// A batch with no lie on a set of the committee whose party 1 is machine first.
fn batch(w: &World, on: &Shared, first: usize, set: &[u8], attempts: usize, draws: &[Draw]) -> Ran {
    let task = Task::batch(on, set, attempts, 0, 0).unwrap();
    run(w, &Session::batch(w, on, first, task), draws, &mut |_, _| {})
}
