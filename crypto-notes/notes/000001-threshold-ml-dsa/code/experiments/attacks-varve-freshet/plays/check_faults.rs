//! One flipped bit at an honest member while it checks the dealings, beside exposed parties that follow the protocol.
#[path = "shared/adaptive.rs"]
mod adaptive;
#[path = "../../../varve-keys/tests/common/mod.rs"]
mod common;
#[path = "shared/rules.rs"]
mod shared;
use adaptive::*;
use shared::*;
use std::sync::atomic::Ordering::SeqCst;
use varve::session::{KEY, ONE};

/// The fault strikes member 1: in its decapsulation key, or in its check of the last dealer.
fn play(n: usize, fault: &str, fewer: usize) -> String {
    KEY.store(u16::from(fault == "key"), SeqCst);
    ONE.store(u16::from(fault == "one dealer") * n as u16, SeqCst);
    let w = world(n);
    let (s, f) = (&w.setup, w.setup.f);
    let exposed = Corrupt(&w, span(2, f + 1 - fewer));
    let mut all = Branch::new(&w, &span(1, n));
    let joins = all.round(&w, |_| Posts::new());
    let deals = all.round(&w, |_| joins.clone());
    let said = all.round(&w, |_| deals.clone());
    let complained = if said[0].is_empty() { 0 } else { complaints(&said[0]) };
    let next = all.round(&w, |_| said.clone());
    let frame = frame_of(s, &joins);
    let mut loot = Loot::new(s, &frame, &deals);
    exposed.1.iter().for_each(|&j| loot.seed(&exposed.seed(j)));
    let answers = loot.answers(&next);
    let signed = all.end(&w, next);
    let table = all.table(s).unwrap();
    let certified = all.certified(s, &signed);
    let joins = list(s, &joins);
    let gained = gains(&w, &table, &joins, |u| loot.points(&table, u));
    let exposed = f - fewer;
    format!(
        "N = {n}, exposed {exposed}, fault {fault}: complaints {complained}, answers {answers}, certified {certified}, {gained}"
    )
}

#[test]
fn one_flipped_bit() {
    for n in [4, 7, 10, 25] {
        for (fault, fewer) in [("none", 0), ("key", 0), ("key", 1), ("one dealer", 0)] {
            println!("play: {}", play(n, fault, fewer));
        }
    }
}
