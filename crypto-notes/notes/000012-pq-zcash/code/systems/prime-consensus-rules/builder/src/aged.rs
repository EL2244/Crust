//! Step counts of payments from old notes, on a chain of 1,030 epochs.

use crate::names::*;
use crate::prover::Mode;
use crate::toy::*;
use crate::wallet::*;

pub fn main(mode: Mode) {
    let (mut w, now) = (World::new(mode, true), 1030);
    let mut notes = std::collections::BTreeMap::new();
    while w.chain.epoch() < now {
        let age = now - w.chain.epoch();
        if [2, 26, 103, 1027].contains(&age) {
            notes.insert(age, w.deposit(&[100, 200]).made);
        }
        w.close_epoch();
    }
    w.prover.take_steps();
    let history = w.history(vec![]);
    w.report("index of 1,030 epochs, nearly all empty, and their Range");
    for ages in [&[2, 26][..], &[103, 103], &[1027]] {
        let spent: Vec<&Owned> = ages.iter().enumerate().map(|(i, a)| &notes[a][i]).collect();
        let live: Vec<_> = spent.iter().map(|n| history.live(&w.prover, &n.note, now)).collect();
        let plan = w.plan(&spent, &[40, 30], now);
        let (step, list) = plan.pay(0..plan.slots.len(), w.chain.entries[now as usize].1, &List::default(), true);
        let bun = w.prover.small(["PayL", "PayLL"][ages.len() - 1], &live.iter().collect::<Vec<_>>(), step);
        let stamp = w.approve(&plan, &bun, &list);
        w.report(&format!("payment from notes aged {ages:?} epochs"));
        let tx = w.tx(&plan, &stamp);
        w.mine(vec![crate::chain::Item::Tx(tx)]);
        w.prover.take_steps();
    }
}
