//! The public values of honest runs under the sealed layer, as support/counts.rs prints them.
//! Arguments: plain or packed, T, N, the first key, the count of keys and the count of batches for each.
#![allow(clippy::result_large_err)]
#[path = "../support/counts.rs"]
mod counts;
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use moulin_core::field::{Fp, Scalar};
use moulin_core::shamir::Fit;
use moulin_core::statistic::admitted;
use moulin_majority::committee::Task;
use moulin_majority::select::Selector;
use moulin_majority::sign;
use moulin_majority::suite::PARAMS;
use std::cell::RefCell;
use std::rc::Rc;

fn opened<F: Scalar>(indices: &[u8], f: usize, rows: &[&[F]]) -> Vec<F> {
    Fit::at_zero(indices, f).open(&rows.concat()).expect("honest points fit")
}

fn main() {
    let packs = std::env::args().nth(1).as_deref() == Some("packed");
    let [t, n, first, keys, batches] = counts::numbers();
    let (t, n, message) = (t as usize, n as usize, run::framed(b"", b"m"));
    let calm = || Meter::new(n).with_threaded_parties();
    counts::spread(first, keys, |key| {
        let mut world = run::World::new(n, Seeds::Run((1 << 32) + key));
        let committee = world.committee(t, 0, n);
        let shared = world.keygen(&mut calm(), &committee, 0).ok().expect("a key");
        let mut selector = Selector::new(n, t, counts::ATTEMPTS);
        let pick = selector.pick(&Vec::from_iter(1..=n as u8)).expect("a set");
        let (set, k, w) = if packs { selector.widen(&pick) } else { (pick.parties.clone(), 0, 0) };
        assert_eq!(k > 0, packs);
        let task = Task::batch(&shared, &set, counts::ATTEMPTS, k, w).unwrap();
        let (holders, f) = (task.group.points(&task.group.holders), shared.committee.f());
        let batch = |_| {
            let (mut meter, log, reader) =
                (calm(), Rc::new(RefCell::new(Vec::new())), holders[0] as usize - 1);
            let kept = log.clone();
            meter.tamper(move |hop, message| {
                if !hop.from_party && hop.party == reader {
                    kept.borrow_mut().push(message.clone());
                }
                Some(message)
            });
            let mut batch = world.prepare(&mut meter, &shared, 0, task.clone()).ok().expect("a batch");
            let (bits, live) = (counts::range_bits(&log.borrow(), k.max(1)), batch.left());
            let attempt = |&number: &u8| {
                // The opened value follows from the holders' points, which the online rounds send.
                let held = |i: &u8| world.nodes[*i as usize - 1].batch.as_ref().unwrap();
                let own = |i| held(i).attempts[number as usize].as_ref().unwrap();
                let mask = opened(&holders, f, &Vec::from_iter(holders.iter().map(|i| &own(i).mask[..])));
                let (public, mu) =
                    (batch.attempts[number as usize].as_ref().unwrap(), shared.key.mu(&message));
                let v = sign::challenge(&batch, &mu, public, &sign::image(&shared.key, &mask)).map(|pick| {
                    let points =
                        Vec::from_iter(holders.iter().map(|i| [sign::statistic(held(i), &pick, own(i))]));
                    opened(&holders, f, &Vec::from_iter(points.iter().map(|p| &p[..])))[0]
                });
                let coin = opened(&holders, f, &Vec::from_iter(holders.iter().map(|i| &own(i).coin[..])));
                let cell = coin[1..].iter().position(|&bit| bit == Fp::ONE).expect("r lies in a cell");
                let mut meter = calm();
                let made = world.sign(&mut meter, &mut batch, 0, &task, &[number], &message).ok().unwrap();
                made.iter().for_each(|made| stock::assert_verifies(shared.key.bytes(), b"", b"m", made));
                let accepted = meter.of(Phase::Online).rounds == 6;
                assert!(
                    v.is_none_or(|v| admitted(&PARAMS, v)[cell] == accepted),
                    "the verdict is the model's"
                );
                v.map(|v| (v, accepted, !made.is_empty()))
            };
            let seen = Vec::from_iter(live.iter().map(attempt));
            counts::line(&bits, &live, &seen)
        };
        (0..batches).map(batch).collect()
    });
}
