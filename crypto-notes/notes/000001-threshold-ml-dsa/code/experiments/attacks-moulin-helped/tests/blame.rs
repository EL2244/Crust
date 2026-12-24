//! Packed Moulin: false tags in the round in which the helpers leave, beside an honest coordinator.
#![allow(clippy::result_large_err)]
#[path = "../../../moulin/majority/support/run.rs"]
mod run;

use attacks_moulin_helped::report;
use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use moulin_majority::committee::Task;
use moulin_majority::sealed::{HASH, MARK, ZEROS};
use moulin_majority::select::Selector;
use moulin_majority::wire::TAG;
use std::cell::RefCell;
use std::rc::Rc;

/// The messages of round 18, which hold the echo that commits.
const COMMIT: usize = 17;

/// The bytes that the cheater changes in its message of round 18, from the set, its count of signers and its own place.
type Lie = fn(sealed: bool, m: usize, w: usize, place: usize) -> Vec<usize>;

/// The coordinator picks sets until a signature comes or no set is left. Helpers leave with their last message.
fn play(t: usize, n: usize, cheater: u8, sealed: bool, lie: Lie) -> String {
    let mut world = run::World::new(n, Seeds::Fixed("blame"));
    world.sealed = sealed;
    let on = world.keygen(&mut Meter::new(n), &world.committee(t, 0, n), 0).ok().unwrap();
    let (mut meter, plan) = (Meter::new(n), Rc::new(RefCell::new((Vec::new(), Vec::new()))));
    let seen = plan.clone();
    meter.tamper(move |hop, mut message| {
        let (bytes, helpers): &(Vec<usize>, Vec<u8>) = &seen.borrow();
        let (index, late) = (hop.party as u8 + 1, hop.phase != Phase::Offline || hop.step > COMMIT);
        if hop.phase == Phase::Offline && hop.step == COMMIT && hop.from_party && index == cheater {
            bytes.iter().for_each(|&byte| message[byte] ^= 1);
        }
        (!late || !helpers.contains(&index)).then_some(message)
    });
    let (mut selector, mut failed, mut silent) = (Selector::new(n, t, 4), 0, Vec::<u8>::new());
    let end = loop {
        let Some(pick) = selector.pick(&Vec::from_iter(1..=n as u8)) else { break "no set is left" };
        let (set, k, w) = selector.widen(&pick);
        let place = set.iter().position(|&i| i == cheater).filter(|_| k > 0);
        let helpers = if k > 0 { set[w..].to_vec() } else { Vec::new() };
        plan.replace((place.map_or(Vec::new(), |place| lie(sealed, set.len(), w, place)), helpers));
        let task = Task::batch(&on, &set, 4, k, w).unwrap();
        let signed = world.prepare(&mut meter, &on, 0, task.clone()).and_then(|mut batch| {
            let left = batch.left();
            world.sign(&mut meter, &mut batch, 0, &task, &left, &run::framed(b"", b"m"))
        });
        match signed {
            Ok(all) if all.iter().any(|sig| stock::verifies(on.key.bytes(), b"", b"m", sig)) => {
                break "then a signature";
            }
            Ok(_) => {}
            Err(found) => {
                silent.extend(found.silent.iter().filter(|&&i| i != cheater));
                selector.note(&found);
                failed += 1;
            }
        }
    };
    let honest = selector.named().iter().filter(|&&i| i != cheater).count();
    let found = selector.named().contains(&cheater)
        || selector.pairs().iter().any(|p| p.0 == cheater || p.1 == cheater);
    format!(
        "{t} of {n}, layer {}: {failed} failed, honest parties named {honest} and counted silent {}, cheater {}, {end}",
        if sealed { "on" } else { "off" },
        silent.len(),
        if found { "named or in a pair" } else { "not found" }
    )
}

/// Where the tags of the echo start in the last message of a helper.
fn echo(sealed: bool, m: usize) -> usize {
    if sealed { (MARK + HASH) * (m - 1) + ZEROS } else { 0 }
}

/// A corrupt helper sends a false tag to the first signer, or to all. They complain in the next round.
#[test]
fn complaints_on_a_helper() {
    let one: Lie = |sealed, m, w, place| Vec::from_iter((place >= w).then(|| echo(sealed, m)));
    let all: Lie = |sealed, m, w, place| {
        Vec::from_iter((0..w).filter(|_| place >= w).map(|r| echo(sealed, m) + TAG * r))
    };
    for (t, n, cheater) in [(7, 10, 9), (17, 25, 24)] {
        for (lie, whom) in [(one, "one signer"), (all, "all signers")] {
            for (sealed, layer) in [(false, "off"), (true, "on")] {
                report(
                    &format!("false tags for {whom}, {}", play(t, n, cheater, sealed, lie)),
                    &format!(
                        "false tags for {whom}, {t} of {n}, layer {layer}: 1 failed, honest parties named 0 and \
                         counted silent 0, cheater named or in a pair, then a signature"
                    ),
                );
            }
        }
    }
}

/// A corrupt signer sends a false view tag for the last helper, whose last message then stays shut. The helper has ended
/// and answers nothing more.
#[test]
fn a_shut_last_message() {
    for (t, n) in [(7, 10), (17, 25)] {
        report(
            &format!("a false view tag, {}", play(t, n, 1, true, |_, m, _, _| vec![MARK * (m - 2)])),
            &format!(
                "a false view tag, {t} of {n}, layer on: 1 failed, honest parties named 0 and counted silent 0, \
                 cheater named or in a pair, then a signature"
            ),
        );
    }
}
