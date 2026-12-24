//! Boxes whose values have unset bytes are freed as zeros. What an unset byte holds depends on the build, so each test
//! finds a box by its size, and counts those that are wiped and those that are not.
mod blocks_support;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod engine_support;

use blocks_support::freed;
use common::bound::{Signer, Step};
use common::{Source, bound, rig};
use pingo::bound::Form;
use pingo::engine::{Engine, Layout, Next, Relay, Replies};
use pingo::memory::Wiped;
use pingo::params;

/// The words of a proved block, of the stage of a pool, of the stage of an engine and of a claim.
const PROVED: usize = 45;
const STAGE: usize = if cfg!(feature = "lab") { 44 } else { 43 };
const ROUND: usize = 23;
const CLAIM: usize = 31;

/// A call that runs when this value drops.
struct Runs<F: FnOnce()>(Option<F>);

impl<F: FnOnce()> Drop for Runs<F> {
    fn drop(&mut self) {
        self.0.take().expect("one call")()
    }
}

/// The counts of wiped and of other blocks of some words that a call frees.
fn during(words: usize, call: impl FnOnce()) -> (usize, usize) {
    freed(Runs(Some(call)), words)
}

#[test]
fn a_box_is_wiped_at_its_drop_and_at_a_move_out() {
    assert_eq!(freed(Wiped::new([7usize; 9]), 9), (1, 0));
    let (held, mut out) = (Wiped::new([7usize; 9]), [0; 9]);
    assert_eq!(during(9, || out = pingo::unboxed!(held)), (1, 0));
    assert_eq!(out, [7; 9]);
    assert_eq!(freed(Box::new([7usize; 9]), 9), (0, 1), "the control");
    blocks_support::control();
}

/// Three signers hold a proved block. It goes at Answer, at a refused Answer, at close or with the pool.
#[test]
fn a_proved_block_is_freed_wiped() {
    for end in 0..4 {
        let mut run = rig::passing();
        let each = run.before_answer(0).2;
        let found = during(PROVED, || match end {
            0 => drop(run.answers(&each).unwrap()),
            1 => (0..5).for_each(|p| assert!(run.at(p).answer(&each[p][..9]).is_err())),
            2 => (0..5).for_each(|p| run.at(p).close(0)),
            _ => run.pools.clear(),
        });
        assert_eq!(found, (3, 0), "plain, end {end}");
        for form in [Form::Bound, Form::Late] {
            let mut run = bound::ready_as(form, 2, 2, Source::Middle(0));
            let each = run.before_answer(0).1;
            let found = during(PROVED, || match end {
                0 => drop(run.all(&Step::Answer, &each).unwrap()),
                1 => (0..5).for_each(|p| assert!(run.at(p).step(&Step::Answer, &each[p][..99]).is_err())),
                2 => (0..5).for_each(|p| run.at(p).pool.close(0)),
                _ => run.signers.clear(),
            });
            assert_eq!(found, (3, 0), "bound, end {end}");
        }
    }
}

/// Prove frees no copy of the block that it keeps.
#[test]
fn prove_frees_no_copy() {
    let mut run = rig::passing();
    let request = run.before_prove(0, 0).unwrap().2;
    assert_eq!(during(PROVED, || drop(run.proofs(0, &request).unwrap())), (0, 0), "plain");
    for form in [Form::Bound, Form::Late] {
        let mut run = bound::ready_as(form, 2, 2, Source::Middle(0));
        let each = run.before_prove(0).1;
        assert_eq!(during(PROVED, || drop(run.all(&Step::Prove, &each).unwrap())), (0, 0), "bound");
    }
}

/// A pool and an engine hold their stages in boxes, so their fields fill them and a move copies no unset byte. The
/// bound forms add a list, a pointer and a flag with 7 unset bytes.
#[test]
#[cfg(not(feature = "lab"))]
fn a_pool_and_an_engine_have_no_room_of_a_larger_stage() {
    let word = size_of::<usize>();
    assert_eq!(size_of::<pingo::session::Pool>(), 4 * word);
    assert_eq!(size_of::<pingo::bound::Pool>(), 9 * word);
    assert_eq!(size_of::<Engine>(), 18 * word + 64);
}

/// The box of the stage goes with the pool, at any stage.
#[test]
fn the_stage_of_a_pool_is_freed_wiped() {
    let mut run = rig::passing();
    assert_eq!(freed(std::mem::take(&mut run.pools), STAGE), (5, 0), "plain");
    let mut run = bound::ready_as(Form::Bound, 2, 2, Source::Engine);
    let steps = run.at(0).log.as_ref().unwrap().len();
    for left in 0..=steps {
        assert_eq!(freed(run.at(0).copy_before(left).pool, STAGE), (1, 0), "{left} steps before the last");
    }
}

/// Five signers wait for the echo, each with a box that waits and the box of a stage that refuses. Both go after the
/// echo, a false one, another step or none.
#[test]
fn the_box_of_a_waiting_pool_is_freed_wiped() {
    let mut run = bound::ready_as(Form::Late, 2, 2, Source::Middle(0));
    let echo = |p: &mut Signer| p.log.as_ref().unwrap().last().unwrap().1.clone();
    let each: Vec<Vec<u8>> = (0..5).map(|p| echo(run.at(p))).collect();
    for p in 0..5 {
        let (mut before, log) = (run.at(p).copy_before(2), run.at(p).log.clone().unwrap());
        let found = during(STAGE, || drop(before.pool.ready(&log[log.len() - 2].1).unwrap()));
        assert_eq!(found, (0, 0), "Ready moves the box and frees no copy");
    }
    for end in 0..5 {
        let mut waiting: Vec<Signer> = (0..5).map(|p| run.at(p).copy_before(1)).collect();
        let found = during(STAGE, || {
            for (p, mut s) in waiting.drain(..).enumerate() {
                match end {
                    0 => s.pool.echo(&each[p]).unwrap(),
                    1 => assert!(s.pool.echo(&[0; 32]).is_err()),
                    2 => assert!(s.pool.echo(&each[p][1..]).is_err()),
                    3 => assert!(s.pool.toss(&[]).is_err()),
                    _ => {}
                }
            }
        });
        assert_eq!(found, (10, 0), "end {end}");
    }
}

/// The counts for blocks of some words in each round of five engines up to the last, and at the drop of the engines.
fn rounds(words: usize, last: usize) -> Vec<(usize, usize)> {
    let held = engine_support::group(&params::row(5, 7, 3).unwrap(), 1);
    let (layout, pid) = (Layout { blocks: 3, attempts: 2 }, [5; 64]);
    let start = |h: &engine_support::Held| Engine::start_on(&h.parts(), &pid, layout).unwrap();
    let (mut engines, mut sent): (Vec<_>, Vec<_>) = held.iter().map(start).unzip();
    let (mut relay, mut counts) = (Relay::new(&held[0].d, &pid, layout), Vec::new());
    while !engines.is_empty() && counts.len() < last {
        let replies = match relay.round(&std::mem::take(&mut sent)).unwrap() {
            Replies::All(one) => vec![one; held.len()],
            Replies::Last(each, _) => each,
        };
        let before = std::mem::take(&mut engines);
        counts.push(during(words, || {
            for (i, e) in before.into_iter().enumerate() {
                if let Next::Send(e, out) = e.step_on(&held[i].parts(), &replies[i]).unwrap() {
                    engines.push(e);
                    sent.push(out);
                }
            }
        }));
    }
    counts.push(freed(engines, words));
    counts
}

/// The last round of the circuit frees no copy of the first claim. Each level of the check, and Open, frees the claim
/// of the round before. A claim also goes with its engine.
#[test]
fn a_claim_is_freed_wiped() {
    assert_eq!(rounds(CLAIM, 27)[24..], [(0, 0), (5, 0), (5, 0), (5, 0)]);
    assert_eq!(rounds(CLAIM, 99)[25..], [vec![(5, 0); 5], vec![(0, 0); 2]].concat());
}

/// The box of the stage goes with the engine: in the circuit, in the check, at Verdict or once it has passed.
#[test]
fn the_stage_of_an_engine_is_freed_wiped() {
    for last in [0, 9, 27, 30] {
        assert_eq!(rounds(ROUND, last)[last], (5, 0), "after round {last}");
    }
    assert_eq!(rounds(ROUND, 99)[30..], [(5, 0), (0, 0)]);
}
