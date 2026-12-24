//! A coordinator refuses the blocks of other pools, and calls no attempt that has no admissible challenge.
#[allow(dead_code)]
mod common;
use common::bound::{self, Step};
use common::rig::{CTX, MSG, small};
use common::{Run, Source};
use harness::Meter;
use harness::seed::Seeds;
use pingo::Abort::Refused;
use pingo::bound::Form;
use pingo::coordinator::Coordinator;
use pingo::engine::{Coins, Layout};
use pingo::key::Key;
use pingo::names::CELL_BYTES;
use pingo::session::Pool;
use std::sync::Arc;

const SEEDS: Seeds = Seeds::Fixed("pools");

fn layout(blocks: usize) -> Layout {
    Layout { blocks, attempts: 2 }
}

fn plain(keys: &[Arc<Key>], blocks: usize, number: u64) -> Run {
    common::pool(&mut Meter::new(7), keys, layout(blocks), Source::Middle(0), SEEDS, number, &|_, _| {})
        .unwrap()
}

fn sealed(keys: &[Arc<Key>], form: Form, blocks: usize, number: u64) -> bound::Run {
    let keys = bound::bind_as(keys, form);
    bound::pool(&mut Meter::new(7), &keys, layout(blocks), Source::Middle(0), SEEDS, number, false).unwrap()
}

/// The last block of three, at the coordinators of a smaller pool, of a pool under another name, and of the same name
/// with no coins yet. The block still signs at its own coordinator.
#[test]
fn a_block_of_another_pool_is_refused() {
    let keys = small();
    let (mut early, request) = Coordinator::new(keys[0].group().clone(), keys[0].set(), layout(3)).unwrap();
    let name = |k: &Arc<Key>| {
        Pool::name(k.clone(), &request, layout(3), &SEEDS.get("name", k.set()[k.place()], 0)).unwrap().1
    };
    early.named(&keys.iter().map(name).collect::<Vec<_>>()).unwrap();
    assert_eq!(early.names()[0], plain(keys, 3, 0).coordinator.names()[0]);
    for c in [plain(keys, 2, 0).coordinator, plain(keys, 3, 1).coordinator, early] {
        let mut run = plain(keys, 3, 0);
        let sent = run.commits(2);
        let block = || run.coordinator.committed(2, &sent).unwrap();
        assert_eq!(c.reveal(block(), CTX, MSG).err(), Some(Refused));
        let (mut s, each) = run.coordinator.reveal(block(), CTX, MSG).unwrap();
        let sent = run.reveals(&each).unwrap();
        assert_eq!(c.revealed(&mut s, &sent).err(), Some(Refused));
        let request = run.coordinator.revealed(&mut s, &sent).unwrap();
        let sent = run.scores(2, &request).unwrap();
        assert_eq!([c.passing(&s, &sent).err(), c.scored(&mut s, &sent).err()], [Some(Refused); 2]);
        let request = run.coordinator.scored(&mut s, &sent).unwrap().unwrap().1;
        let sent = run.proofs(2, &request).unwrap();
        assert_eq!(c.proved(&mut s, &sent).err(), Some(Refused));
        let each = run.coordinator.proved(&mut s, &sent).unwrap();
        let sent = run.answers(&each).unwrap();
        assert!(run.end(2, s, &sent).all());
    }
}

/// The same in the bound forms.
#[test]
fn a_bound_block_of_another_pool_is_refused() {
    for (form, blocks, number) in
        [(Form::Bound, 2, 0), (Form::Bound, 3, 1), (Form::Late, 2, 0), (Form::Late, 3, 1)]
    {
        let (c, mut run) = (sealed(small(), form, blocks, number).coordinator, sealed(small(), form, 3, 0));
        let sent = run.commits(2);
        let block = || run.coordinator.committed(2, &sent).unwrap();
        assert_eq!(c.reveal(block(), CTX, MSG).err(), Some(Refused));
        let (mut s, each) = run.coordinator.reveal(block(), CTX, MSG).unwrap();
        let sent = run.all(&bound::reveal(), &each).unwrap();
        assert_eq!(c.revealed(&mut s, &sent).err(), Some(Refused));
        let each = run.coordinator.revealed(&mut s, &sent).unwrap();
        let sent = run.active(2, &Step::Score, &each).unwrap();
        assert_eq!(c.scored_from(&mut s, &sent, 0).err(), Some(Refused));
        let each = run.coordinator.scored_from(&mut s, &sent, 0).unwrap().unwrap().1;
        let sent = run.all(&Step::Prove, &each).unwrap();
        assert_eq!([c.unsealed(&s, &sent).err(), c.proved(&mut s, &sent).err()], [Some(Refused); 2]);
        let each = run.coordinator.proved(&mut s, &sent).unwrap().unwrap();
        let sent = run.all(&Step::Answer, &each).unwrap();
        assert!(run.end(2, s, &sent).all());
    }
}

/// A pool with no name relays no coins and commits no block, and a pool takes no second name.
#[test]
fn a_pool_has_one_name() {
    let (g, set, sent) = (small()[0].group(), small()[0].set(), vec![vec![0; 64 + 2 * CELL_BYTES]; 3]);
    let coins = || Coins { masked: vec![0; 2], digest: [0; 64] };
    let mut c = Coordinator::new(g.clone(), set, layout(1)).unwrap().0;
    assert_eq!(c.coins(&vec![Vec::new(); 5]).err(), Some(Refused));
    c.coins_dealt(coins());
    assert_eq!(c.committed(0, &sent).err(), Some(Refused));
    assert!(c.named(&vec![vec![1; 32]; 5]).is_ok() && c.committed(0, &sent).is_ok());
    assert_eq!(c.named(&vec![vec![2; 32]; 5]).err(), Some(Refused));
    let group = pingo::bound::Group::dealt(g.clone(), Form::Bound);
    let mut c = pingo::bound::Coordinator::new(&group, set, layout(1), &[3; 32]).unwrap().0;
    c.coins_dealt(coins());
    assert_eq!(c.committed(0, &sent).err(), Some(Refused));
    assert!(c.named(&vec![vec![1; 32]; 5]).is_ok() && c.committed(0, &sent).is_ok());
    assert_eq!(c.named(&vec![vec![2; 32]; 5]).err(), Some(Refused));
}

/// The request of Prove with the score of one slot added to that of the next, so that the sum stays in the window.
#[cfg(feature = "lab")]
fn moved(call: &[u8], slot: usize) -> Vec<u8> {
    let (mut out, at, next) = (call.to_vec(), 4 + 2 * slot, 4 + 2 * ((slot + 1) % 3));
    let score = |at: usize| u16::from_le_bytes([call[at], call[at + 1]]);
    out[next..next + 2].copy_from_slice(&((score(at) + score(next)) & 8191).to_le_bytes());
    out[at..at + 2].fill(0);
    out
}

/// With no admissible challenge a coordinator calls no attempt, although both sums pass. A signer sends zeros, and
/// refuses a call whose sum passes.
#[cfg(feature = "lab")]
#[test]
fn an_attempt_with_no_admissible_challenge_is_not_called() {
    let keys = common::dealt(&pingo::params::row(5, 7, 3).unwrap(), &[0, 2, 3, 5, 6], SEEDS).1;
    let bar = |on| keys[0].group().steering.barred.store(on, std::sync::atomic::Ordering::Relaxed);
    let zeros = vec![vec![0; 4]; 3];

    let mut run = plain(&keys, 1, 0);
    let (mut s, request) = run.before_score(0);
    let sent = run.scores(0, &request).unwrap();
    let call = run.coordinator.scored(&mut s, &sent).unwrap().unwrap().1;
    bar(true);
    assert_eq!(run.coordinator.passing(&s, &sent), Ok(2));
    assert_eq!(run.coordinator.scored(&mut s, &sent), Ok(None));
    let mut run = plain(&keys, 1, 0);
    let request = run.before_score(0).1;
    assert_eq!(run.scores(0, &request).as_ref(), Ok(&zeros));
    (0..3).for_each(|p| assert_eq!(run.at(p).prove(&moved(&call, p)).err(), Some(Refused)));

    for form in [Form::Bound, Form::Late] {
        bar(false);
        let mut run = sealed(&keys, form, 1, 0);
        let (mut s, sent) = run.scored(0);
        let call = run.coordinator.scored_from(&mut s, &sent, 0).unwrap().unwrap().1.swap_remove(0);
        bar(true);
        assert_eq!(run.coordinator.scored_from(&mut s, &sent, 0), Ok(None));
        let mut run = sealed(&keys, form, 1, 0);
        assert_eq!(run.scored(0).1, zeros);
        (0..3).for_each(|p| assert_eq!(run.at(p).step(&Step::Prove, &moved(&call, p)).err(), Some(Refused)));
    }
}
