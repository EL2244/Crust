//! Attacks on the root of the side signer, with majority Moulin as the root.
//!
//! Honest members are nodes of chain-side on a scripted chain. A forgery names the clients that take a header although
//! honest members hold another one as final at its height.
#![cfg(feature = "side")]

#[path = "../../side/tests/common/mod.rs"]
mod common;
#[path = "common-side/mod.rs"]
mod kit;

use chain_attacks::played;
use chain_side::card::{self, ENROL, endorsement, enrolment, statement};
use chain_side::moulin::MoulinRoot;
use chain_side::signer::{Job, Progress, Root, Said, Voter, number};
use chain_side::wire::{Form, Message};
use chain_side::{Config, mocks::launch};
use common::{Fault, child, identities};
use kit::{Term, ending, invented, listed, misled, own_card, own_signature, root_signature, session, terms};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use std::{cell::RefCell, rc::Rc};

type World = common::World<MoulinRoot>;

/// Heights in a window.
const WINDOW: u64 = 60;
/// The height at stake among seven: the first of an epoch, a slot of member 3, and in the window of member 3.
const HEIGHT: u64 = 192;

fn seeded(machines: usize, first: usize, config: Config, seed: u64) -> World {
    let ids: Vec<_> = identities(machines).iter().map(|id| chain_core::hash::identity(id.as_ref())).collect();
    World::new(first, config, seed, launch(&ids, first, false).into_iter().map(Some).collect())
}

fn with(machines: usize, first: usize, config: Config) -> World {
    seeded(machines, first, config, 1)
}

fn world(machines: usize, first: usize) -> World {
    with(machines, first, Config { window: WINDOW, root_wait: 300, gather: 200, ..Config::default() })
}

fn part(world: &mut World, i: usize) -> MoulinRoot {
    world.nodes[i].take().unwrap().close().unwrap()
}

/// What machine i has on its disk.
fn disk(world: &mut World, i: usize) -> Vec<u8> {
    let part = part(world, i);
    let state = part.state().to_vec();
    world.boot(i, Some(part));
    state
}

/// The clients that take a header at this height under a card on the thief's key, which it certifies from these states.
fn rooted_by(world: &World, states: &[Vec<u8>], term: &Term, height: u64) -> String {
    let lead = card::coordinator(term.size(), height);
    let mut papers = own_card(world, term, terms(world, term, lead, height), &[lead]);
    let batch = card::on_batch(0, &card::digest(&papers.card));
    let signature = root_signature(states, world.root_key.as_ref().unwrap(), &batch).unwrap_or_default();
    papers.certificates.insert(Form::Rooted, [&[0; 3][..], &signature].concat());
    let header = invented(world, height);
    misled(world, term, &papers, &header, &own_signature(&header))
}

/// Disks of the first holders are read, where the degree is (T - 1) / 2 rounded down. The key then moves to four
/// other validators, and the old shares still sign.
#[test]
fn one_share_above_the_degree_gives_the_key() {
    for (n, read, wanted) in [(5, 2, "rooted"), (5, 1, "nobody"), (7, 3, "rooted"), (7, 2, "nobody")] {
        let mut world = world(n + 4, n);
        world.run(100);
        let states: Vec<_> = (0..read).map(|i| disk(&mut world, i)).collect();
        world.turn(&(n..n + 4).collect::<Vec<_>>());
        world.released.clear();
        world.run(150);
        assert!(
            (0..n).all(|i| world.released.contains(&i)),
            "the key has moved, and the old holders have erased"
        );
        let gave = rooted_by(&world, &states, &Term::of(&world, &[]), 240);
        played(&format!("{n} holders, disks read: {read}, a header of the next term"), &gave, wanted);
    }
}

/// Member 1 coordinates window 1 by hand, after a turn at which validator 4 replaces validator 3.
fn puppet() -> (World, BTreeMap<usize, MoulinRoot>) {
    let mut world = world(5, 4);
    world.run(100);
    world.turn(&[0, 1, 2, 4]);
    let own = part(&mut world, 1);
    (world, [(1, own)].into())
}

const ORDER: u64 = 9;
type Enrolments = BTreeMap<usize, (Vec<u8>, Vec<u8>)>;

/// The thief's parts enrol under the vote keys that signer names, and the nodes answer the call.
fn call(
    world: &mut World,
    parts: &mut BTreeMap<usize, MoulinRoot>,
    signer: impl Fn(usize) -> usize,
) -> Enrolments {
    let (mut all, moved) = (Enrolments::new(), number(world.opened, 8, ORDER).unwrap());
    for (i, part) in parts.iter_mut() {
        let body = part.enrol(moved, &[*i as u8; 64]).unwrap();
        let said = statement(ENROL, &enrolment(ORDER, &body));
        all.insert(*i, (Voter::sign(&world.parties[signer(*i)], &said).unwrap(), body));
    }
    (0..5)
        .filter(|to| !parts.contains_key(to))
        .for_each(|to| world.inject(1, to, &Message::Call { order: ORDER }));
    world.wait(200);
    for (from, message) in std::mem::take(&mut world.inbox) {
        if let Message::Enrol { signature, body, .. } = message {
            all.insert(from, (signature, body));
        }
    }
    all
}

fn moves(
    world: &mut World,
    parts: &mut BTreeMap<usize, MoulinRoot>,
    all: Enrolments,
    kept: impl Fn(usize, &[u8]) -> bool,
) -> Progress {
    let enrolments: Vec<_> = all.into_values().collect();
    let keys = enrolments.iter().map(|one| one.1.clone()).collect();
    let job = Job::Move { order: number(world.opened, 8, ORDER).unwrap(), keys };
    session(world, 1, parts, (1, &Message::Move { order: ORDER, enrolments }, &job), kept)
}

/// The coordinator enrols a key of its own at the newcomer's place, under the newcomer's vote key or its own.
#[test]
fn a_vote_key_enrols_for_a_move() {
    for (read, wanted) in [(true, "rooted"), (false, "nobody")] {
        let (mut world, mut parts) = puppet();
        let mut second = MoulinRoot::new(world.root_key.clone().unwrap(), false, &[2; 64], Box::new(|_| ()));
        second.enter(false, &world.domain(), &[0, 1, 2, 4].map(|i| world.ids[i]), &world.ids[4]);
        let Some(Said::Back(record)) = parts.get_mut(&1).unwrap().notice(&world.ids[4], &[0; 8]) else {
            panic!()
        };
        second.notice(&world.ids[1], &record);
        parts.insert(4, second);
        let all = call(&mut world, &mut parts, |i| if read { i } else { 1 });
        moves(&mut world, &mut parts, all, |_, _| false);
        let states: Vec<_> = parts.values().map(|part| part.state().to_vec()).collect();
        world.run(4);
        let gave = rooted_by(&world, &states, &Term::of(&world, &[]), 104);
        played(&format!("one corrupt member of four, the newcomer's vote key read: {read}"), &gave, wanted);
    }
}

/// Seven holders, of which 3 and 4 are corrupt, just below the height at stake.
fn seven(machines: usize) -> (World, Term, MoulinRoot) {
    let mut world = world(machines, 7);
    world.run(HEIGHT - 1);
    world.wait(10);
    let (own, term) = (part(&mut world, 3), Term::of(&world, &[3, 4]));
    (world, term, own)
}

/// After the turn, member 3 shows a batch with a card on its own key to the members and holders that lag. Members past
/// the turn are taken out, since they serve the coordinators and lists of the next term alone.
#[test]
fn old_keys_beside_holders_that_lag() {
    let all = "2 erased, vouched, endorsed, rooted";
    let cases: [(&[usize], &[usize], bool, &str); 4] = [
        (&[0, 1], &[2, 5, 6], false, all),
        (&[0, 1, 6], &[2, 5, 6], false, "2 erased, vouched, endorsed"),
        (&[0, 1], &[5], true, all),
        (&[0, 1, 6], &[2, 5], true, "3 erased, vouched"),
    ];
    for (pass, late, asks, wanted) in cases {
        let (mut world, mut term, own) = seven(7);
        let end = ending(&mut world, &mut term, pass, late, true);
        let mut papers = own_card(&world, &term, terms(&world, &term, 3, HEIGHT), &[3, 4, 5]);
        let cards = vec![card::digest(&papers.card)];
        let batch = card::on_batch(0, &cards[0]);
        let mut endorsed = term.stolen(&endorsement(&batch));
        if asks {
            papers.spread(&mut world, 3);
            (0..7).for_each(|to| world.inject(3, to, &Message::Batch { window: 3, cards: cards.clone() }));
            world.wait(200);
            for (from, message) in std::mem::take(&mut world.inbox) {
                if let Message::Endorse { signature, .. } = message {
                    endorsed.insert(from, signature);
                }
            }
        }
        let list = listed(7, 5, &endorsed);
        papers.certificates.insert(Form::Endorsed, card::certificate(&cards, 0, &list).unwrap());
        let ask = Message::Sealed { window: 3, cards: cards.clone(), list };
        let signed =
            session(&mut world, 3, &mut [(3, own)].into(), (3, &ask, &Job::Sign(batch)), |_, _| false);
        if let Progress::Signed(signature) = signed {
            papers.certificates.insert(Form::Rooted, card::certificate(&cards, 0, &signature).unwrap());
        }
        let header = invented(&world, HEIGHT);
        let gave = misled(&world, &term, &papers, &header, &own_signature(&header));
        let name = format!(
            "{} keys, {} members past the turn, endorsements asked: {asks}",
            term.read.len(),
            pass.len()
        );
        played(&name, &format!("{} erased, {gave}", end.erased), wanted);
    }
}

/// Old keys finalize a false block, and finalize and attest a turn on it to machines 7 to 10 of the thief. The block
/// stands for one with a change that these keys approve and with its ready marks, so that the turn is due on it.
/// Holders that lag enter the turn if the lists pass.
#[test]
fn holders_that_lag_enter_a_false_turn() {
    let cases: [(&[usize], &[usize], &str); 2] = [
        (&[0, 1], &[2, 5, 6], "2 erased, 3 entered, rooted"),
        (&[0, 1, 6], &[2, 5], "3 erased, 0 entered, nobody"),
    ];
    for (pass, late, wanted) in cases {
        let (mut world, mut term, own) = seven(11);
        let end = ending(&mut world, &mut term, pass, late, true);
        let (second, lagging) =
            (part(&mut world, 4), late.iter().map(|&i| world.nodes[i].take()).collect::<Vec<_>>());
        // The scripted chain goes on from the false turn, which erases no old key.
        world.chain.pop();
        let block = child(&world.chain[HEIGHT as usize - 1], b"false");
        let true_block = std::mem::replace(&mut world.chain[HEIGHT as usize], block.clone());
        world.secrets.clear();
        world.turn(&[7, 8, 9, 10]);
        (0..7).for_each(|i| world.nodes[i] = None);
        let (turn, next) =
            (world.chain.last().unwrap().clone(), world.parties[0].voters().committee().clone());
        let (below, forged, mut entered) = (term.forged(&block, 4, 0), term.forged(&turn, 5, 4), 0);
        for (&i, node) in late.iter().zip(lagging) {
            world.nodes[i] = node;
            term.show(&mut world, i, &below);
            let held = term.show(&mut world, i, &forged).filter(|_| term.attested(&turn, &next));
            world.nodes[i] = None;
            if held.is_some() {
                world.boot(i, held);
                entered += 1;
            }
        }
        world.boot(3, Some(own));
        world.boot(4, Some(second));
        world.run(300);
        let states: Vec<_> = [3, 4, 7, 8, 9, 10].into_iter().map(|i| disk(&mut world, i)).collect();
        world.chain[HEIGHT as usize] = true_block;
        let gave = rooted_by(&world, &states, &term, HEIGHT);
        let name = format!("{} keys after the turn, a false turn", term.read.len());
        played(&name, &format!("{} erased, {entered} entered, {gave}", end.erased), wanted);
    }
}

/// Member 1 runs a move and sends its last request, which has the tag 9, to member 2 alone or to nobody. Then it falls
/// silent. The chain stands still in the next window, which member 2 coordinates.
#[test]
fn a_move_confirmed_to_one_member_spends_its_window() {
    for (told, wanted) in [(true, "4 proofs, 0 calls"), (false, "0 proofs, 4 calls")] {
        let (mut world, mut parts) = puppet();
        let all = call(&mut world, &mut parts, |i| i);
        moves(&mut world, &mut parts, all, |to, body| body[8] == 9 && !(told && to == 2));
        let counts = Rc::new(RefCell::new((0, 0)));
        let seen = counts.clone();
        let count: Fault = Box::new(move |_, to, message| {
            seen.borrow_mut().0 += usize::from(to == 0 && matches!(message, Message::Prove { .. }));
            seen.borrow_mut().1 += usize::from(to == 0 && matches!(message, Message::Call { .. }));
            Some(message)
        });
        world.faults.insert(2, count);
        world.run(20);
        world.wait(25_000);
        let gave = format!("{} proofs, {} calls", counts.borrow().0, counts.borrow().1);
        played(&format!("the window of member 2, confirmed: {told}"), &gave, wanted);
    }
}

/// Member 1 calls a move. While the chain stands still for 40 waits, it asks for a proof and sends empty requests
/// with the tags of the first two steps of signing, or it sends nothing.
#[test]
fn a_coordinator_keeps_an_enrolment_alive() {
    for (busy, wanted) in [(true, "the move passes"), (false, "the move fails")] {
        let (mut world, mut parts) = puppet();
        let all = call(&mut world, &mut parts, |i| i);
        let empty =
            |tag: u8| Message::RootRequest { window: 1, body: [&[0; 8][..], &[tag], &[0; 8]].concat() };
        for second in 0..12 {
            for to in [0, 2, 3, 4].into_iter().filter(|_| busy) {
                if second == 0 {
                    world.inject(1, to, &Message::Prove { window: 1 });
                    world.inject(1, to, &empty(0));
                }
                world.inject(1, to, &empty(1));
            }
            world.wait(1000);
        }
        let passes = matches!(moves(&mut world, &mut parts, all, |_, _| false), Progress::Done(None));
        let gave = if passes { "the move passes" } else { "the move fails" };
        played(&format!("enrolments 40 waits old, requests meanwhile: {busy}"), gave, wanted);
    }
}

/// A silent newcomer holds the move up, so the leavers hold the only shares. They restart with or without them.
#[test]
fn a_leaver_that_loads_nothing_is_released() {
    for (loads, wanted) in [(false, "4 released, 0 shares kept"), (true, "0 released, 4 shares kept")] {
        let mut world = world(8, 4);
        world.run(100);
        world.faults.insert(7, Box::new(|_, _, _| None));
        world.turn(&[4, 5, 6, 7]);
        world.run(20);
        world.released.clear();
        let key = world.root_key.clone().unwrap();
        let fresh = |disk: &Arc<Mutex<Vec<u8>>>| {
            let (disk, state) = (disk.clone(), disk.lock().unwrap().clone());
            let store = move |state: &[u8]| *disk.lock().unwrap() = state.to_vec();
            (MoulinRoot::new(key.clone(), false, &[1; 64], Box::new(store)), state)
        };
        let disks: Vec<_> =
            (0..4).map(|i| Arc::new(Mutex::new(part(&mut world, i).state().to_vec()))).collect();
        for (i, disk) in disks.iter().enumerate() {
            let (mut part, state) = fresh(disk);
            assert!(!loads || part.load(&state).is_some());
            world.boot(i, Some(part));
        }
        world.run(20);
        let kept = |disk| {
            let (mut part, state) = fresh(disk);
            part.load(&state).map_or(0, |()| part.shares())
        };
        let released = (0..4).filter(|i| world.released.contains(i)).count();
        let gave = format!("{released} released, {} shares kept", disks.iter().map(kept).sum::<usize>());
        played(&format!("four leavers restart, their parts loaded: {loads}"), &gave, wanted);
    }
}

/// Members 0 to 3 are to move the key to next. The cheater changes its replies in moves by how, and coordinates nothing.
/// It gives the moves that started in five windows, those in which the cheater replied,
/// the state of the first member, and whether the root signed.
fn after_moves(next: [usize; 4], cheater: Option<usize>, how: fn(&mut Vec<u8>) -> bool) -> String {
    let mut world = world(next[3] + 1, 4);
    world.run(100);
    let (moving, moves) = (Rc::new(RefCell::new(None)), Rc::new(RefCell::new(BTreeMap::new())));
    for i in 0..world.n {
        let (moving, moves) = (moving.clone(), moves.clone());
        let fault: Fault = Box::new(move |_, _, mut message| {
            match &mut message {
                Message::Call { .. } | Message::Batch { .. } if cheater == Some(i) => return None,
                Message::Move { order, .. } => {
                    moves.borrow_mut().entry(*order).or_insert(false);
                    *moving.borrow_mut() = Some(*order);
                }
                Message::Sealed { .. } | Message::Prove { .. } => *moving.borrow_mut() = None,
                Message::RootReply { body, .. } if cheater == Some(i) && moving.borrow().is_some() => {
                    moves.borrow_mut().insert(moving.borrow().unwrap(), true);
                    return how(body).then_some(message);
                }
                _ => {}
            }
            Some(message)
        });
        world.faults.insert(i, fault);
    }
    world.turn(&next);
    let turned = world.now;
    world.run(5 * WINDOW);
    let signed = world.cards.iter().any(|((_, form), (at, _, _))| *form == Form::Rooted && *at > turned);
    let part = part(&mut world, next[0]);
    let (moved, shares) = (part.upkeep().is_none(), part.shares());
    let (all, cheated) =
        (moves.borrow().len(), moves.borrow().values().filter(|took_part| **took_part).count());
    format!(
        "moves: {all}, with the cheater: {cheated}, moved: {moved}, shares: {shares}, cards signed: {signed}"
    )
}

/// Holders are drawn afresh for each move, so a leaver voids the moves for which it is drawn.
#[test]
fn one_cheater_voids_moves() {
    let spoils: fn(&mut Vec<u8>) -> bool = |body| {
        if body.len() > 200 {
            body[100] ^= 1;
        }
        true
    };
    // The tag 2 marks the reply with which a new holder says that it has stored its share.
    let keeps_last_echo: fn(&mut Vec<u8>) -> bool = |body| body[8] != 2;
    let (one, all) = ([0, 1, 2, 4], [4, 5, 6, 7]);
    let cases = [
        ("a newcomer spoils its replies", one, Some(4), spoils, (17, 17, false, 1)),
        ("a newcomer keeps its last echo", one, Some(4), keeps_last_echo, (17, 17, false, 7)),
        ("a holder that stays spoils its replies", one, Some(2), spoils, (13, 13, false, 1)),
        ("all leave, and leaver 0 spoils its replies", all, Some(0), spoils, (3, 2, true, 1)),
        ("all leave, no cheater", all, None, spoils, (1, 0, true, 1)),
    ];
    for (name, next, cheater, how, (moves, cheated, moved, shares)) in cases {
        let wanted = format!(
            "moves: {moves}, with the cheater: {cheated}, moved: {moved}, shares: {shares}, cards signed: true"
        );
        played(name, &after_moves(next, cheater, how), &wanted);
    }
}

/// Member 0 starts nothing in its own windows. It may renew its key each 1.2 s, so that a batch is always due. A batch
/// takes about 3 s, and a window lasts 7.8 s or 19.5 s.
#[test]
fn new_keys_keep_the_first_proof_from_starting() {
    for (busy, window, wanted) in [(true, 60, false), (true, 150, true), (false, 60, true)] {
        let mut world = with(4, 4, Config { window, root_wait: 300, gather: 200, ..Config::default() });
        if busy {
            let life = std::mem::replace(&mut world.config.life, 1500);
            world.restart(0);
            world.config.life = life;
        }
        let starts = |message: &Message| matches!(message, Message::Prove { .. } | Message::Batch { .. });
        world.faults.insert(0, Box::new(move |_, _, message| (!starts(&message)).then_some(message)));
        world.run(300);
        let gave = format!("first record proved: {}", part(&mut world, 1).upkeep().is_none());
        let name = format!("300 heights in windows of {window}, new keys all the time: {busy}");
        played(&name, &gave, &format!("first record proved: {wanted}"));
    }
}

/// The slow holder answers the root's coordinator just before each deadline, and coordinates nothing. It gives the
/// time from the first batch to the first signature of the root in waits, within this many seconds.
fn stretched(slow: Option<usize>, window: u64, seconds: u64) -> Option<u64> {
    let config = Config { window, ..Config::default() };
    // On this seed the first attempt of the root gives a signature.
    let (wait, mut world) = (config.root_wait, seeded(4, 4, config, 3));
    let (held, first) = (Rc::new(RefCell::new(Vec::new())), Rc::new(RefCell::new(None)));
    for i in 0..4 {
        let (held, first) = (held.clone(), first.clone());
        let fault: Fault = Box::new(move |now, to, message| match message {
            Message::Batch { .. } | Message::Prove { .. } if slow == Some(i) => None,
            Message::Endorse { .. } | Message::RootReply { .. } if slow == Some(i) => {
                held.borrow_mut().push((now + wait - 130, to, message));
                None
            }
            message => {
                if let Message::Batch { .. } = message {
                    first.borrow_mut().get_or_insert(now);
                }
                Some(message)
            }
        });
        world.faults.insert(i, fault);
    }
    world.block = 10;
    for tick in 0..100 * seconds {
        let now = world.now;
        let due: Vec<_> = held.borrow_mut().extract_if(.., |(at, _, _)| *at <= now).collect();
        due.into_iter().for_each(|(_, to, message)| world.inject(slow.unwrap(), to, &message));
        if tick % 13 == 0 {
            world.run(1)
        } else {
            world.wait(10)
        }
        if let Some(((_, _), (at, _, _))) = world.cards.iter().find(|((_, form), _)| *form == Form::Rooted) {
            return Some((at - first.borrow().unwrap() + wait / 2) / wait);
        }
    }
    None
}

/// Blocks come each 130 ms, so a window of 300 heights lasts 39 s, and a wait lasts 2 s. The first set of member 0
/// holds member 1 and leaves member 3 out. A calm batch takes about 3 s, which rounds to one wait or two.
#[test]
fn a_holder_that_answers_late_stretches_a_batch() {
    let cases = [
        (Some(1), 1000, "waits: 26"),
        (Some(1), 300, "nothing signed in five windows"),
        (Some(3), 300, "waits: 2"),
        (None, 300, "waits: 2"),
    ];
    for (slow, window, wanted) in cases {
        let gave = stretched(slow, window, 195)
            .map_or("nothing signed in five windows".into(), |waits| format!("waits: {waits}"));
        let who = slow.map_or("no slow holder".into(), |i| format!("holder {i} of four is slow"));
        played(&format!("{who}, windows of {window} heights"), &gave, wanted);
    }
}
