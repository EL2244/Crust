//! Approvals of a resharing, and a planted share (specification, section 6). The last f parties of the old committee
//! are corrupt. The crate leaves approvals to its caller, so a host is a table of approvals here. Where an old party
//! finds no approval, an impostor runs in its place. Coordinator, cheaters and impostors run the crate's code, so the
//! coordinator ends a run at the first public test that fails.
use crate::run::{World, framed};
use crate::{keyed, layer, upto};
use attacks_moulin_helped::{at_zero, forges, true_s1};
use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_core::pack::Vector;
use moulin_helped::committee::batch;
use moulin_majority::committee::{Committee, KEY, Share, Shared, Task};
use moulin_majority::coordinator::Failure;
use moulin_majority::suite::{D, DQ};
use moulin_majority::wire::{Cut, Field, Route, reply};
use moulin_majority::{Abort, key_file};
use std::cell::{Cell, RefCell};
use std::ops::Range;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq)]
enum Role {
    Give,
    Take,
}

/// Tests 4 and 5 of Admit: a start spends one approval for its role. All approvals of a play name one move.
fn spends(table: &mut Vec<Role>, role: Role, reads_role: bool) -> bool {
    table.iter().position(|&r| r == role || !reads_role).map(|k| table.remove(k)).is_some()
}

/// Shares of a key that the cheaters make on machines of their own, under the public part of the true sharing.
fn false_shares(on: &Shared) -> Vec<Option<Share>> {
    let (c, mut own) = (&on.committee, World::new(on.committee.n(), Seeds::Fixed("cheaters")));
    own.keygen(&mut Meter::new(c.n()), &own.committee(c.t(), c.f(), 0, c.n()), 0).ok().unwrap();
    own.nodes.into_iter().map(|node| Some(Share { public: on.clone(), ..node.share? })).collect()
}

/// Impostors at these old places. Each holds a false share and the true pair keys with the cheaters. It also gets the
/// ML-KEM key of its place, which only helps the adversary.
fn impostors(world: &mut World, on: &Shared, places: Range<usize>) {
    let (n, mut shares) = (on.committee.n(), false_shares(on));
    for i in places {
        let mut share = shares[i].take().unwrap();
        for c in n - on.committee.f()..n {
            let known = &world.nodes[c].share.as_ref().unwrap().pair_keys[KEY * i..KEY * (i + 1)];
            share.pair_keys[KEY * c..KEY * (c + 1)].copy_from_slice(known);
        }
        world.nodes[i].share = Some(share);
    }
}

/// A resharing from this set to the second half of the machines, and the last round in which place 1 sent a message.
/// Its term leaves in round 4.
fn reshare(world: &mut World, on: &Shared, set: &[u8], to: &Committee) -> (Result<Shared, Failure>, usize) {
    let (mut meter, last) = (Meter::new(world.nodes.len()), Rc::new(Cell::new(0)));
    let seen = last.clone();
    meter.tamper(move |hop, message| {
        seen.set(if hop.party == 0 && hop.from_party { hop.step + 1 } else { seen.get() });
        Some(message)
    });
    (world.reshare(&mut meter, on, 0, set, to, to.n()), last.get())
}

/// Whether the shares on these machines, all of one committee, give a key that forges.
fn forge_with(world: &World, on: &Shared, machines: Range<usize>) -> bool {
    let shares = Vec::from_iter(world.nodes[machines].iter().filter_map(|node| node.share.as_ref()));
    let rows = Vec::from_iter(shares.iter().map(|s| &s.mod_q[..1_280]));
    !shares.is_empty() && forges(on, &at_zero(&Vec::from_iter(shares.iter().map(|s| s.index)), &rows))
}

/// So many parties from the first on, and the last f.
fn beside_cheaters([_, f, n]: [usize; 3], honest: usize) -> Vec<u8> {
    (1..=honest as u8).chain((n - f + 1) as u8..=n as u8).collect()
}

/// One host is party 1 of both committees, and all other new parties are cheaters. Its operator has approved to take,
/// twice, and no honest party has approved to give.
fn two_takes(shape @ [t, f, n]: [usize; 3], sealed: bool, reads_role: bool) -> bool {
    let (mut world, on) = keyed(shape, sealed);
    let (to, mut table) = (world.committee(t, f, n, n), vec![Role::Take; 2]);
    let [gives, takes] = [Role::Give, Role::Take].map(|role| spends(&mut table, role, reads_role));
    impostors(&mut world, &on, usize::from(gives)..1);
    assert!(takes && reshare(&mut world, &on, &beside_cheaters(shape, 1), &to).1 >= 3);
    forge_with(&world, &on, n + 1..2 * n)
}

#[test]
fn two_approvals_to_take_serve_as_one_to_give() {
    for (shape, sealed) in [([2, 1, 3], true), ([2, 1, 3], false), ([3, 2, 5], true)] {
        let got = [false, true].map(|reads_role| two_takes(shape, sealed, reads_role));
        println!(
            "play: {shape:?}, {}: the cheaters forge without the role, and with it: {got:?}",
            layer(sealed)
        );
        assert_eq!(got, [true, false]);
    }
}

/// All new parties are cheaters, and so many honest old parties of the set have approved to give. It gives whether the
/// cheaters forge, the last round in which place 1 sent, and the test on which it stopped.
fn misled(shape @ [t, f, n]: [usize; 3], sealed: bool, approvals: usize) -> (bool, usize, Option<Abort>) {
    let (mut world, on) = keyed(shape, sealed);
    let to = world.committee(t, f, n, n);
    impostors(&mut world, &on, approvals..t - f);
    let last = reshare(&mut world, &on, &beside_cheaters(shape, t - f), &to).1;
    (forge_with(&world, &on, n..2 * n), last, world.nodes[0].aborted)
}

#[test]
fn t_less_f_misled_approvals_hand_over_the_key() {
    for shape in [[2, 1, 3], [3, 2, 5]] {
        let got = [0, 1].map(|approvals| misled(shape, true, approvals).0);
        println!("play: {shape:?}: the cheaters forge after 0 and 1 honest approvals: {got:?}");
        assert_eq!(got, [false, true]);
    }
    // Beside an impostor, party 1 refuses the echo of round 3. Under the layer that round does not open at all.
    for (sealed, stop, last) in [(false, Some(Abort::FalseTag), 4), (true, None, 6)] {
        let got = [1, 2].map(|approvals| misled([3, 1, 5], sealed, approvals));
        println!(
            "play: [3, 1, 5], {}: forgery, last round and stop of party 1 after 1 and 2 approvals: {got:?}",
            layer(sealed)
        );
        assert_eq!(got, [(false, 3, stop), (true, last, None)]);
    }
}

#[test]
fn f_plus_one_old_shares_give_the_key_after_a_move() {
    let (mut world, on) = keyed([3, 1, 5], true);
    let to = world.committee(3, 2, 5, 5);
    assert!(reshare(&mut world, &on, &[1, 2, 3], &to).0.is_ok());
    let got = [3..5, 4..5, 5..8, 5..7].map(|machines| forge_with(&world, &on, machines));
    println!("play: forgery from f + 1 and from f shares of the old committee, then of the new one: {got:?}");
    assert_eq!(got, [true, false, true, false]);
}

/// The valid signatures on a message from four attempts of the new committee, and the valid key files from four more.
fn signs(world: &mut World, on: &Shared, old: &[u8]) -> [usize; 2] {
    let (n, meter, m) = (on.committee.n(), &mut Meter::new(world.nodes.len()), framed(b"", b"approved"));
    let task = batch(on, &upto(n), &upto(on.committee.t()), 8, 0, 0).unwrap();
    let mut desk = world.prepare(meter, on, n, &task).ok().unwrap();
    let left = desk.batch().left();
    let signed = world.sign_short(meter, &mut desk, n, &task, &left[..4], &m).ok().unwrap();
    let filed = world.sign_file_long(meter, &mut desk, n, &task, &left[4..], on, old).ok().unwrap();
    let valid =
        |s: &&Vec<u8>| key_file::read_on(&key_file::write(on, old, s), on.committee.clone()).is_some();
    let verifies = |s: &&Vec<u8>| stock::verifies(on.key.bytes(), b"", b"approved", s);
    [signed.iter().filter(verifies).count(), filed.iter().filter(valid).count()]
}

/// A false share is written to the disk of party 1. The listed parties hold false shares, under the pair keys of the
/// false sharing or under the true ones, and the set moves the key. Then the true shares come back, and the move runs
/// again toward the same description. The driver refuses a new party that holds a share, as test 4 of Admit asks.
fn planted(shape @ [t, f, n]: [usize; 3], set: &[u8], false_at: &[u8], true_keys: bool) -> String {
    let (mut world, on) = keyed(shape, true);
    let s1 =
        |nodes: &[crate::run::Node]| true_s1(&Vec::from_iter(nodes.iter().filter_map(|x| x.share.as_ref())));
    let (key, mut shares, mut kept) = (s1(&world.nodes[..n]), false_shares(&on), Vec::new());
    for i in false_at.iter().map(|&i| i as usize - 1) {
        let (mut share, old) = (shares[i].take().unwrap(), world.nodes[i].share.take().unwrap());
        if true_keys {
            share.pair_keys.copy_from_slice(&old.pair_keys);
        }
        world.nodes[i].share = Some(share);
        kept.push((i, old));
    }
    let to = world.committee(t, f, n, n);
    let first = match reshare(&mut world, &on, set, &to) {
        (Ok(next), _) => {
            let (public, secret) = (next.key.bytes() == on.key.bytes(), s1(&world.nodes[n..]) == key);
            let [signed, filed] = signs(&mut world, &next, &on.name);
            format!(
                "all confirm, true public key {public}, true s1 {secret}, {signed} signatures, {filed} key files"
            )
        }
        (Err(Failure::Abort(abort)), round) => {
            format!("the coordinator ends on {abort:?}, party 1 last sent in round {round}")
        }
        _ => panic!("a resharing has no findings"),
    };
    kept.into_iter().for_each(|(i, share)| world.nodes[i].share = Some(share));
    format!("{first}; a second move passes: {}", reshare(&mut world, &on, set, &to).0.is_ok())
}

#[test]
fn a_planted_share_moves_a_false_key() {
    let stored = |s1, [a, b]: [usize; 2]| {
        let first = format!("all confirm, true public key true, true s1 {s1}, {a} signatures, {b} key files");
        format!("{first}; a second move passes: false")
    };
    let ends = |on, round| {
        format!(
            "the coordinator ends on {on}, party 1 last sent in round {round}; a second move passes: true"
        )
    };
    let plays = [
        ("2 of 3, beside a cheater", [2, 1, 3], &[1, 3][..], &[1, 3][..], false, stored(false, [0, 0])),
        ("2 of 3, true shares", [2, 1, 3], &[1, 3], &[], false, stored(true, [3, 3])),
        ("2 of 3, beside honest party 2", [2, 1, 3], &[1, 2], &[1], false, ends("Missing", 3)),
        ("the same, true pair keys", [2, 1, 3], &[1, 2], &[1], true, ends("FalseRelation", 6)),
        ("3 of 5, beside two cheaters", [3, 2, 5], &[1, 4, 5], &[1, 4, 5], false, stored(false, [0, 0])),
        ("3 of 5, true shares", [3, 2, 5], &[1, 4, 5], &[], false, stored(true, [4, 2])),
    ];
    for (name, shape, set, false_at, true_keys, due) in plays {
        let got = planted(shape, set, false_at, true_keys);
        println!("play: {name}: {got}");
        assert_eq!(got, due);
    }
}

/// With the layer off, the coordinator hands on the last list of the tag test, and each new party tests it itself.
#[test]
fn beside_a_true_honest_share_the_new_parties_refuse_at_tags() {
    let (mut world, on) = keyed([2, 1, 3], false);
    let mut share = false_shares(&on).remove(0).unwrap();
    share.pair_keys.copy_from_slice(&world.nodes[0].share.as_ref().unwrap().pair_keys);
    world.nodes[0].share = Some(share);
    let (to, mut meter, last) =
        (world.committee(2, 1, 3, 3), Meter::new(6), Rc::new(RefCell::new(vec![vec![]; 2])));
    let seen = last.clone();
    meter.tamper(move |hop, message| {
        if hop.step == 7 && hop.from_party {
            seen.borrow_mut().push(message.clone());
        }
        Some(message)
    });
    assert!(world.reshare(&mut meter, &on, 0, &[1, 2], &to, 3).is_err());
    let (group, form) =
        (Task::reshare(&on, &[1, 2], &to).unwrap().group, [Vector::values(D), Vector::values_q(DQ)]);
    let fields = [Field::new(&group, Route::Echo, b"tag test", &group.news(), &group.news(), &form)];
    let cuts = Vec::from_iter((0..5).map(|p| Cut::message(&fields, p, &last.borrow()[p]).unwrap()));
    let list = reply(&fields, &group, &cuts, &[], &[]);
    let got = [3, 4, 5].map(|i| world.nodes[i].reshare.as_mut().unwrap().round(&list.to(i - 1)).err());
    println!("play: the new parties end on {got:?}");
    assert_eq!(got, [Some(Abort::FalseRelation); 3]);
}
