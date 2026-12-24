//! Requests, programs and messages that a party or the coordinator refuses, each beside one that passes.
mod common;

use common::moves::*;
use common::programs::{CUT, Exact, Products};
use common::{KID, Moves, Turn, ask, bit, dealt, parties, terms};
use harness::Meter;
use mldsa::{Q, ring};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::lab::Data;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Cut, Factors, Family, Form, MOST_NUMBERS, Parties, Program, Ring};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Abort, hash};

fn small() -> (Products, Vec<Keys>, Request) {
    let p = Products::new(&terms(6, 2), parties(2, 5, 5), 12, 1).unwrap();
    let keys = dealt(&p.terms, SEEDS);
    let request = ask(&mut Meter::new(6), &keys, &p.plan, SEEDS, 0).unwrap().1;
    (p, keys, request)
}

fn salt(keys: &Keys, number: u64) -> Salt {
    Salt::draw(keys, &KID, &SEEDS.get("salt", keys.me, number))
}

#[test]
fn requests() {
    let (p, keys, good) = small();
    let start = |j: usize, number, r: &Request| {
        Run::start(&keys[j], salt(&keys[j], number), r, b"", p.plan.clone()).err()
    };
    assert_eq!(start(1, 0, &good), None);
    assert_eq!((start(1, 1, &good), start(5, 0, &good)), (Some(Abort::Order), Some(Abort::Order)));
    let changes: [fn(&mut Request); 7] = [
        |r| r.kid[0] ^= 1,
        |r| r.setup[63] ^= 1,
        |r| r.salts.swap(1, 2),
        |r| r.outsiders = 1,
        |r| (r.preparers, r.outsiders) = (15, 16),
        |r| r.preparers = 15 | 64,
        |r| r.preparers = 15 | 32,
    ];
    for change in changes {
        let mut bad = good.clone();
        change(&mut bad);
        assert_eq!(start(1, 0, &bad), Some(Abort::Order));
    }
    let (bytes, mut long) = (good.encode(), good.encode());
    assert_eq!(Request::decode(&bytes), Ok(good.clone()));
    long[136] = 0xff;
    for bad in [&bytes[..bytes.len() - 1], &bytes[..139], &[&bytes[..], &[0]].concat(), &long] {
        assert_eq!(Request::decode(bad), Err(Abort::Malformed));
    }
    assert_ne!(good.name(b""), good.name(b"g"));
}

#[test]
fn a_set_up_on_other_terms() {
    let (p, keys, good) = small();
    for other in [Terms { f: 1, ..p.terms }, Terms { long: Long::Keccak, ..p.terms }, p.terms] {
        let plan = Products::new(&other, parties(2, 5, 5), 12, 1).unwrap().plan;
        assert_eq!(Run::start(&keys[0], salt(&keys[0], 0), &good, b"", plan).is_ok(), other == p.terms);
    }
}

#[test]
fn programs() {
    let (t, base) = (terms(6, 2), parties(2, 5, 6));
    let build = |parties, more: &dyn Fn(&mut Program)| {
        let mut p = Program::new(&t, parties);
        let x = p.source(Family::All, Ring::Bit, 8);
        p.keep(Form::product(x, x, None), 31, 0);
        more(&mut p);
        p.finish().is_ok()
    };
    assert!(build(base, &|_| {}));
    let sets = [
        Parties { wide: 15, ..base },
        Parties { narrow: 3, ..base },
        Parties { wide: 62, ..base },
        Parties { outsiders: 33, ..base },
        Parties { outsiders: 64, ..base },
        Parties { folds: false, ..base },
    ];
    assert!(sets.into_iter().all(|parties| !build(parties, &|_| {})));
    let with = |good: bool, more: &dyn Fn(&mut Program, bool)| build(base, &|p| more(p, good)) == good;
    let pick = |good: bool, a: u32, b: u32| if good { a } else { b };
    let cut = Cut { group: 4, bits: 11, kept: 9, offset: 0 };
    let number = |p: &mut Program, owner: usize, weight: u32, count: usize| {
        let (x, side) =
            (p.source(Family::Known(1, 0), Ring::Bit, count), p.source(Family::All, Ring::Residue, count));
        let tie = p.tie(side);
        p.numbers(owner, &[(x, weight)], Factors::Direct(tie, 1));
    };
    type Case<'a> = &'a dyn Fn(&mut Program, bool);
    let cases: [Case; 15] = [
        &|p, g| {
            let x = p.source(Family::Known(0, 0), Ring::Bit, 8);
            let y = p.source(Family::Known(pick(g, 0, 1) as usize, 0), Ring::Bit, 8);
            p.claim(Form::product(x, y, None));
        },
        &|p, g| _ = p.input(pick(g, 4, 5) as usize, Ring::Bit, 8, 1),
        &|p, g| _ = p.input(0, Ring::Bit, 8, pick(g, 1, 0) as usize),
        &|p, g| _ = p.source(Family::Known(pick(g, 0, 5) as usize, 0), Ring::Bit, 8),
        &|p, g| _ = p.source(Family::Known(0, pick(g, 6, 3)), Ring::Bit, 8),
        &|p, g| _ = p.source(Family::One(pick(g, 3, 7)), Ring::Residue, 8),
        &|p, g| _ = p.of_set(pick(g, 3, 1), 8, 0),
        &|p, g| _ = p.loose(Ring::K, 1, 5, pick(g, 31, 15), 1),
        &|p, g| _ = p.sum(pick(g, 3, 35), 8, 1),
        &|p, g| _ = p.cut(3, pick(g, 8, 9) as usize, cut, 1),
        &|p, g| {
            let x = p.source(Family::All, Ring::Bit, 8);
            p.open(Form::linear(x), pick(g, 7, 3), 0);
        },
        &|p, g| {
            let (x, y) = (
                p.source(Family::All, Ring::Bit, 8),
                p.source(Family::All, Ring::Bit, pick(g, 8, 9) as usize),
            );
            p.xor(x, y);
        },
        &|p, g| number(p, pick(g, 1, 2) as usize, 1, 8),
        &|p, g| number(p, 1, pick(g, (1 << 23) - 1, 1 << 23), 8),
        &|p, g| number(p, 1, 1, MOST_NUMBERS + !g as usize),
    ];
    assert!(cases.into_iter().all(|case| with(true, case) && with(false, case)));
}

#[test]
fn turns_and_forms() {
    let (p, keys, request) = small();
    let mut log = Vec::new();
    let mut lie = |turn: Turn| log.push((turn.sent.to_vec(), turn.replies[0].clone()));
    play(&p.terms, &p, 0, Moves { rules: 0, enter: &NOBODY, alter: None, lie: &mut lie });
    let (k, last) = (&keys[0], p.plan.rounds() + 1);
    let upto = |steps: usize| {
        let mut run = Run::start(k, salt(k, 0), &request, b"", p.plan.clone()).unwrap().0;
        for step in 0..steps {
            run.take(k, &log[step].1).unwrap();
            assert_eq!(run.send(k).unwrap(), log[step + 1].0[0]);
        }
        run
    };
    assert!(upto(last).finish(&log[last].1).is_ok());
    let refused = |mut run: Run, first: Result<(), Abort>, why, step: usize| {
        assert_eq!(first, Err(why));
        assert_eq!((run.take(k, &log[step].1), run.send(k).err()), (Err(Abort::Order), Some(Abort::Order)));
        assert_eq!(run.finish(&log[last].1), Err(Abort::Order));
    };
    for step in [0, 1, 2] {
        let mut run = upto(step);
        let early = run.send(k).map(drop);
        refused(run, early, Abort::Order, step);
        let mut run = upto(step);
        let short = run.take(k, &log[step].1[1..]);
        refused(run, short, Abort::Malformed, step);
        let mut run = upto(step);
        run.take(k, &log[step].1).unwrap();
        let again = run.take(k, &log[step].1);
        refused(run, again, Abort::Order, step);
        let mut run = upto(step);
        let end = run.finish(&log[last].1).map(drop);
        refused(run, end, Abort::Order, step);
    }
    let mut run = upto(1);
    let fill = run.take(k, &[log[1].1[0], log[1].1[1] | 0x10]);
    refused(run, fill, Abort::Malformed, 1);
    for (reply, why) in [(vec![0; 32], Abort::Test), (vec![0; 31], Abort::Malformed)] {
        let mut run = upto(last);
        let end = run.finish(&reply).map(drop);
        refused(run, end, why, last);
    }
    let mut run = upto(last);
    assert!(
        run.finish(&log[last].1).is_ok() && run.finish(&log[last].1).is_err() && run.bits(p.x).is_empty()
    );

    let relay = |step: usize, change: fn(&mut Vec<Vec<u8>>)| {
        let mut relay = Relay::new(p.plan.clone(), &request.name(b""));
        (0..step).for_each(|s| drop(relay.round(&log[s].0).unwrap()));
        let mut sent = log[step].0.clone();
        change(&mut sent);
        (relay.round(&sent).err(), relay.round(&log[step].0).err())
    };
    for step in [0, 1, last] {
        assert_eq!(relay(step, |m| m[2].push(0)), (Some(Abort::Malformed), Some(Abort::Order)));
        assert_eq!(relay(step, |m| m[0].push(0)), (Some(Abort::Malformed), Some(Abort::Order)));
        assert_eq!(relay(step, |m| m[1].truncate(1)), (Some(Abort::Malformed), Some(Abort::Order)));
        assert_eq!(relay(step, |m| drop(m.pop())), (Some(Abort::Order), None));
    }
    assert_eq!(relay(1, |m| m[2][1] |= 0x10).0, Some(Abort::Malformed));
    assert_eq!(relay(last, |_| {}), (None, Some(Abort::Order)));
}

#[test]
fn residues_out_of_range_and_missing_values() {
    let e = Exact::new(&terms(3, 1), parties(1, 3, 3), 44).unwrap();
    let ends = |alter: Option<Hook>, lie: &mut dyn FnMut(Turn)| {
        play(&e.terms, &e, 0, Moves { rules: 0, enter: &NOBODY, alter, lie }).ends[0].err()
    };
    let over = |value: u32| move |b: &mut [u8]| b[..3].copy_from_slice(&value.to_le_bytes()[..3]);
    assert_eq!(ends(None, &mut change(&e, e.sum.0, None, over(Q))), Some(Abort::Malformed));
    assert_eq!(ends(None, &mut change(&e, e.sum.0, None, over(Q - 1))), Some(Abort::Test));
    let squares = e.plan.place_of_public(e.squares);
    assert_eq!(ends(None, &mut residues(&e, squares, 52, |x| ring::mul(10, x))), Some(Abort::Test));
    let forgets = |_, run: &mut Run| *run.handed_mut(e.cut.0) = Data::None;
    assert_eq!(
        (ends(Some(&forgets), &mut |_| {}), ends(Some(&NOBODY), &mut |_| {})),
        (Some(Abort::Order), None)
    );
}

/// Party 0 hands in a term that its pad moves to q - 1, which makes a group void.
#[test]
fn a_void_group_stands_and_cannot_be_dropped() {
    let e = Exact::new(&terms(3, 1), parties(1, 3, 3), 44).unwrap();
    let keys = dealt(&e.terms, SEEDS);
    let alter = |me, run: &mut Run| {
        let (g, mut pad) = (run.digest(), vec![0; 52 + 44]);
        if let (0, Data::Residues(term)) = (me, run.handed_mut(e.cut.0)) {
            hash::residues(&mut keys[0].pair_stream(1, "seed-engine/pad", &[&[2, 0], &g]), &mut pad);
            term[9] = ring::sub(Q - 1, pad[52 + 9]);
        }
    };
    let with = |lie: &mut dyn FnMut(Turn)| {
        play(&e.terms, &e, 0, Moves { rules: 0, enter: &NOBODY, alter: Some(&alter), lie })
    };
    let mut cells = Vec::new();
    let end = with(&mut |turn: Turn| {
        if turn.step == 2 {
            cells = turn.sent[0][e.plan.sent_at(e.cut.0, 0)].to_vec();
        }
    });
    e.check(&end);
    assert!((0..3).all(|j| bit(end.run(j).public_bits(e.cut.2), 9 / CUT.group) == 1));
    assert!(cells[0] == 4 && cells[2 + 11..2 + 16] == [0; 5]);
    let end = with(&mut |turn: Turn| {
        for v in [1, 2].into_iter().filter(|_| turn.step == 2) {
            turn.replies[v][e.plan.reply_at(e.cut.0, v).start] = 0;
        }
    });
    assert_eq!(end.passed(&[0, 1, 2]), 0);
}
