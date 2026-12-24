//! Each refusal, with the state after it, beside a call that passes.
mod common;

use common::play::{Play, stock};
use common::{World, last, set_up, terms};
use frazil::key::GROUP_BYTES;
use frazil::keygen::Keygen;
use frazil::profile::Form;
use frazil::view::Name;
use frazil_robust::Abort::{self, Malformed, Order, Test, Used};
use frazil_robust::coordinator::{Answer, Choice, Letters, Schedule, Turn};
use frazil_robust::holder::signer;
use frazil_robust::letter::*;
use frazil_robust::party::Used as Counts;
use frazil_robust::story::{Quarrel, Story};
use frazil_robust::{Approval, Coordinator, Group, Holders, Party, Profile, Share, certificate, items, rule};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::{Keys, Long, Origin, Terms};
use seed_engine::name::Request;
use seed_engine::wire;

const S: u32 = 0b111;

fn world(ideal: bool) -> (World, [Vec<Name>; 3]) {
    let mut w = World::dealt(1, Seeds::Run(2), ideal).small(12);
    w.short = true;
    let items = stock(&mut w);
    (w, items)
}

fn list(w: &World, items: &[Vec<Name>; 3], coin: usize, from: usize, count: usize) -> Play {
    let positions: Vec<_> = (from..from + count).map(|i| (items[0][i], items[1][i])).collect();
    Play::new(w, S, b"m", items[2][coin], &positions)
}

#[test]
fn keys_serve_one_form_on_their_own_holders() {
    let (seeds, p) = (Seeds::Run(1), Profile::robust(1).unwrap());
    let (claims, t) = terms(1, Long::Aes, seeds);
    let share =
        |p: &Profile, j: usize| frazil::lab::deal(p, &set_up(1, Long::Aes, seeds), &[1; 64]).0.remove(j);
    let keys = |j: usize| set_up(1, Long::Aes, seeds).remove(j);
    let party = |p: &Profile, j, k, seed, claims: &Holders| {
        Party::new(share(p, j), keys(k), (&seeds.get("claims", seed, 0), claims), &[1; 64]).map(drop)
    };
    let (base, kems) = (Profile::row(Form::Three, 3, 4, 1).unwrap(), common::kems(1, seeds));
    let (c, digest) = (common::claims(1, seeds), seed_engine::setup::holders(&kems).unwrap());
    let pick = |at: &[usize]| Holders::new(&digest, &at.iter().map(|&i| c[i].clone()).collect::<Vec<_>>());
    let (swapped, short, other) =
        (pick(&[0, 1, 3, 2]).unwrap(), pick(&[0, 1, 2]).unwrap(), Holders::new(&[0; 64], &c).unwrap());
    assert!(pick(&[0, 1, 2, 2]).is_none() && Holders::new(&digest, &[c[0][1..].to_vec()]).is_none());
    assert_eq!(party(&p, 1, 1, 1, &claims), Ok(()));
    let unfilled = Party::new(share(&p, 1), keys(1), (&seeds.get("claims", 1, 0), &claims), &[0; 64]);
    assert_eq!(unfilled.err(), Some(Order));
    for (p, k, seed, claims) in [
        (&base, 1, 1, &claims),
        (&p, 2, 1, &claims),
        (&p, 1, 2, &claims),
        (&p, 1, 1, &swapped),
        (&p, 1, 1, &short),
        (&p, 1, 1, &other),
    ] {
        assert_eq!(party(p, 1, k, seed, claims), Err(Order));
    }
    assert!(
        frazil::Party::new(share(&p, 1), keys(1)).is_err()
            && frazil::Party::new(share(&base, 1), keys(1)).is_ok()
    );
    let pace = Schedule { width: 3, ahead: 0, length: 3, least: 1 };
    let host = |p: &Profile, t: &Terms, claims: &Holders, s| {
        Coordinator::new((share(p, 0).group(), t), claims, s, &[0; 32]).map(drop)
    };
    assert_eq!(host(&p, &t, &claims, pace), Ok(()));
    assert_eq!(host(&base, &t, &claims, pace), Err(Order));
    assert_eq!(host(&p, &Terms { holders: [0; 64], ..t }, &claims, pace), Err(Order));
    assert_eq!(host(&p, &t, &swapped, pace), Err(Order));
    assert_eq!(host(&p, &t, &claims, Schedule { length: 17, ..pace }), Err(Order));
    assert!(frazil::Coordinator::new(share(&p, 0).group(), &t, pace).is_err());
    assert!(Profile::decode(&[4, 3, 4, 1, 1]) == Some(p) && Profile::decode(&[4, 3, 3, 1, 1]).is_none());
    let start = |h: &Holders, t: &Terms, own: usize| {
        h.set_up((t, 1), &kems, (&seeds.get("kem", 1, 0), &seeds.get("claims", own, 0)), &[1; 64]).map(drop)
    };
    let ran = common::real_set_up(&mut Meter::new(4), 1, Long::Aes, seeds).remove(1);
    let make = |h: &Holders, own| h.generate(&ran, &seeds.get("claims", own, 0), &[0; 64]).map(drop);
    assert!(claims.generate(&keys(1), &seeds.get("claims", 1, 0), &[0; 64]).is_err());
    assert!(start(&claims, &t, 1).is_ok() && make(&claims, 1).is_ok());
    // The base refuses the firm set-up on its own list of ML-KEM keys, and named leaves this test to its caller.
    assert_eq!([&p, &base].map(|x| Keygen::new(x, &ran, &kems, &[0; 64]).err()), [Some(Order); 2]);
    assert_eq!([&p, &base].map(|x| Keygen::named(x, &ran, &[1; 64], &[0; 64]).err()), [Some(Order), None]);
    for (h, own) in [(&claims, 2), (&swapped, 1), (&short, 1)] {
        assert_eq!([start(h, &t, own), make(h, own)], [Err(Order); 2]);
    }
    assert_eq!([start(&claims, &Terms { slots: 1, ..t }, 1), make(&other, 1)], [Err(Order); 2]);
    for wide in [Schedule { width: 17, ..pace }, Schedule { ahead: usize::MAX, ..pace }] {
        assert_eq!(host(&p, &t, &claims, wide), Err(Order));
    }
    // The own key, the first point, a tail of zeros and a seed.
    let torn = |from: usize, to: usize, last: u8| {
        let (mut a, mut b) = (share(&p, 1).encode(), keys(1).encode());
        let len = a.len();
        a[from.min(len)..to.min(len)].fill(0);
        b[300] ^= last;
        let stored = (Share::decode(&a).unwrap(), Keys::forged(&b));
        Party::new(stored.0, stored.1, (&seeds.get("claims", 1, 0), &claims), &[1; 64]).map(drop)
    };
    assert_eq!(torn(0, 0, 0), Ok(()));
    let at = GROUP_BYTES;
    for (from, to, last) in
        [(at + 1, at + 33, 0), (at + 97, at + 99, 0), (at + 9000, usize::MAX, 0), (0, 0, 1)]
    {
        assert_eq!(torn(from, to, last), Err(Order));
    }
    let reports = [World::made(&mut Meter::new(4), 1, Long::Aes, seeds), World::dealt(1, seeds, false)]
        .map(|w| w.parties.iter().map(Party::report).collect::<Vec<_>>());
    assert!(
        reports[0].iter().all(|r| *r == reports[0][0] && r.keys == Origin::Run && r.holders == t.holders)
    );
    assert!(reports[1][0].keys != Origin::Run);
    assert!(Profile::robust(0).is_none() && Profile::robust(9).is_none());
}

#[test]
fn letters_and_bodies_of_another_form() {
    let (mut w, items) = world(true);
    let (x, before) = (list(&w, &items, 0, 0, 1), w.parties[1].held());
    let many = seal(&vec![(ABANDON, vec![]); MOST_PARTS + 1]);
    let three = seal(&vec![(SALT, vec![]); 3]);
    let all: [&[u8]; 13] = [
        &three,
        &[],
        &[23],
        &[128, 9, 0, 0],
        &many,
        &[SALT, 0],
        &[ABANDON, 0],
        &[SPEND; 11],
        &x.part(SPEND, &[&[4]]),
        &[NEXT; 10],
        &[ACCOUNT],
        &[ANSWER, 0],
        &[SEAL, 3],
    ];
    all.iter().for_each(|b| assert_eq!(w.parties[1].take(None, b), Err(Malformed), "{b:?}"));
    for kind in [JOIN, STEP, SUMS, KEYS, TAKE, QUESTION] {
        assert_eq!(w.parties[1].take(None, &[kind]), Err(Order));
    }
    for kind in [NEXT, LANES, PLACES, DISPUTE, SKETCH] {
        assert_eq!(w.parties[1].take(None, &x.part(kind, &[])), Err(Used));
    }
    assert!([SHOW, CLOSE, DISMISS].iter().all(|&k| w.parties[1].take(None, &x.part(k, &[])).is_ok()));
    assert_eq!(w.parties[1].held(), before);
    assert!(w.parties[1].take(None, &three[4..]).is_ok());
    // A refused part with no answer does not stop the letter.
    assert_eq!(w.parties[1].take(None, &seal(&[(TAKE, vec![]), (SALT, vec![])])).map(|x| x.len()), Ok(64));
    let order = items::Order { attempts: 1, kits: 0, coins: 0, short: false, late: [0; 32] };
    let bad = |at: usize, x: u8| {
        items::Order::decode(&{
            let mut b = order.encode();
            b[at] = x;
            b
        })
    };
    assert!(
        bad(0, 1) == Ok(order)
            && bad(6, 2) == Err(Malformed)
            && [bad(0, 0), bad(0, 129), bad(3, 3), bad(4, 129)].iter().all(|x| *x == Err(Order))
    );
    let sized = |len: usize| items::Order::decode(&[&order.encode()[..], &[0]].concat()[..len]);
    assert_eq!([38, 39, 40].map(sized), [Err(Malformed), Ok(order), Err(Malformed)]);
}

#[test]
fn the_first_fault_decides_and_ends_the_reading() {
    let (mut w, items) = world(true);
    let (x, before) = (list(&w, &items, 0, 0, 2), w.parties[1].held());
    let parts = [vec![1], vec![2, 3], vec![4]];
    let whole = join(&parts);
    assert_eq!(split(&whole, 3).unwrap(), parts);
    assert!(
        (0..9).all(|len| split(&whole[..len], 3) == Err(Malformed)) && split(&[9, 0, 0, 0, 0, 0], 3).is_err()
    );
    // A refused part with an answer stops the letter, and a cut part stops it before its first part.
    let spend = (SPEND, x.part(SPEND, &[&[3]])[1..].to_vec());
    assert_eq!(w.parties[1].take(None, &seal(&[(JOIN, vec![]), spend.clone()])), Err(Order));
    let mut cut = seal(&[spend.clone(), (ABANDON, vec![]), spend]);
    cut[17] = 1;
    assert!(w.parties[1].take(None, &cut) == Err(Malformed) && w.parties[1].held() == before);
    // The coin is read before the positions.
    for (at, why) in [(15, Malformed), (18, Used), (27, Used)] {
        let (mut b, yes) = (x.out.clone(), x.approval(&w));
        (b[6], b[at]) = (b[6] ^ 1, 1);
        assert!(w.parties[1].take(yes, &b) == Err(why) && w.parties[1].held() == before, "{at}");
    }
}

#[test]
fn batches_count_at_join_and_run_one_at_a_time() {
    let mut w = World::dealt(1, Seeds::Run(2), false).small(3);
    let mut turn = w.coordinator.prepare(3, true).unwrap();
    assert!(w.coordinator.prepare(3, true).is_err() && w.coordinator.begin(b"", b"m").is_err());
    assert_eq!(World::dealt(1, Seeds::Run(2), false).coordinator.round(&[]).err(), Some(Order));
    let mut request = Vec::new();
    for _ in 0..2 {
        let Turn::Send(Letters { number, to }) = turn else { panic!() };
        let one = |l: &(usize, Vec<u8>)| Answer {
            from: l.0,
            number,
            bytes: w.parties[l.0].take(None, &l.1).unwrap(),
        };
        let answers: Vec<_> = to.iter().map(one).collect();
        (request, turn) = (to[1].1.clone(), w.coordinator.round(&answers).unwrap());
    }
    let p = &mut w.parties[1];
    let once = Counts { batches: 1, attempts: 3, lists: 0, served: 0 };
    assert!(p.take(None, &[SALT]) == Err(Order) && p.take(None, &request) == Err(Order) && p.used() == once);
    p.abandon(u64::MAX);
    assert!(p.take(None, &request) == Err(Order) && p.take(None, &[STEP]) == Err(Order));
    assert!(
        p.take(None, &[SALT]).is_ok()
            && p.take(None, &request).is_err()
            && p.used() == once
            && p.held() == [0; 5]
    );
    // A batch of kits alone counts. A call to abandon and discard forget the salt, and the timer of an older batch ends
    // neither the salt nor the batch.
    let mut join = |between: fn(&mut Party)| {
        let mut r = Request::decode(&request[1..]).unwrap();
        (r.salts[1], r.body[0]) = (p.take(None, &[SALT]).unwrap().try_into().unwrap(), 0);
        between(p);
        p.take(None, &[&[JOIN], &r.encode()[..]].concat()).map(|_| p.used())
    };
    assert_eq!([join(|p| drop(p.take(None, &[ABANDON]))), join(Party::discard)], [Err(Order); 2]);
    assert_eq!(join(|p| p.abandon(1)), Ok(Counts { batches: 2, ..once }));
    // A body of 40 bytes is refused, since a case gives a source with no length.
    p.discard();
    let mut r = Request::decode(&request[1..]).unwrap();
    r.body.push(0);
    r.salts[1] = p.take(None, &[SALT]).unwrap().try_into().unwrap();
    assert_eq!(p.take(None, &[&[JOIN], &r.encode()[..]].concat()), Err(Malformed));
    // A request with an outsider is refused before any key is formed.
    p.discard();
    let mut r = Request::decode(&request[1..]).unwrap();
    (r.preparers, r.outsiders, r.salts[1]) = (7, 8, p.take(None, &[SALT]).unwrap().try_into().unwrap());
    assert!(
        p.take(None, &[&[JOIN], &r.encode()[..]].concat()) == Err(Order) && p.inside().0.crew.preparers == 15
    );
    let mut join = |between: fn(&mut Party)| {
        (r.preparers, r.outsiders, r.salts[1]) = (15, 0, p.take(None, &[SALT]).unwrap().try_into().unwrap());
        between(p);
        p.take(None, &[&[JOIN], &r.encode()[..]].concat()).map(|_| p.used().batches)
    };
    assert_eq!(join(|_| {}), Ok(3));
    for mark in [2, 3] {
        p.abandon(mark);
        assert_eq!(p.ahead().is_some(), mark == 2);
    }
    let all = w.coordinator.choice();
    assert_eq!(w.coordinator.choose(all), Err(Order));
    w.coordinator.discard();
    for c in [(16, 1, 1), (15, 31, 1), (15, 15, 0), (15, 15, 9)] {
        let c = Choice { preparers: c.0, signers: c.1, audited: c.2, certify: false };
        assert!(w.coordinator.choose(c) == Err(Order) && w.coordinator.choice() == all);
    }
    assert!([1, usize::MAX].iter().all(|&a| w.coordinator.prepare(a, true).is_err()));
    assert!(w.coordinator.resume().is_err() && w.coordinator.begin(&[0; 256], b"m").err() == Some(Malformed));
    assert!(w.coordinator.prepare(0, true).is_err() && w.coordinator.prepare(129, true).is_err());
    w.choose(|c| c.preparers = 0b11);
    assert!(w.coordinator.prepare(3, true).is_err());
}

/// Reports fix t up to its low part, which no call reads.
#[test]
fn a_coordinator_with_another_low_part_of_t_names_nobody() {
    let mut w = World::dealt(1, Seeds::Run(2), false).small(6);
    let (known, (holders, t)) = (w.parties[0].group(), terms(1, Long::Aes, w.seeds));
    let mut b = known.encode()[..GROUP_BYTES - 6 * 736].to_vec();
    let high = known.t().map(|x| mldsa::round::power2rounds(&x).0.map(|y| y << 13));
    wire::put_values(&mut b, high.as_flattened(), 23);
    let group = Group::decode(&b).unwrap();
    assert!(group.pk() == known.pk() && group.t() != known.t());
    let pace = Schedule { width: 3, ahead: 0, length: 3, least: 1 };
    (w.coordinator, w.short) = (Coordinator::new((&group, &t), &holders, pace, &[0; 32]).unwrap(), true);
    w.sign(&mut Meter::new(4), b"", b"m").unwrap();
    assert_eq!(w.coordinator.counts().events, 0);
}

#[test]
fn a_batch_under_a_held_name_is_refused() {
    for rules in [0, rule::NEW_BATCH] {
        let (seeds, mut m) = (Seeds::Run(2), Meter::new(4));
        let mut w = World::dealt(1, seeds, false).small(3);
        w.short = true;
        w.batch(&mut m);
        let before = w.parties[1].held();
        w.coordinator = World::dealt(1, seeds, false).small(3).coordinator;
        (0..99).for_each(|_| drop(w.coordinator.rest()));
        for (j, p) in w.parties.iter_mut().enumerate() {
            p.leave_out((rules, 0));
            let again = signer(p.group(), j, &seeds.get("claims", j, 0), &seeds.get("coins", j, 0));
            p.inside().0.signer = again.unwrap().0;
        }
        w.batch(&mut m);
        let twice = w.parties[1].held()[1] == 2 * before[1];
        assert_eq!((w.coordinator.counts().lost, twice), ((rules == 0) as u64, rules != 0));
    }
    // The coordinator drops it, names nobody and sends no Spend, which would hit the first one. Dealt batches are not
    // refused.
    let (mut w, _) = world(true);
    let kits = w.parties[1].held()[1];
    w.batches = 0;
    assert!(stock(&mut w).iter().all(Vec::is_empty) && w.parties[1].held()[1] == 2 * kits);
    assert!(w.coordinator.counts().lost == 1 && w.coordinator.active() == 15);
    // A name of zeros does not meet a batch whose digest is not set.
    (w.ideal, w.short, w.size) = (None, true, 2);
    w.coordinator.blank();
    w.batch(&mut Meter::new(4));
    assert_eq!(w.coordinator.counts().lost, 1);
}

#[test]
fn a_list_under_the_short_name_of_an_open_or_held_one_is_refused() {
    for closed in [false, true] {
        let (mut w, first) = world(true);
        let mut x = list(&w, &first, 0, 0, 1);
        x.hand(&mut w, 1).unwrap();
        if closed {
            w.parties[1].take(None, &x.part(CLOSE, &[])).unwrap();
        }
        let second = stock(&mut w);
        assert_eq!(w.parties[1].held()[3..], [!closed as usize, closed as usize]);
        let stock = w.parties[1].inside().1;
        let old = stock.0.remove(0).digest;
        stock.0[0].digest[..8].copy_from_slice(&old[..8]);
        let [mut a, mut b] = [0, 1].map(|coin| list(&w, &second, coin, coin, 1));
        for y in [&mut a, &mut b] {
            y.out[6..14].copy_from_slice(&x.out[6..14]);
        }
        assert!(b.hand(&mut w, 1).is_ok() && a.hand(&mut w, 1) == Err(Used));
    }
}

#[test]
fn letters_that_come_twice_and_answers_that_come_late_or_in_another_order_name_nobody() {
    for slip in ["twice", "late", "order", "sender"] {
        let mut w = World::dealt(1, Seeds::Run(5), slip != "sender").small(3);
        let mut turn = w.coordinator.prepare(3, true);
        if slip != "sender" {
            w.coordinator.discard();
            w.batch(&mut Meter::new(4));
            turn = w.coordinator.begin(b"", b"m");
        }
        let (mut old, mut steps) = (None, 0);
        while let Ok(Turn::Send(Letters { number, to })) = turn {
            assert!(w.coordinator.rest().to.is_empty());
            let one = |l: &(usize, Vec<u8>)| {
                let p = &mut w.parties[l.0];
                let mut yes = Approval::new(p.group(), b"", b"m");
                let first = p.answer(number, &mut yes, &l.1);
                assert!(yes.is_none() == (last(&l.1).0 == LIST && first.is_ok()));
                assert!([number - 1, number].iter().all(|n| p.answer(*n, &mut None, &[CLOSE]) == Err(Order)));
                let bytes = if slip == "twice" { p.answer(number, &mut None, &l.1) } else { first }.ok()?;
                Some(Answer { from: l.0, number, bytes })
            };
            let mut answers: Vec<_> = to.iter().filter_map(one).collect();
            steps += 1;
            match (slip, steps) {
                ("late", 1) => old = Some(Answer { bytes: answers[1].bytes.clone(), ..answers[1] }),
                ("late", 2) => answers[1] = old.take().unwrap(),
                ("order", _) => answers.reverse(),
                ("sender", 3) => (answers[0].from, answers[1].from) = (1, 0),
                _ => {}
            }
            turn = w.coordinator.round(&answers);
        }
        assert_eq!((w.coordinator.named(), turn.err()), (0, (slip == "sender").then_some(Test)));
        assert_eq!(w.coordinator.active(), if slip == "late" { 0b1101 } else { 0b1111 });
        assert_eq!(w.coordinator.prepare(3, true).is_err(), slip == "sender");
        assert_eq!(w.coordinator.stopped(), slip == "sender");
        let p = &mut w.parties[0];
        p.discard();
        assert!(p.answer(0, &mut None, &[SALT]).is_err() && p.answer(1, &mut None, &[SALT]).is_ok());
    }
}

#[test]
fn signers_whose_timers_end_after_a_signature_are_not_late() {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(5), true), Meter::new(4));
    for i in 0..4 {
        w.sign(&mut m, b"", &[i]).unwrap();
        w.parties.iter_mut().for_each(|p| p.forget(u64::MAX));
    }
    assert_eq!(w.coordinator.counts().events, 0);
}

#[test]
fn a_lost_showing_comes_again_and_a_withdrawn_answer_does_not() {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(5), true), Meter::new(4));
    w.batch(&mut m);
    for i in 0..4 {
        let turn = w.coordinator.begin(b"", &[i]).unwrap();
        assert!(matches!(w.drive(&mut m, turn, (b"", &[i])), Turn::Signed(..)));
    }
    assert_eq!(w.coordinator.counts().events, 0);
    let Ok(Turn::Send(Letters { number, to })) = w.coordinator.begin(b"", b"m") else { panic!() };
    let p = &mut w.parties[0];
    assert!(p.answer(number, &mut Approval::new(p.group(), b"", b"m"), &to[0].1).is_ok());
    p.withdraw(u64::MAX);
    assert_eq!(p.answer(number, &mut None, &to[0].1), Err(Used));
    // A list that closes also ends the repeat of a letter that does not name it.
    let p = &mut w.parties[1];
    assert!(p.answer(number, &mut Approval::new(p.group(), b"", b"m"), &to[1].1).is_ok());
    assert!(p.answer(number + 1, &mut None, &[SALT]).is_ok());
    p.withdraw(u64::MAX);
    assert_eq!(p.answer(number + 1, &mut None, &[SALT]), Err(Used));
}

/// Later parts but Take close or erase a list. The answer repeats till the oldest stepped list times out.
#[test]
fn a_release_does_not_come_again_after_a_withdrawal_also_if_its_letter_closed_the_list() {
    let behind: [(u8, &[u8]); 5] =
        [(TAKE, &[]), (CLOSE, &[]), (DISMISS, &[]), (SPEND, &[2]), (SHOW, &[0; 33])];
    for (end, (kind, rest)) in
        [Party::withdraw, Party::forget].into_iter().flat_map(|e| behind.map(|b| (e, b)))
    {
        let (mut w, items) = world(true);
        let mut both = [0, 1].map(|i| list(&w, &items, i, 2 * i, 2));
        for x in &mut both {
            x.round(&mut w).and_then(|_| x.go(&mut w, 2)).unwrap();
            x.step(&w, 0, &x.reply.clone());
        }
        let part = |x: &Play, i: usize| {
            [(NEXT, x.out[1..].to_vec()), (kind, x.part(kind, &[rest])[1..].to_vec())][i].clone()
        };
        let [a, b] = &both;
        for (j, parts, born) in [
            (0, vec![part(b, 0), part(b, 1), (CLOSE, a.part(CLOSE, &[])[1..].to_vec())], 2),
            (1, vec![part(a, 0), part(b, 0), part(a, 1), part(b, 1)], 1),
            (2, vec![part(b, 0), part(a, 0), part(a, 1), part(b, 1)], 1),
        ] {
            let (p, letter) = (&mut w.parties[j], seal(&parts));
            let first = p.answer(7, &mut None, &letter);
            assert!(first.as_ref().is_ok_and(|x| x.len() > 1000), "{kind}");
            end(p, born - 1);
            assert!(p.answer(7, &mut None, &letter) == first, "{kind}");
            end(p, born);
            assert_eq!(p.answer(7, &mut None, &letter), Err(Used), "{kind}");
        }
    }
}

/// One letter begins list 2, steps on it, on list 1 or on none, and closes or erases both. The answer repeats till the
/// timer of list 2 ends, or of list 1 if the step is on it.
#[test]
fn an_answer_does_not_come_again_after_a_withdrawal_also_if_its_letter_began_and_closed_the_list() {
    for (end, kind) in [Party::withdraw, Party::forget].into_iter().flat_map(|e| [(e, CLOSE), (e, DISMISS)]) {
        for (stepped, born) in [(Some(1), 2), (Some(0), 1), (None, 2)] {
            let ((mut w, items), mut twin) = (world(true), world(true).0);
            let mut both = [0, 1].map(|i| list(&w, &items, i, 2 * i, 2));
            let mut parts = vec![(LIST, both[1].out[1..].to_vec())];
            both[0].round(&mut w).and_then(|_| both[1].round(&mut twin)).unwrap();
            both.iter_mut().for_each(|x| x.step(&w, 2, &x.reply.clone()));
            parts.extend(stepped.map(|i: usize| (NEXT, both[i].out[1..].to_vec())));
            parts.extend(both.iter().map(|x| (kind, x.part(kind, &[])[1..].to_vec())));
            let (p, letter) = (&mut w.parties[0], seal(&parts));
            let first = p.answer(7, &mut Approval::new(p.group(), b"", b"m"), &letter);
            assert!(first.is_ok() && p.used().lists == 2 && p.held()[3] == 0, "{kind} {stepped:?}");
            end(p, born - 1);
            assert!(p.answer(7, &mut None, &letter) == first, "{kind} {stepped:?}");
            end(p, born);
            assert_eq!(p.answer(7, &mut None, &letter), Err(Used), "{kind} {stepped:?}");
        }
    }
}

/// Holder 0 has lost its items and is late. It leaves the queue when holder 1 falls silent.
#[test]
fn a_late_holder_is_not_listed_on_older_items() {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(5), true), Meter::new(4));
    w.batch(&mut m);
    w.parties[0].discard();
    w.sign(&mut m, b"", b"m").unwrap();
    w.silent = 0b10;
    w.sign(&mut m, b"", b"n").unwrap();
    assert!(w.coordinator.counts().events == 2 && w.coordinator.active() == 0b1101);
}

/// Holder 0 loses its state. Told of its new link, the coordinator sends it no list, and else one list is lost on it.
#[test]
fn a_holder_on_a_new_link_is_late_at_once_and_costs_no_list() {
    for relink in [true, false] {
        let (mut w, mut m) = (World::dealt(1, Seeds::Run(5), true), Meter::new(4));
        w.batch(&mut m);
        w.parties[0].discard();
        if relink {
            let free = w.coordinator.free();
            assert!(w.coordinator.relink(4) == Err(Order) && w.coordinator.active() == 0b1111);
            assert!(w.coordinator.relink(0).is_ok() && w.coordinator.relink(0).is_ok());
            assert!(w.coordinator.free() == free && w.coordinator.counts().events == 1);
        }
        w.lie = Some(Box::new(move |j, _, _, x| assert!(j > 0 || (!relink && x.is_none()))));
        w.sign(&mut m, b"", b"m").unwrap();
        let c = w.coordinator.counts();
        assert!(c.events == 1 && c.lists == 2 - relink as u64 && w.coordinator.active() == 0b1110, "{c:?}");
    }
    // A second new link takes the one place in the queue and leaves too few preparers, and open work refuses the call.
    let mut w = World::dealt(1, Seeds::Run(5), true);
    w.batch(&mut Meter::new(4));
    assert!(w.coordinator.relink(0).is_ok() && w.coordinator.relink(1).is_ok());
    assert!(w.coordinator.free() == [0; 3] && w.coordinator.named() == 0);
    assert!(w.coordinator.prepare(3, true).is_ok() && w.coordinator.relink(2) == Err(Order));
    assert_eq!(w.coordinator.active(), 0b1101);
}

/// New links make nobody late at a launch, and a holder that was never asked stays active. One letter is enough,
/// delivered or not.
#[test]
fn a_new_link_changes_nothing_before_the_first_letter_for_its_holder() {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(5), true), Meter::new(4));
    let calm = |c: &Coordinator| c.active() == 0b1111 && c.counts().events == 0;
    assert!((0..4).all(|j| w.coordinator.relink(j).is_ok()) && calm(&w.coordinator));
    assert_eq!(w.coordinator.relink(4), Err(Order));
    w.coordinator.choose(Choice { preparers: 0b1011, ..w.coordinator.choice() }).unwrap();
    w.batch(&mut m);
    let free = w.coordinator.free();
    assert!(w.coordinator.relink(2).is_ok() && calm(&w.coordinator) && w.coordinator.free() == free);
    w.sign(&mut m, b"", b"m").unwrap();
    assert!(w.coordinator.relink(2).is_ok() && calm(&w.coordinator));
    assert!(
        w.coordinator.relink(3).is_ok() && w.coordinator.active() == 0b0111 && w.coordinator.free() == [0; 3]
    );
    // Holder 3 prepares and does not sign.
    let mut w = World::dealt(1, Seeds::Run(5), true);
    w.sign(&mut m, b"", b"m").unwrap();
    assert!(w.coordinator.relink(3).is_ok() && w.coordinator.active() == 0b0111);
    // Open work refuses the call only for holders with a letter.
    let mut c = World::dealt(1, Seeds::Run(5), true).coordinator;
    c.choose(Choice { preparers: 0b1011, ..c.choice() }).unwrap();
    assert!(c.prepare(3, true).is_ok() && c.relink(1) == Err(Order) && c.relink(2).is_ok());
    c.discard();
    assert!(calm(&c) && c.relink(1).is_ok() && c.active() == 0b1101);
}

#[test]
fn the_coordinator_asks_no_holder_for_a_65th_batch() {
    let mut w = World::dealt(1, Seeds::Run(5), true).small(2);
    (0..64).for_each(|_| w.batch(&mut Meter::new(4)));
    assert!(w.coordinator.prepare(2, true).is_err() && w.coordinator.counts().events == 0);
    w.sign(&mut Meter::new(4), b"", b"m").unwrap();
}

/// Holder 1 misses its answer in a list, and then the letter on which Dismiss rides. It gets this part with a later one.
#[test]
fn parts_with_no_answer_come_again_after_a_lost_letter() {
    let (mut w, mut m) = (World::dealt(2, Seeds::Run(2), true), Meter::new(7));
    w.lie = Some(Box::new(|j, _, b, x| drop(x.take_if(|_| j == 1 && last(b).0 == NEXT))));
    w.sign(&mut m, b"", b"m").unwrap();
    let mut lie = common::once(2, NEXT, 2, 5);
    w.lie = Some(Box::new(move |j, p, b, x| lie(j, p, b, x)));
    w.silent = 0b10;
    w.sign(&mut m, b"", b"n").unwrap();
    assert!(w.coordinator.active() == 0b111_1001 && w.parties[1].held()[3] == 1);
    (w.lie, w.silent, w.ideal, w.short, w.size) = (None, 0b1000, None, true, 2);
    (0..2).for_each(|_| w.batch(&mut m));
    assert!(w.coordinator.active() == 0b111_0011 && w.parties[1].held()[3..] == [0, 0]);
}

#[test]
fn a_refused_list_leaves_the_approval_and_only_it_gets_an_empty_answer() {
    let (mut w, items) = world(true);
    let (mut bad, good) = (list(&w, &items, 0, 0, 1).out, list(&w, &items, 0, 0, 1).out);
    *bad.last_mut().unwrap() = 9;
    let p = &mut w.parties[1];
    let mut yes = Approval::new(p.group(), b"", b"m");
    assert!(p.answer(1000, &mut yes, &bad) == Err(Used) && yes.is_some());
    let beside = |kind, body: &[u8]| seal(&[(SALT, vec![]), (kind, body.to_vec())]);
    assert_eq!(p.answer(1001, &mut yes, &beside(LIST, &bad[1..])).map(|x| x.len()), Ok(67));
    assert!(p.answer(1002, &mut yes, &beside(SEAL, &[3])) == Err(Malformed) && p.used().served == 1);
    assert!(p.answer(1003, &mut yes, &good).is_ok() && yes.is_none());
    let close = [&[CLOSE], &good[6..14], &good[16..18]].concat();
    assert!(p.answer(1004, &mut None, &close).is_ok());
    p.withdraw(u64::MAX);
    assert!(p.answer(1004, &mut None, &close).is_ok() && p.held()[4] == 1);
    p.discard();
    assert_eq!(p.held(), [0; 5]);
}

#[test]
fn a_refused_list_changes_nothing() {
    let (mut w, items) = world(true);
    let (x, before, other) =
        (list(&w, &items, 0, 0, 3), w.parties[1].held(), World::dealt(1, Seeds::Run(3), true));
    let mut try_it = |change: &dyn Fn(&mut Vec<u8>), approval: Option<Approval>, why: Abort| {
        let mut b = x.out.clone();
        change(&mut b);
        assert!(w.parties[1].take(approval, &b) == Err(why) && w.parties[1].held() == before, "{b:?}");
    };
    let group = other.parties[0].group().clone();
    try_it(&|_| {}, None, Order);
    try_it(&|_| {}, Approval::new(&group, b"", b"m"), Order);
    let mine = World::dealt(1, Seeds::Run(2), true).parties[0].group().clone();
    let yes = || Approval::new(&mine, b"", b"m");
    [0b11, 0b1111, 0b1101, 0b1_0011].iter().for_each(|&s| try_it(&|b| b[1] = s, yes(), Order));
    // The kind, the signers, one batch, the count, the coin, and attempt and kit of each position.
    try_it(&|b| b.truncate(4), yes(), Malformed);
    try_it(&|b| b.push(0), yes(), Malformed);
    try_it(&|b| (b[14] = 0, b.truncate(18)).1, yes(), Malformed);
    try_it(&|b| b[18] = 1, yes(), Malformed);
    try_it(&|b| b[6] ^= 1, yes(), Used);
    [16, 19, 22].iter().for_each(|&at| try_it(&|b| b[at] = 200, yes(), Used));
    try_it(&|b| b[19] = 0, yes(), Used);
    // The first attempt or kit again, at position 1 or 2.
    for (first, again) in [(19, 25), (19, 31), (22, 28), (22, 34)] {
        try_it(&|b| b[again] = b[first], yes(), Used);
    }
    assert!(w.parties[1].take(yes(), &x.out).is_ok());
    assert_eq!(list(&w, &items, 1, 1, 1).hand(&mut w, 1), Err(Used));
    // The same List again closes the first one.
    assert!(w.parties[1].take(yes(), &x.out) == Err(Used) && w.parties[1].held()[3..] == [0, 1]);
    assert_eq!(w.parties[1].held()[..2], [before[0] - 3, before[1] - 3]);
}

#[test]
fn items_are_tested_at_all_places_of_a_list() {
    let (mut w, items) = world(true);
    let (a, k) = (&items[0], &items[1]);
    for last in [(a[0], k[2]), (a[2], k[0]), (a[0], k[0])] {
        let mut x = Play::new(&w, S, b"m", items[2][0], &[(a[0], k[0]), (a[1], k[1]), last]);
        assert_eq!(x.hand(&mut w, 1), Err(Used));
    }
    // A Spend of the coin, or of an item of the first position, closes the list.
    for kind in 0..3 {
        let mut x = list(&w, &items, kind, 2 * kind, 2);
        x.hand(&mut w, 1).unwrap();
        let mut spend = vec![SPEND];
        [x.positions[0].0, x.positions[0].1, x.coin][kind].put(8, &mut spend);
        spend.push(kind as u8);
        assert!(w.parties[1].take(None, &spend).is_ok() && w.parties[1].held()[3..] == [0, kind + 1]);
    }
    // The batch of the coin lacks a signer.
    w.choose(|c| c.preparers = 0b1110);
    let coin = stock(&mut w)[2][0];
    assert_eq!(Play::new(&w, S, b"m", coin, &[(a[6], k[6])]).hand(&mut w, 1), Err(Used));
    assert!(Play::new(&w, 0b1110, b"m", coin, &[(a[6], k[6])]).hand(&mut w, 0).is_ok());
}

/// The first coin has served a list that is gone, and the second one is spent while it is free.
#[test]
fn a_spent_coin_starts_no_list() {
    let (mut w, items) = world(true);
    let mut x = list(&w, &items, 0, 0, 1);
    x.hand(&mut w, 1).unwrap();
    let spend = list(&w, &items, 1, 1, 1).part(SPEND, &[&[2]]);
    for part in [x.part(CLOSE, &[]), x.part(DISMISS, &[]), spend] {
        w.parties[1].take(None, &part).unwrap();
    }
    assert_eq!(w.parties[1].held()[3..], [0, 0]);
    let ends = [0, 1, 2].map(|coin| list(&w, &items, coin, 1, 1).hand(&mut w, 1));
    assert_eq!(ends, [Err(Used), Err(Used), Ok(())]);
}

#[test]
fn a_listed_item_enters_no_second_list() {
    let (mut w, items) = world(true);
    list(&w, &items, 0, 0, 1).hand(&mut w, 1).unwrap();
    let ends = [(1, 0), (0, 1), (1, 1)]
        .map(|(a, k)| Play::new(&w, S, b"m", items[2][1], &[(items[0][a], items[1][k])]).hand(&mut w, 1));
    assert_eq!(ends, [Err(Used), Err(Used), Ok(())]);
}

/// In the audit of a second batch the timer of the first one ends at holder 0, and that of the second one at holder 1.
/// Holder 2 is told to give up, and holder 3 gets commitments of another length.
#[test]
fn attempts_with_no_commitment_are_spent_with_their_batch_in_work() {
    let (mut w, _) = world(true);
    let first = w.parties[0].held()[0];
    w.lie = Some(Box::new(move |j, p, _, _| {
        assert_eq!(p.held()[0], 2 * first);
        match j {
            0 | 1 => p.abandon(1 + j as u64),
            _ => assert_eq!(p.take(None, &[[ABANDON, TAKE][j - 2]]).is_ok(), j == 2),
        }
    }));
    stock(&mut w);
    assert!(w.parties.iter().map(|p| p.held()[0]).eq([2 * first, first, first, first]));
}

#[test]
fn open_and_held_lists_have_a_bound() {
    let mut w = World::dealt(1, Seeds::Run(2), true).small(110);
    let items = stock(&mut w);
    (0..64).for_each(|i| list(&w, &items, i, i, 1).hand(&mut w, 1).unwrap());
    w.parties[1].withdraw(63);
    assert!(list(&w, &items, 64, 64, 1).hand(&mut w, 1) == Err(Order) && w.parties[1].held()[3..] == [1, 63]);
    w.parties[1].forget(10);
    assert!(list(&w, &items, 64, 64, 1).hand(&mut w, 1).is_ok() && w.parties[1].held()[3..] == [2, 53]);
    let (mark, free) = (w.parties[1].used().lists, w.parties[1].held());
    w.parties[1].forget(mark - 1);
    assert!(mark == 65 && w.parties[1].held() == [free[0] - 1, free[1] - 1, free[2], 1, 0]);
}

#[test]
fn a_refused_step_or_showing_closes_its_list() {
    let (mut w, mut items) = world(true);
    type Change<'a> = &'a dyn Fn(&Play) -> Vec<u8>;
    let all: [(Change, Abort); 8] = [
        (&|x| x.part(NEXT, &[&[1], &x.reply[1..]]), Malformed),
        (&|x| x.part(NEXT, &[&[2], &x.reply]), Malformed),
        (&|x| x.part(NEXT, &[&[0], &x.reply]), Malformed),
        (&|x| x.part(SHOW, &[&[0; 33]]), Test),
        (&|x| x.part(LANES, &[&[0; 65]]), Test),
        (&|x| x.part(PLACES, &[&[0; 33]]), Test),
        (&|x| x.part(DISPUTE, &[&[1; 129]]), Order),
        (&|x| x.part(CLOSE, &[&[0]]), Malformed),
    ];
    for (i, (change, why)) in all.into_iter().enumerate() {
        if i == 4 {
            items = stock(&mut w);
        }
        let (mut x, before) = (list(&w, &items, i % 4, i % 4, 1), w.parties[1].held());
        x.round(&mut w).unwrap();
        assert_eq!(w.parties[1].take(None, &change(&x)), Err(why), "{i}");
        assert_eq!(
            w.parties[1].held(),
            [before[0] - 1, before[1] - 1, before[2] - 1, 0, before[4] + 1],
            "{i}"
        );
        assert_eq!(w.parties[1].take(None, &x.part(NEXT, &[&[1], &x.reply])), Err(Malformed));
        w.parties.iter_mut().for_each(|p| drop(p.take(None, &x.part(DISMISS, &[]))));
    }
}

#[test]
fn steps_on_a_held_list_have_their_bounds() {
    let (mut w, items) = world(false);
    let x = (0..4)
        .map(|i| list(&w, &items, i, 2 * i, 2).all(&mut w).unwrap())
        .find(|x| x.passed() == Some(0))
        .unwrap();
    let (p, account) = (&mut w.parties[1], [&[ACCOUNT, 0], &x.part(0, &[&[0]])[1..]].concat());
    assert!(p.take(None, &account) == Err(Order) && p.take(None, &x.part(SKETCH, &[&[0, 0]])) == Err(Order));
    let before = p.held();
    assert!(p.take(None, &x.show(LANES, 0, 1, &[1; 32])).is_ok() && p.used().served == 3);
    let after = p.held();
    assert!(p.take(None, &account).is_ok() && p.take(None, &account) == Err(Used));
    assert!(after[3] + 1 == before[3] && p.take(None, &x.show(LANES, 0, 1, &[2; 32])).is_ok());
    assert!(p.take(None, &account).is_ok());
    assert_eq!(p.take(None, &x.show(LANES, 0, 1, &[3; 32])), Err(Used));
    assert!(
        p.take(None, &x.show(PLACES, 0, 0, &[])) == Err(Test)
            && p.take(None, &x.show(PLACES, 0, 1, &[])).is_ok()
    );
    assert!(
        p.take(None, &x.dispute(1, 0, 1)) == Err(Test)
            && p.take(None, &x.dispute(1, 1, 1)[..139]) == Err(Malformed)
    );
    assert!(p.take(None, &x.dispute(1, 1, 1)).is_ok() && p.take(None, &x.dispute(1, 1, 1)) == Err(Order));
    assert!(
        [[1, 0], [3, 0], [40, 0], [0, 2]].iter().all(|b| p.take(None, &x.part(SKETCH, &[b])) == Err(Order))
    );
    let twice = [(); 2].map(|_| p.take(None, &x.part(SKETCH, &[&[0, 1]])).err());
    p.leave_out((rule::FROM_SEEDS, 0));
    p.inside().0.layer[0][0] ^= 1;
    assert_eq!(twice, [None, Some(Used)]);
    assert!(p.take(None, &x.part(SKETCH, &[&[0, 0]])) == Err(Test) && p.held() == after);
    let pair = |j: u8, l: u8, ring: u8, len: usize| [&[PAIR, j, l, ring][..], &vec![0; 131 + len]].concat();
    assert!(
        [pair(1, 1, 0, 0), pair(1, 4, 0, 0), pair(0, 1, 2, 0), pair(0, 1, 0, 5)]
            .iter()
            .all(|b| p.take(None, b) == Err(Malformed))
    );
    assert_eq!(p.take(None, &pair(0, 1, 0, 2 * 4660)), Err(Test));
}

#[test]
fn cases_and_certificates_of_another_form() {
    let mut w = World::dealt(1, Seeds::Run(2), false).small(6);
    let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let (log, mut lie) = (seen.clone(), common::once(0, NEXT, 2, 5));
    w.lie = Some(Box::new(move |j, p, b, x| {
        lie(j, p, b, x);
        log.borrow_mut().extend((j == 1 && last(b).0 == ANSWER).then(|| last(b).1.to_vec()));
    }));
    w.sign(&mut Meter::new(4), b"", b"m").unwrap();
    let (body, group) = (seen.borrow()[0].clone(), w.parties[0].group().clone());
    let parts: Vec<_> = split(&body[1..], body[0] as usize + 2).unwrap().iter().map(|x| x.to_vec()).collect();
    let ask = |p: &mut Party, parts: &[Vec<u8>]| {
        p.take(None, &[&[ANSWER, parts.len() as u8 - 2], &join(parts)[..]].concat())
    };
    assert!(ask(&mut w.parties[3], &parts).is_ok());
    for (part, at) in [(0, 0), (0, 9), (2, 0), (2, 70), (2, 4000)] {
        let mut other = parts.clone();
        other[part][at] ^= 1;
        assert_eq!(ask(&mut w.parties[3], &other), Err(Test));
    }
    let (case, end) = (&parts[0][1..], 137 + items::Source::BYTES);
    let (story, q): (Story, Quarrel) = Story::decode(&group, case).unwrap();
    assert_eq!(story.encode(&q), case);
    // The signers, the height, the coin, the preparers, a count of a step and the items of a position.
    for (at, x) in [
        (0, 3),
        (0, 15),
        (132, 9),
        (135, 1),
        (136, 99),
        (137, 0b1110),
        (137, 0b11),
        (end, 17),
        (end + 1, 1),
        (end + 4, 1),
        (end + 5, 99),
        (end + 8, 9),
    ] {
        let mut other = case.to_vec();
        other[at] = x;
        assert!(Story::decode(&group, &other).is_err(), "{at} {x}");
    }
    assert!(
        Story::decode(&group, &case[..case.len() - 1]).is_err()
            && Story::decode(&group, &[case, &[0]].concat()).is_err()
    );
    let (claims, t) = terms(1, Long::Aes, Seeds::Run(2));
    assert!(
        [&[][..], &[0; 99], &[1; 200], &[2; 300]]
            .iter()
            .all(|b| certificate::judge(&group, &t, &claims, b).is_err())
    );
}
