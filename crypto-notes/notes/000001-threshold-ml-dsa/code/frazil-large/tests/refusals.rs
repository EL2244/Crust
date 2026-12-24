//! Each refusal of keys, Commit and lists beside a twin that passes, with what the party holds after it.
mod common;

use common::hand::{Hand, S};
use common::{Fail, World};
use frazil_large::Abort::{Malformed, Order, Test, Used};
use frazil_large::coordinator::{Turn, entry, xor};
use frazil_large::items::{LOAD, MOST, Order as Body};
use frazil_large::key::{CAPS, GROUP_BYTES, Share};
use frazil_large::keygen::{Host, Keygen};
use frazil_large::party::{MOST_ENTRIES, MOST_HELD};
use frazil_large::profile::{PLACES, Profile};
use frazil_large::view::{self, CLOSE, DROP, LIST, NUMBER, Name, RELEASE, SPEND};
use frazil_large::{Abort, Approval, Coordinator, Party, dealer, ideal, rule};
use harness::meter::Silence;
use harness::{Meter, seed::Seeds};
use large_engine::base::Bit;
use large_engine::keys::{self, Keys};
use mldsa::{Q, ring};
use seed_engine::k::K;

fn row() -> Profile {
    Profile::row(5, 7, 2).unwrap()
}

#[test]
fn a_list_needs_its_signers_its_approval_and_free_items() {
    let mut h = Hand::new(0, 1);
    let (x, group, p) = (h.draw(), h.w.parties[0].group().clone(), h.w.p);
    let other = World::ideal(&p, Seeds::Run(2), (0, 0)).parties[0].group().clone();
    let list = |a: &Name, k: &Name, set: &[u8]| entry(LIST, a, &[&k.bytes(8), set]);
    let (ok, [a, k], set) = (|s: &[usize]| Approval::new(&group, s, b"", b"m"), x.names, p.put_set(&S));
    let (party, far) = (&mut h.w.parties[2], |n: &Name| Name { index: 99, ..*n });
    for (approval, message, why) in [
        (None, list(&a, &k, &set), Order),
        (Approval::new(&other, &S, b"", b"m"), list(&a, &k, &set), Order),
        (ok(&[0, 1, 2, 3, 5]), list(&a, &k, &set), Order),
        (ok(&[0, 1, 3, 4, 5]), list(&a, &k, &p.put_set(&[0, 1, 3, 4, 5])), Order),
        (ok(&[0, 1, 2, 3]), list(&a, &k, &p.put_set(&[0, 1, 2, 3])), Order),
        (ok(&[0, 1, 2, 3, 7]), list(&a, &k, &p.put_set(&[0, 1, 2, 3, 7])), Order),
        (ok(&S), list(&a, &k, &[31, 0]), Malformed),
        (ok(&S), list(&a, &k, &set)[..9].to_vec(), Malformed),
        (ok(&S), list(&k, &k, &set), Used),
        (ok(&S), list(&a, &a, &set), Used),
        (ok(&S), list(&far(&a), &k, &set), Used),
        (ok(&S), list(&a, &far(&k), &set), Used),
        (ok(&S), list(&Name { batch: [0; 64], index: 0 }, &k, &set), Used),
    ] {
        assert_eq!((party.sign(approval, &message), party.held()), (Err(why), [24, 24, 0]));
    }
    assert!(party.sign(ok(&S), &list(&a, &k, &set)).is_ok() && party.held() == [23, 23, 1]);
    assert_eq!((party.sign(ok(&S), &list(&a, &k, &set)), party.held()), (Err(Order), [23, 23, 0]));
    assert_eq!(party.sign(ok(&S), &list(&a, &k, &set)), Err(Used));
    assert!(Approval::new(&group, &S, &[0; 256], b"m").is_none());
    assert!([&[1, 2, 3, 4, 8][..], &[0, 0, 1, 2, 3, 4], &[1, 0, 2, 3, 4]].iter().all(|s| ok(s).is_none()));
}

#[test]
fn a_step_out_of_turn_or_of_another_form_closes_the_list() {
    let mut h = Hand::new(0, 3);
    for case in 0..8 {
        let x = h.draw();
        let mut run = h.list(&x, &S, &[b"m"]).unwrap();
        let (coin, step) = (run.coin.clone(), |kind, rest: &[u8]| entry(kind, &x.names[0], &[rest]));
        let told = if case > 2 { h.number(&x, &mut run, &[&coin]).unwrap().to_le_bytes() } else { [0; 8] };
        let (at, message, why) = match case {
            0 => (3, step(RELEASE, &told), Malformed),
            1 => (3, step(NUMBER, &coin[1..]), Malformed),
            2 => (3, step(NUMBER, &[&coin[..], &[0]].concat()), Malformed),
            3 => (3, step(NUMBER, &coin), Malformed),
            4 => (3, step(RELEASE, &told[1..]), Malformed),
            5 => (2, step(RELEASE, &told), Malformed),
            6 => (2, step(RELEASE, &[&told[..], &[0; 160]].concat()), Test),
            _ => {
                assert!(h.w.parties[3].sign(None, &step(RELEASE, &told)).is_ok());
                (3, step(RELEASE, &told), Used)
            }
        };
        assert_eq!(h.w.parties[at].sign(None, &message), Err(why));
        assert_eq!(h.w.parties[at].sign(None, &step(NUMBER, &coin)), Err(Used));
        h.w.parties.iter_mut().for_each(Party::withdraw);
    }
}

#[test]
fn closing_and_spending_erase_items() {
    let mut h = Hand::new(0, 4);
    let (x, y) = (h.draw(), h.draw());
    h.list(&x, &S, &[b"m"]).unwrap();
    let party = &mut h.w.parties[2];
    for (message, held) in [
        (entry(CLOSE, &y.names[0], &[]), [23, 23, 1]),
        (entry(CLOSE, &x.names[0], &[]), [23, 23, 0]),
        (entry(SPEND, &y.names[0], &[]), [22, 23, 0]),
        (entry(SPEND, &y.names[1], &[]), [22, 22, 0]),
        (entry(SPEND, &y.names[1], &[]).repeat(MOST_ENTRIES), [22, 22, 0]),
        (entry(DROP, &y.names[1], &[]), [22, 0, 0]),
    ] {
        assert_eq!((party.sign(None, &message), party.held()), (Ok(Vec::new()), held));
    }
    let spend = entry(SPEND, &y.names[1], &[]);
    for message in [spend.repeat(MOST_ENTRIES + 1), spend[..10].to_vec(), entry(8, &y.names[0], &[])] {
        assert_eq!(party.sign(None, &message), Err(Malformed));
        assert_eq!(party.salt(&[0; 64], &message), Err(Malformed));
    }
    assert_eq!(party.salt(&[0; 64], &entry(NUMBER, &y.names[0], &[])), Err(Malformed));
    party.discard();
    assert_eq!(party.held(), [0; 3]);
}

#[test]
fn withdraw_and_discard_close_all_lists() {
    let mut h = Hand::new(0, 12);
    let x = h.draw();
    let number = entry(NUMBER, &x.names[0], &[&h.list(&x, &S, &[b"m"]).unwrap().coin]);
    h.w.parties[2].withdraw();
    h.w.parties[3].discard();
    let ends = [2, 3, 4].map(|j| (h.w.parties[j].held(), h.w.parties[j].sign(None, &number).err()));
    assert_eq!(ends, [([23, 23, 0], Some(Used)), ([0; 3], Some(Used)), ([23, 23, 1], None)]);
}

#[test]
fn a_party_joins_one_batch_on_its_salt_and_holds_64() {
    let mut w = World::ideal(&row(), Seeds::Run(13), (0, 0));
    let order = Body { kits: true, count: 1, short: false };
    let request = |w: &mut World, i: u8| {
        let salts: Vec<_> = w.parties.iter_mut().map(|p| p.salt(&[i + 11; 64], &[]).unwrap()).collect();
        w.coordinator.request(&order, &salts).unwrap()
    };
    let first = request(&mut w, 0);
    let party = &mut w.parties[2];
    assert!(party.join(&[1; 32], &first).is_ok());
    assert_eq!(party.join(&[1; 32], &first).err(), Some(Order));
    party.abandon();
    assert_eq!(
        (party.step(&[1; 48], &[]).err(), party.join(&[1; 32], &first).err()),
        (Some(Order), Some(Order))
    );
    let second = request(&mut w, 1);
    let party = &mut w.parties[2];
    assert!(party.join(&[1; 32], &second).is_ok());
    assert!(party.salt(&[9; 64], &[]).is_ok() && party.step(&[1; 48], &[]) == Err(Order));
    for i in 0..MOST_HELD as u8 {
        let made = ideal::batch(&w.p, &[], order, &[i; 64]).0;
        w.parties.iter_mut().zip(made).skip((i == 0) as usize).for_each(|(p, x)| drop(p.hold(x, &[0; 48])));
    }
    let last = request(&mut w, 2);
    assert_eq!([0, 1].map(|j| w.parties[j].join(&[2; 32], &last).err()), [None, Some(Order)]);
    let drop = entry(DROP, &Name { batch: [5; 64], index: 0 }, &[]);
    assert_eq!((w.parties[0].salt(&[9; 64], &drop).err(), w.parties[0].held()[1]), (None, 62));
}

#[test]
fn a_salt_is_new_not_on_zeros_and_gone_after_abandon_or_discard() {
    let mut w = World::ideal(&row(), Seeds::Run(13), (0, 0));
    let order = Body { kits: true, count: 1, short: false };
    for (i, end) in [Party::withdraw, Party::abandon, Party::discard].iter().enumerate() {
        let salts: Vec<_> = w.parties.iter_mut().map(|p| p.salt(&[1 + i as u8; 64], &[]).unwrap()).collect();
        let request = w.coordinator.request(&order, &salts).unwrap();
        end(&mut w.parties[2]);
        assert_eq!(w.parties[2].join(&[9; 32], &request).err(), (i > 0).then_some(Order));
        // The same bytes give no salt again, before Join or after it, and the batch in work fails.
        assert_eq!(w.parties[3].salt(&[1 + i as u8; 64], &[]), Err(Used));
        assert!(w.parties[3].join(&[9; 32], &request).is_ok());
        assert_eq!(w.parties[3].salt(&[1 + i as u8; 64], &[]), Err(Used));
        assert_eq!(w.parties[3].step(&[1; 48], &[]), Err(Order));
        w.parties[3].discard();
        assert_eq!(w.parties[3].salt(&[1 + i as u8; 64], &[]), Err(Used));
        assert_eq!(w.parties[4].join(&[0; 32], &request), Err(Order));
        assert!(w.parties[5].join(&[9; 32], &request).is_ok());
        assert_eq!(
            (w.parties[5].step(&[0; 48], &[]), w.parties[5].step(&[1; 48], &[])),
            (Err(Order), Err(Order))
        );
    }
    // Zeros give no salt and leave the newest one known, and Join takes other bytes than its salt.
    assert_eq!([0, 3].map(|i| w.parties[0].salt(&[i; 64], &[])), [Err(Order), Err(Used)]);
    let salts: Vec<_> = w.parties.iter_mut().map(|p| p.salt(&[5; 64], &[]).unwrap()).collect();
    let request = w.coordinator.request(&order, &salts).unwrap();
    assert_eq!([5, 9].map(|i| w.parties[0].join(&[i; 32], &request)), [Err(Used), Err(Order)]);
}

/// One real batch of kits, whose messages are played again.
#[test]
fn the_coordinator_owes_a_drop_unless_it_holds_the_batch() {
    let mut w = World::ideal(&row(), Seeds::Run(14), (0, 0));
    let order = Body { kits: true, count: 8, short: false };
    let salts: Vec<_> = w.parties.iter_mut().map(|p| p.salt(&[3; 64], &[]).unwrap()).collect();
    let request = w.coordinator.request(&order, &salts).unwrap();
    let mut rounds =
        vec![w.parties.iter_mut().map(|p| p.join(&[1; 32], &request).unwrap()).collect::<Vec<_>>()];
    loop {
        let (replies, last) = w.coordinator.batch(&rounds[rounds.len() - 1]).unwrap();
        let sent = w.parties.iter_mut().zip(&replies).map(|(p, b)| p.step(&[2; 48], b).unwrap()).collect();
        if last {
            break;
        }
        rounds.push(sent);
    }
    w.coordinator.committed(&vec![vec![]; 7]).unwrap();
    for (held, fail) in [(true, true), (true, false), (false, true), (false, false)] {
        let mut fresh = Coordinator::new(w.parties[0].group()).unwrap();
        let c = if held { &mut w.coordinator } else { &mut fresh };
        c.request(&order, &salts).unwrap();
        rounds.iter().for_each(|sent| drop(c.batch(sent).unwrap()));
        if fail {
            c.fail();
        } else {
            assert_eq!(c.committed(&vec![vec![0]; 7]).err(), Some(if held { Used } else { Malformed }));
        }
        assert!(c.ask().iter().all(|owed| owed.len() == 11 * !held as usize));
    }
    let mut w = World::ideal(&row(), Seeds::Run(15), (0, 0)).small(1, 1);
    [false, true].iter().for_each(|kits| w.batch(&mut Meter::new(7), *kits).unwrap());
    assert!(matches!(w.coordinator.begin(&S, b"", b"m"), Ok(Turn::List(_))));
    let again =
        w.coordinator.hold(&w.seeds.get("digest", 0, 2), &Body { count: 1, ..order }, &vec![vec![]; 7]);
    assert_eq!((again.err(), w.coordinator.free()), (Some(Used), [0, 0]));
    w.coordinator.abandon();
    let again =
        w.coordinator.hold(&w.seeds.get("digest", 0, 2), &Body { count: 1, ..order }, &vec![vec![]; 7]);
    assert_eq!((again.err(), w.coordinator.free()), (Some(Used), [0, 0]));
}

/// Real batches, which run again on the bytes of an earlier number, after a salt on other bytes. It gives the first
/// holder that refuses.
fn again(w: &mut World, number: u64, kind: usize) -> Option<(usize, Abort)> {
    w.parties.iter_mut().for_each(|x| drop(x.salt(&[1; 64], &[])));
    let (next, mut m) = (core::mem::replace(&mut w.batches, number - 1), Meter::new(7));
    let end = if kind == 2 { w.load(&mut m) } else { w.batch(&mut m, kind == 1) };
    w.batches = next;
    if let Err(Fail::Party(j, Silence::Aborted(why))) = end { Some((j, why)) } else { None }
}

#[test]
fn a_holder_refuses_a_batch_that_comes_again() {
    let held = |w: &World| w.parties.iter().map(Party::held).collect::<Vec<_>>();
    let mut w = World { secret: None, ..World::ideal(&row(), Seeds::Run(18), (0, 0)).small(2, 1) };
    [false, true].iter().for_each(|kits| w.batch(&mut Meter::new(7), *kits).unwrap());
    for kind in 0..2 {
        assert_eq!((again(&mut w, 1 + kind as u64, kind), held(&w)), (Some((0, Used)), vec![[2, 1, 0]; 7]));
    }
    // The signers lend their only kit to a list, so its batch leaves their stock.
    let Ok(Turn::List(lists)) = w.coordinator.begin(&S, b"", b"m") else { panic!("a list") };
    let group = w.parties[0].group().clone();
    for (j, list) in S.iter().zip(&lists) {
        w.parties[*j].sign(Approval::new(&group, &S, b"", b"m"), list).unwrap();
    }
    assert_eq!((again(&mut w, 2, 1), held(&w)[0]), (Some((0, Used)), [1, 0, 1]));
    // A batch that has left memory is not known.
    w.parties.iter_mut().for_each(Party::withdraw);
    assert_eq!((again(&mut w, 2, 1), held(&w)[0]), (Some((5, Used)), [1, 1, 0]));
    w.batch(&mut Meter::new(7), true).unwrap();
    assert_eq!(held(&w)[6], [2, 2, 0]);
    let mut w = World { secret: None, ..World::ideal(&row().with_absent(), Seeds::Run(19), (0, 0)) };
    w.seat(&[0, 1, 2, 3, 4, 5]);
    w.load(&mut Meter::new(7)).unwrap();
    assert_eq!(again(&mut w, 1, 2), Some((0, Used)));
    w.coordinator.fail();
    w.load(&mut Meter::new(7)).unwrap();
}

/// The first of two open lists holds the one kit of a batch, which is known while the list is open.
#[test]
fn each_open_list_names_its_batches() {
    let mut w = World { secret: None, ..World::ideal(&row(), Seeds::Run(18), (0, 0)).small(2, 1) };
    [false, true, true].iter().for_each(|kits| w.batch(&mut Meter::new(7), *kits).unwrap());
    let (group, mut kits) = (w.parties[0].group().clone(), Vec::new());
    for _ in 0..2 {
        let (attempt, _, kit) = w.coordinator.draw();
        let list = entry(LIST, &attempt, &[&kit.bytes(8), &w.p.put_set(&S)]);
        S.iter().for_each(|j| drop(w.parties[*j].sign(Approval::new(&group, &S, b"", b"m"), &list).unwrap()));
        kits.push(kit);
    }
    assert!(kits[0].batch != kits[1].batch && w.parties[0].held() == [0, 0, 2]);
    assert_eq!([2, 3].map(|number| again(&mut w, number, 1)), [Some((0, Used)); 2]);
}

/// A planted batch or load whose digest leaves that of a real one at byte 7 or at byte 8.
#[test]
fn eight_bytes_name_a_batch() {
    let kits = Body { kits: true, count: 1, short: false };
    for (p, order, kind) in [(row(), kits, 1), (row().with_absent(), LOAD, 2)] {
        let real = || {
            let mut w = World::ideal(&p, Seeds::Run(20), (0, 0)).small(1, 1);
            if p.absent {
                w.seat(&[0, 1, 2, 3, 4, 5, 6]);
            }
            (w.secret.take().unwrap(), w)
        };
        let (secret, mut w) = real();
        [false, true].iter().for_each(|kits| w.batch(&mut Meter::new(7), *kits).unwrap());
        let digest = if p.absent { w.coordinator.load().unwrap() } else { w.coordinator.draw().2.batch };
        for (at, want) in [(7, None), (8, Some((0, Used)))] {
            let (mut w, mut near, none) = (real().1, digest, vec![vec![]; 7]);
            near[at] ^= 1;
            let made = ideal::batch(&w.here, &secret, order, &near).0;
            w.parties.iter_mut().zip(made).for_each(|(p, x)| drop(p.hold(x, &[0; 48])));
            w.coordinator.hold(&near, &order, &none).unwrap();
            assert_eq!(again(&mut w, 3 - kind as u64, kind), want);
            w.coordinator.fail();
            assert!(w.coordinator.ask().iter().all(Vec::is_empty));
            assert_eq!([w.parties[0].held()[1], w.coordinator.free()[1]], [[9 - at, 0][kind - 1]; 2]);
            near[8] ^= 1;
            assert_eq!(w.coordinator.hold(&near, &order, &none).err(), Some(Used));
            near[7] ^= 2;
            w.coordinator.hold(&near, &order, &none).unwrap();
        }
    }
}

#[test]
fn keys_of_three_go_with_their_profile() {
    let (pairs, kems) = common::named(keys::deal(&row().terms, &[1; 64]));
    let all = [pairs, common::named(keys::deal_groups(&row().terms, &[1; 64])).0];
    for (p, fit) in [(row(), 0), (row().on_groups(), 1)] {
        let dealt = (0..).find_map(|i| dealer::deal(&p, &p.terms, &all[0][0].name(), &[i; 64]).ok()).unwrap();
        for (i, k) in all.iter().map(|keys| &keys[0]).enumerate() {
            let take = |k| dealer::take((&p, &kems, k, &[3; 64]), &[], &dealt[0], &[0; 32]);
            assert_eq!(Keygen::new(&p, &kems, k, &[1; 64]).is_ok(), i == fit);
            assert_eq!(take(k).is_ok(), i == fit);
            assert_eq!(Party::new(take(&all[fit][0]).unwrap(), k.clone()).is_ok(), i == fit);
        }
    }
}

#[test]
fn stored_keys_keep_their_holders() {
    let (p, seeds) = (row().on_groups(), Seeds::Run(16));
    let (keys, holders) = (common::set_up(&mut Meter::new(7), &p, seeds), common::record(&p, seeds));
    for (share, k) in common::dealt(&p, &holders, &keys, seeds).iter().zip(&keys) {
        let again = Keys::decode(&k.encode()).unwrap();
        let named = Some(*again.holders()) == large_engine::setup::holders(&holders);
        assert!(named && Share::decode(&share.encode()).unwrap().fits(&again));
    }
    assert!(Keygen::new(&p, &common::record(&p, Seeds::Run(17)), &keys[0], &[0; 64]).is_err());
}

#[test]
fn a_commitment_is_taken_once_and_frees_no_spent_attempt() {
    let mut h = Hand::new(0, 5);
    let x = h.draw();
    let (party, message) =
        (&mut h.w.parties[2], [&x.names[0].batch[..8], &[0; 24 * view::COMMITMENT]].concat());
    assert!(party.take(&message).is_ok() && party.attempt(&x.names[0]).unwrap().w == x.kept.w);
    assert_eq!((party.take(&message[1..]), party.take(&message[..7])), (Err(Used), Err(Malformed)));
    assert_eq!(party.take(&message[..message.len() - 1]), Err(Malformed));
    party.sign(None, &entry(SPEND, &x.names[0], &[])).unwrap();
    assert!(party.take(&message).is_ok() && party.attempt(&x.names[0]).is_none());
}

#[test]
fn a_split_commitment_leaves_the_coin_shut() {
    for (split, rules) in [(false, 0), (true, 0), (true, rule::DIGEST)] {
        let mut w = World::ideal(&row(), Seeds::Run(6), (rules, 0)).small(1, 1);
        w.batch(&mut Meter::new(7), true).unwrap();
        let (order, digest) = (Body { kits: false, count: 1, short: false }, [5; 64]);
        let made = frazil_large::ideal::batch(&w.p, w.secret.as_ref().unwrap(), order, &digest).0;
        let sent: Vec<_> = w.parties.iter_mut().zip(made).map(|(p, x)| p.hold(x, &[1; 48])).collect();
        let mut shown = w.coordinator.hold(&digest, &order, &sent).unwrap();
        w.parties[..3].iter_mut().for_each(|p| p.take(&shown).unwrap());
        shown[8] ^= split as u8;
        w.parties[3..].iter_mut().for_each(|p| p.take(&shown).unwrap());
        let (group, name) = (w.parties[0].group().clone(), Name { batch: digest, index: 0 });
        let points: Vec<K> = (0..3).map(|j| w.parties[j].coin(&name).unwrap()).collect();
        let coin = Hand::through(&view::nodes::<Bit>(&w.p, &S[..3]), &points, &[0; 8]);
        let Ok(Turn::List(out)) = w.coordinator.begin(&S, b"", b"m") else { panic!() };
        let list = |j: usize| w.parties[j].sign(Approval::new(&group, &S, b"", b"m"), &out[j]).unwrap();
        let answers: Vec<_> = (0..5).map(list).collect();
        assert_eq!(K::decode(&xor(&answers, 0, 32)) == coin, !split || rules != 0);
    }
}

#[test]
fn the_coordinator_counts_messages() {
    let mut w = World::ideal(&row(), Seeds::Run(7), (0, 0)).small(4, 4);
    [false, true].iter().for_each(|kits| w.batch(&mut Meter::new(7), *kits).unwrap());
    let (c, order) = (&mut w.coordinator, Body { kits: true, count: 1, short: false });
    assert!(
        c.round(&[]).is_err() && c.resume().is_err() && c.batch(&[]).is_err() && c.committed(&[]).is_err()
    );
    for signers in [&[0, 1, 2, 3][..], &[0, 1, 2, 3, 7], &[1, 0, 2, 3, 4], &[0, 0, 1, 2, 3]] {
        assert_eq!(c.begin(signers, b"", b"m").err(), Some(Order));
    }
    for answers in [vec![], vec![vec![0; 32]; 4], vec![vec![0; 31]; 5]] {
        assert!(matches!(c.begin(&S, b"", b"m"), Ok(Turn::List(_))));
        assert_eq!(c.round(&answers).err(), Some(Malformed));
    }
    assert_eq!(c.request(&order, &[]).err(), Some(Malformed));
    assert_eq!(c.request(&order, &vec![vec![0; 63]; 7]).err(), Some(Malformed));
    assert_eq!(c.hold(&[0; 64], &order, &vec![vec![0]; 7]).err(), Some(Malformed));
    assert_eq!(c.hold(&w.seeds.get("digest", 0, 2), &order, &vec![vec![]; 7]).err(), Some(Used));
}

#[test]
fn batches_and_lists_have_their_bounds() {
    let body = |kits, count, short| Body::decode(&Body { kits, count, short }.encode()).err();
    assert_eq!([body(false, MOST[0], true), body(true, MOST[1], false)], [None; 2]);
    assert_eq!(
        [body(true, 0, false), body(false, MOST[0] + 1, false), body(true, 1, true)],
        [Some(Order); 3]
    );
    assert_eq!([Body::decode(&[2, 1, 0, 0]).err(), Body::decode(&[0, 1, 0]).err()], [Some(Malformed); 2]);
    let mut h = Hand::new(0, 8);
    h.w.sizes = [48, 48];
    [false, true].iter().for_each(|kits| h.w.batch(&mut Meter::new(7), *kits).unwrap());
    for i in 0..=MOST_HELD {
        let x = h.draw();
        assert_eq!(h.list(&x, &S, &[b"m"]).err(), (i == MOST_HELD).then_some(Order));
    }
}

#[test]
fn a_share_keeps_its_keys_its_group_and_its_ranges() {
    let (p, seeds) = (row(), Seeds::Run(9));
    let [(keys, kems), (others, _)] = [1, 2].map(|i| common::named(keys::deal(&p.terms, &[i; 64])));
    let stored = common::dealt(&p, &kems, &keys, seeds)[1].encode();
    let changed =
        |at: usize, to: u8| (0..stored.len()).map(|i| if i == at { to } else { stored[i] }).collect();
    let read = |b: &Vec<u8>, keys: &Keys| Share::decode(b).and_then(|s| Party::new(s, keys.clone())).err();
    let (bent, mut torn) = (others[1].clone().renamed(keys[1].name()), keys[1].encode());
    torn[200] ^= 1;
    assert!(Keys::decode(&torn).is_err() && Keys::decode(&keys[1].encode()).is_ok());
    assert_eq!(read(&stored, &keys[1]), None);
    for other in [&keys[0], &others[1], &bent] {
        assert_eq!(read(&stored, other), Some(Order));
    }
    assert_eq!(read(&changed(71, !stored[71]), &keys[1]), Some(Order));
    assert_eq!(read(&changed(0, 4), &keys[1]), Some(Order));
    for at in [GROUP_BYTES + 1, GROUP_BYTES + 97, stored.len() - 4000, stored.len() - 3] {
        assert_eq!(read(&changed(at, stored[at] ^ 1), &keys[1]), Some(Order));
    }
    assert_eq!(read(&changed(GROUP_BYTES, 7), &keys[1]), Some(Malformed));
    assert_eq!(read(&stored[1..].to_vec(), &keys[1]), Some(Order));
    assert_eq!(read(&[&stored[..], &[0]].concat(), &keys[1]), Some(Malformed));
    let last = [&stored[..stored.len() - 3], &[255; 3]].concat();
    assert_eq!(read(&last, &keys[1]), Some(Malformed));
    let at = stored.len() - 3680;
    assert_eq!(read(&[&stored[..at], &[255; 3], &stored[at + 3..]].concat(), &keys[1]), Some(Malformed));
}

/// Whoever knows the fresh bytes and the string of a holder, but not all its pair keys, cannot form its own key.
#[test]
fn the_own_key_reads_points_and_stored_keys() {
    use large_engine::hash;
    let (p, (keys, kems)) = (row(), common::named(keys::deal(&row().terms, &[1; 64])));
    let dealt = (1..).find_map(|i| dealer::deal(&p, &p.terms, &keys[0].name(), &[i; 64]).ok()).unwrap();
    let share = dealer::take((&p, &kems, &keys[1], &[3; 64]), &[], &dealt[1], &[4; 32]).unwrap();
    let (kept, mut own) = (hash::digest("frazil-large/stored", &[&keys[1].encode()]), [0; 32]);
    let points = &dealt[1][GROUP_BYTES + 1..dealt[1].len() - 64];
    hash::oracle("frazil-large/own", &[&[4; 32], share.group().kid(), &[1], points, &kept]).squeeze(&mut own);
    assert_eq!(Party::new(share, keys[1].clone()).unwrap().own(), own);
}

#[test]
fn a_holder_forms_kid_and_refuses_a_stored_one() {
    let (p, other) = (row(), Profile::row(9, 13, 4).unwrap());
    let [(keys, kems), (others, _)] = [1, 2].map(|i| common::named(keys::deal(&p.terms, &[i; 64])));
    let dealt =
        (0..).find_map(|i| dealer::deal(&p, &keys[0].terms(), &keys[0].name(), &[i; 64]).ok()).unwrap();
    let take = |p, k, dealer: u8, stored: &[_], b: &[u8]| {
        dealer::take((p, &kems, k, &[dealer; 64]), stored, b, &[0; 32])
    };
    let kid = *take(&p, &keys[1], 3, &[], &dealt[1]).unwrap().group().kid();
    assert_ne!(kid, *take(&p, &keys[1], 4, &[kid], &dealt[1]).unwrap().group().kid());
    assert_eq!(take(&p, &keys[1], 3, &[kid], &dealt[1]).err(), Some(Used));
    let mut torn = dealt[1].to_vec();
    torn[60_000..].fill(0);
    assert_eq!(take(&p, &keys[1], 3, &[], &torn).err(), Some(Malformed));
    let tr = mldsa::hash::tr(take(&p, &keys[1], 3, &[], &dealt[1]).unwrap().group().pk());
    assert_eq!(take(&p, &keys[1], 4, &[tr], &dealt[1]).err(), Some(Used));
    let turned: Vec<_> = kems.iter().rev().cloned().collect();
    for other in [&turned[..], &kems[1..], &[keys[1].holders().to_vec()]] {
        assert_eq!(
            dealer::take((&p, other, &keys[1], &[3; 64]), &[], &dealt[1], &[0; 32]).err(),
            Some(Order)
        );
    }
    for (p, k) in [(&other, &keys[1]), (&p, &keys[0]), (&p, &others[1])] {
        assert_eq!(take(p, k, 3, &[], &dealt[1]).err(), Some(Order));
    }
    assert_eq!(take(&p, &keys[1], 3, &[], &dealt[1][..GROUP_BYTES]).err(), Some(Malformed));
    assert_eq!(dealer::deal(&Profile { digits: 11, ..p }, &p.terms, &[0; 64], &[1; 64]).err(), Some(Order));
    assert_eq!(dealer::deal(&p, &p.terms, &[0; 64], &[0; 64]).err(), Some(Malformed));
    // The dealer deals only on the terms that were reported.
    let more = large_engine::points::Terms::most(p.terms.n, p.terms.f + 1);
    assert_eq!(
        [&more, &other.terms].map(|t| dealer::deal(&p, t, &[0; 64], &[1; 64]).err()),
        [Some(Order); 2]
    );
    assert!((0..=255).any(|i| dealer::deal(&p, &p.terms, &[0; 64], &[i; 64]).err() == Some(Test)));
    let mut gamma = [0; 128];
    (gamma[0], gamma[1], gamma[2], gamma[3]) = (CAPS[0] as i64, 43_737, -183, 0);
    let moved =
        |at: usize, by: i64| dealer::meets(&core::array::from_fn(|i| gamma[i] + by * (i == at) as i64));
    assert!(
        43_737 * 43_737 + 183 * 183 == CAPS[1]
            && moved(0, 0)
            && !moved(0, 1)
            && !moved(127, 1)
            && moved(2, 1)
    );
}

/// The sums of Commit less the steps times x have the variances of the honest and the other members of a panel alike.
#[test]
fn the_noise_of_commit_has_its_widths() {
    widths(Profile::row(9, 13, 4).unwrap(), 13);
    widths(Profile::row(17, 25, 8).unwrap().with_absent(), 17);
}

fn widths(p: Profile, preparers: usize) {
    let (mut w, q, mut sums) = (World::ideal(&p, Seeds::Run(10), (0, 0)).small(24, 24), Q as f64, [0.0; 2]);
    if p.absent {
        w.seat(&(0..preparers).collect::<Vec<_>>());
    }
    [false, true].iter().for_each(|kits| w.batch(&mut Meter::new(p.terms.n), *kits).unwrap());
    let p = Profile { panels: p.panels.map(|x| x.min(preparers)), ..p };
    let step = [516.0 * q / 131072.0, 86.0 * q / 131072.0];
    for index in 0..24 {
        let (kept, x, mu) = (w.coordinator.draw().1, &w.clear[0].x[index], &w.clear[0].mu[index]);
        let y: Vec<u32> = (0..1280).map(|i| ring::add(kept.e[i], mu[i])).collect();
        let (product, off) = (view::times(w.parties[0].group(), &y), |v: f64| v - q * (v / q).round());
        let low = |i: usize| kept.w[i] as f64 * q / 16384.0 - product[i] as f64;
        sums[0] += (0..1280).map(|i| off(y[i] as f64 - step[0] * x[i] as f64).powi(2)).sum::<f64>();
        sums[1] += (0..1536).map(|i| off(low(i) - step[1] * x[1280 + i] as f64).powi(2)).sum::<f64>();
    }
    let cuts = (p.panels[1] as f64 / 4f64.powi(p.digits as i32) + 4f64.powi(-14)) * q * q / 12.0;
    for (a, hidden, smooth, rest) in [(0, 2.6, 32.0 * 1183.0 * 1183.0, 0.0), (1, 1.7, 1200.0 * 1200.0, cuts)]
    {
        let share = p.panels[a] as f64 / (p.panels[a] - p.terms.f) as f64;
        let want = (hidden * step[a] * step[a] + smooth) * share + rest;
        assert!((sums[a] / (24 * PLACES[a]) as f64 / want - 1.0).abs() < 0.035);
    }
}

#[test]
fn a_set_has_exactly_t_signers() {
    let named = |ids: &[usize]| row().signers(&row().put_set(ids)).is_some();
    assert!(named(&S) && !named(&S[..4]) && !named(&[0, 1, 2, 3, 4, 5]));
}

#[test]
fn a_fault_before_the_last_place_is_refused() {
    let mut h = Hand::on(&row().chained(), 0, 16, 24);
    let (x, y, group, set) = (h.draw(), h.draw(), h.w.parties[0].group().clone(), h.w.p.put_set(&S));
    let (party, far) = (&mut h.w.parties[2], Name { batch: [0; 64], index: 0 });
    let entries = [SPEND, 8, SPEND].map(|kind| entry(kind, &y.names[(kind == 8) as usize], &[]));
    let late = [&entries[0][..], &entries[1], &entry(SPEND, &y.names[1], &[])].concat();
    assert_eq!((party.sign(None, &late), party.held()), (Err(Malformed), [23, 24, 0]));
    let z = h.draw();
    let party = &mut h.w.parties[2];
    for (first, held) in [(far, [23, 24, 0]), (x.names[0], [21, 22, 1])] {
        let names = [first, x.names[1], z.names[0], z.names[1]].map(|n| n.bytes(8)).concat();
        let list = entry(LIST, &x.names[0], &[&names, &set]);
        let out = party.sign(Approval::new(&group, &S, b"", b"m"), &list);
        assert_eq!((out.err(), party.held()), ((first == far).then_some(Used), held));
    }
    let (order, mut salts) = (Body { kits: true, count: 1, short: false }, vec![vec![0; 64]; 7]);
    salts[0].pop();
    assert_eq!(h.w.coordinator.request(&order, &salts).err(), Some(Malformed));
    assert_eq!(Host::new(&row(), &[0; 64]).unwrap().round(&salts).err(), Some(Malformed));
    let mut w = World::ideal(&row(), Seeds::Run(17), (0, 0));
    let (p, order) = (w.p, Body { kits: false, count: 2, short: false });
    let len = |j| (0..2).map(|a| frazil_large::commit::sent_bytes(&p, a, j)).sum();
    let mut commits: Vec<Vec<u8>> = (0..7).map(|j| vec![0; len(j)]).collect();
    commits[0][..3].fill(255);
    assert_eq!(
        (w.coordinator.hold(&[1; 64], &order, &commits).err(), w.coordinator.free()),
        (Some(Malformed), [0, 0])
    );
    commits[0][..3].fill(0);
    assert!(w.coordinator.hold(&[1; 64], &order, &commits).is_ok() && w.coordinator.free() == [2, 0]);
}
