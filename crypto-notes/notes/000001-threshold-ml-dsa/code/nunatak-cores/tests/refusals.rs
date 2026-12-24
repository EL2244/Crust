//! Refusals of a party and of the coordinator, each beside a twin that passes.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;

use common::hand::*;
use common::record::Record;
use common::{Fail, World};
use harness::Meter;
use harness::meter::{Phase, Silence};
use harness::seed::Seeds;
use nunatak_cores::batch::Watch;
use nunatak_cores::coordinator::Turn;
use nunatak_cores::ideal::Twist;
use nunatak_cores::items::{Made, Name, Order, Seen};
use nunatak_cores::party::{CLOSE, NEXT, REPLY, START};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Abort, Approval, Coordinator, Party, rule};
#[cfg(feature = "whitened")]
use nunatak_cores::{
    import,
    keygen::{Host, Keygen},
    layout::Layout,
};
use seed_engine::keys::{self, Long};
use seed_engine::name::Request;

fn start(form: Form, f: usize, count: usize, without: u64) -> (World, Seen) {
    let mut w = world(form, f, "refusals", Twist::default(), without);
    let seen = batch(&mut w, vec![vec![None; 4]; count]).unwrap();
    (w, seen)
}

fn carry(names: [Option<Name>; 4]) -> Vec<Vec<Option<Name>>> {
    vec![names.to_vec()]
}

fn refused(j: usize, why: Abort) -> Option<Fail> {
    Some(Fail::Party(j, Silence::Aborted(why)))
}

#[test]
fn a_share_needs_a_set_up_that_fits() {
    let p = Profile::row(Form::Exact, 1, 4, 3).unwrap();
    let with = |n: usize, me: usize| {
        let terms = keys::Terms { n, f: 1, holders: [0; 64], long: Long::Aes, slots: 1 };
        let mut keys = Record::dealt(n).deal(&terms, &[3; 64]);
        let shares = common::deal::deal(&p, (&keys, &Record::dealt(n)), &[1; 32], &[2; 64]);
        shares.and_then(|mut shares| Party::new(shares.remove(0), keys.remove(me))).err()
    };
    assert_eq!([with(4, 0), with(3, 0), with(4, 1)], [None, Some(Abort::Order), Some(Abort::Order)]);
    // A generated share takes its own set-up alone.
    let (terms, seeds) = (common::terms(&p, Long::Aes), Seeds::Fixed("admit"));
    let record = Record::dealt(4);
    let set_up = |seed: u8| record.deal(&terms, &[seed; 64]);
    let made =
        || common::keys::generate(&mut Meter::new(4), &p, (&set_up(3), &record), seeds, 0).unwrap().remove(0);
    assert!(Party::new(made(), set_up(3).remove(0)).is_ok());
    assert_eq!(Party::new(made(), set_up(4).remove(0)).err(), Some(Abort::Order));
    // Keys of another set-up under the name of the true one, as a changed store would hold them.
    let renamed = |name: &[u8]| {
        let mut b = set_up(4)[0].encode();
        b[68..132].copy_from_slice(name);
        keys::Keys::forged(&b)
    };
    assert_eq!(Party::new(made(), renamed(&set_up(3)[0].name)).err(), Some(Abort::Order));
    // Key generation goes on with the keys on which it started. The empty request is refused for its form.
    let mut bent = set_up(3)[0].encode();
    bent[140] ^= 1;
    for (keys, why) in [(set_up(3).remove(0), Abort::Malformed), (keys::Keys::forged(&bent), Abort::Order)] {
        let mut run = nunatak_cores::keygen::Keygen::new(&p, record.with(&set_up(3)[0]), &[1; 96]).unwrap().0;
        assert_eq!(run.step(&keys, &[]).err(), Some(why));
    }
    // An imported share keeps the keys on which it was taken, also across a store.
    let taken = common::deal::deal(&p, (&set_up(3), &record), &[1; 32], &[2; 64]).unwrap().remove(0);
    let stored = || nunatak_cores::key::Share::decode(&taken.encode()).unwrap();
    assert!(Party::new(stored(), set_up(3).remove(0)).is_ok());
    for keys in [set_up(4).remove(0), renamed(&set_up(3)[0].name), renamed(&[0; 64])] {
        assert_eq!(Party::new(stored(), keys).err(), Some(Abort::Order));
    }
}

#[cfg(feature = "whitened")]
#[test]
fn whitened_streams_are_refused() {
    let (p, seeds) = (Profile::row(Form::Exact, 1, 3, 3).unwrap(), Seeds::Fixed("white"));
    let record = Record::dealt(3);
    let deal = |long| record.deal(&common::terms(&p, long), &[1; 64]);
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &[4; 32], &mut pk, &mut sk));
    let order = Order { signers: 0b110, approvers: 0, attempts: vec![vec![None; 4]] };
    for (long, end) in [(Long::Keccak, None), (Long::Whitened, Some(Abort::Order))] {
        let mut keys = deal(long);
        let (terms, name, kept) = (keys[0].terms, keys[0].name, import::keep(&sk));
        assert_eq!(Keygen::new(&p, record.with(&keys[0]), &seeds.get("keygen", 0, 0)).err(), end);
        assert_eq!(Host::new(&p, &terms, &name).err(), end);
        assert_eq!(Layout::new(&p, &terms, 0b111, &order).err(), end);
        let split = |terms| import::split(&p, terms, (&record.kems, &[9; 64], &name), &kept, &[6; 64]);
        assert_eq!(split(&terms).err(), end);
        // An owner that has taken other terms for this set-up, and a share that is bound to its keys.
        let dealt = split(&common::terms(&p, Long::Aes)).unwrap();
        let named = record.with(&keys[0]);
        assert_eq!(import::take(&p, (&[9; 64], &[]), named, &pk, &dealt[0], &[2; 32]).err(), end);
        let mut share =
            common::deal::deal(&p, (&deal(Long::Aes), &record), &[2; 32], &[3; 64]).unwrap().remove(0);
        share.forge(&keys[0]);
        assert_eq!(Coordinator::new(share.group(), &terms, &name, 0b110, 0b111, 0).err(), end);
        assert_eq!(share.report(&keys[0]).is_none(), end.is_some());
        assert_eq!(Party::new(share, keys.remove(0)).err(), end);
    }
}

#[test]
fn requests_are_tested_before_the_salt_goes() {
    let mut w =
        World::dealt(&Profile::row(Form::Exact, 1, 4, 3).unwrap(), Long::Aes, Seeds::Fixed("requests"));
    let order = Order { signers: 0b110, approvers: 0, attempts: vec![vec![None; 4]] };
    assert_eq!(w.parties[1].join(&[0; 48], &[]).err(), Some(Abort::Order), "no salt yet");
    let old = request(&mut w, &order);
    let good = request(&mut w, &order);
    let with = |change: &dyn Fn(&mut Request)| {
        let mut r = good.clone();
        change(&mut r);
        r.encode()
    };
    let body = |signers: u32| Order { signers, ..order.clone() }.encode();
    let missing = Order {
        approvers: 0,
        signers: 0b110,
        attempts: carry([Some(Name { batch: [9; 64], index: 0 }), None, None, None]),
    };
    let cases = [
        (old.encode(), Abort::Order),
        (with(&|r| r.kid[0] ^= 1), Abort::Order),
        (with(&|r| r.setup[0] ^= 1), Abort::Order),
        (with(&|r| r.salts.swap(1, 2)), Abort::Order),
        (with(&|r| r.body = body(0b010)), Abort::Order),
        (with(&|r| r.body = body(0b111)), Abort::Order),
        (with(&|r| r.body = body(0b1010)), Abort::Order),
        (with(&|r| (r.outsiders, r.salts) = (0b1000, [&r.salts[..], &[[0; 64]]].concat())), Abort::Order),
        (with(&|r| (r.preparers, r.salts) = (0b1111, [&r.salts[..], &[[0; 64]]].concat())), Abort::Order),
        (with(&|r| r.body.push(0)), Abort::Malformed),
        (good.encode()[1..].to_vec(), Abort::Malformed),
        (with(&|r| r.body = missing.encode()), Abort::Used),
    ];
    for (i, (bytes, why)) in cases.iter().enumerate() {
        assert_eq!(w.parties[1].join(&[0; 48], bytes).err(), Some(*why), "case {i}");
    }
    assert!(w.parties[1].join(&[0; 48], &good.encode()).is_ok());
    assert_eq!(w.parties[1].join(&[0; 48], &good.encode()).err(), Some(Abort::Order), "a batch is in work");
    assert_eq!(w.parties[1].salt(&[0; 64], &[]).err(), Some(Abort::Order), "a batch is in work");
    w.parties[1].abandon();
    assert_eq!(w.parties[1].join(&[0; 48], &good.encode()).err(), Some(Abort::Order), "the salt is gone");
    assert_eq!(w.parties[1].step(&[0; 32]).err(), Some(Abort::Order));
    assert_eq!(w.parties[1].verdict(&[0; 64]).err(), Some(Abort::Order));
    assert_eq!(w.parties[1].salt(&[0; 64], &[0; 9]).err(), Some(Abort::Malformed));
    assert!(w.parties[1].salt(&[0; 64], &[0; 10]).is_ok());
}

#[test]
fn a_carried_item_keeps_its_part_and_its_signers() {
    for form in [Form::Coarse, Form::Exact] {
        for (without, end) in [(0, refused(0, Abort::Used)), (rule::PART, None)] {
            let (mut w, seen) = start(form, 1, 1, without);
            assert_eq!(batch(&mut w, carry([None, name(&seen, 0, 2), None, name(&seen, 0, 3)])).err(), end);
        }
        for (part, without, signers, end) in [
            (0, 0, [0, 2], refused(0, Abort::Used)),
            (0, 0, [1, 2], None),
            (1, 0, [0, 2], refused(0, Abort::Used)),
            (1, rule::SETS, [0, 2], None),
            (1, 0, [1, 2], None),
        ] {
            let (mut w, seen) = start(form, 1, 1, without);
            let mut names = [None; 4];
            (w.signers, names[part]) = (signers.to_vec(), name(&seen, 0, part));
            assert_eq!(batch(&mut w, carry(names)).err(), end, "{form:?} {part} {without}");
        }
    }
}

#[test]
fn a_carried_item_keeps_its_preparers() {
    for (without, helper, end) in [(0, 3, refused(1, Abort::Used)), (rule::SETS, 3, None), (0, 0, None)] {
        let mut w =
            World::dealt(&Profile::row(Form::Coarse, 1, 4, 3).unwrap(), Long::Aes, Seeds::Fixed("preparers"));
        w.ideal = Some(Twist::default());
        w.parties.iter_mut().for_each(|p| p.leave_out(without));
        let seen = batch(&mut w, vec![vec![None; 4]]).unwrap();
        let order =
            Order { signers: 0b110, approvers: 0, attempts: carry([None, name(&seen, 0, 1), None, None]) };
        let (mut request, preparers) = (request(&mut w, &order), 0b110 | 1 << helper);
        if helper == 3 {
            request.salts.rotate_left(1);
        }
        request.preparers = preparers;
        let got = w.parties[1].join_ideal(&request.encode()).err();
        assert_eq!(got.and_then(|why| refused(1, why)), end);
    }
}

/// Without the lock two attempts name one block, and only the one to which it is bound opens it.
#[test]
fn a_block_opens_only_for_the_attempt_to_which_it_is_bound() {
    let (mut w, old) = start(Form::Exact, 1, 1, rule::LOCK);
    let new = batch(&mut w, carry([None, name(&old, 0, 1), None, None])).unwrap();
    for (seen, end) in [(&old, Some(Abort::Used)), (&new, None)] {
        let reply = top(&mut w, seen, 0, b"m").unwrap().top;
        let a = approval(&w, b"m");
        let got: Vec<_> = [1, 2].map(|j| w.parties[j].sign(&a, &on(seen, 0, &reply)).err()).to_vec();
        assert_eq!(got, [end; 2]);
    }
}

/// A real batch carries a nonce, and the reply to Verdict is false at one signer.
#[test]
fn a_false_reply_to_verdict_drops_what_the_batch_carried() {
    for lie in [false, true] {
        let (mut w, seen) = start(Form::Coarse, 1, 1, 0);
        let order =
            Order { signers: 0b110, approvers: 0, attempts: carry([name(&seen, 0, 0), None, None, None]) };
        let (request, rid) =
            (request(&mut w, &order), w.parties[0].item(&name(&seen, 0, 0).unwrap()).unwrap().rid);
        let group = w.parties[0].group().clone();
        let g = [seen.g[0].1.clone()];
        let mut watch = Watch::new(&group, &w.terms, &request, &order, &[rid], &g).unwrap();
        let mut sent: Vec<_> =
            w.parties.iter_mut().map(|p| p.join(&[1; 48], &request.encode()).unwrap()).collect();
        let mut replies = watch.round(&sent).unwrap();
        while watch.seen(&group).is_none() {
            sent = w.parties.iter_mut().zip(&replies).map(|(p, r)| p.step(r).unwrap()).collect();
            replies = watch.round(&sent).unwrap();
        }
        replies[1][0] ^= lie as u8;
        let ends: Vec<_> = w.parties.iter_mut().zip(&replies).map(|(p, r)| p.verdict(r).err()).collect();
        assert_eq!(ends, [None, lie.then_some(Abort::Test), None]);
        assert_eq!(w.parties[1].held(), if lie { (3, 0) } else { (7, 1) });
        assert_eq!(batch(&mut w, order.attempts).err(), if lie { refused(1, Abort::Used) } else { None });
    }
}

#[test]
fn joining_closes_the_earlier_attempt() {
    for (without, end) in [(0, Some(Abort::Order)), (rule::LOCK, None)] {
        let (mut w, seen) = start(Form::Exact, 1, 2, without);
        let order =
            Order { signers: 0b110, approvers: 0, attempts: carry([None, None, name(&seen, 0, 2), None]) };
        let (request, a) = (request(&mut w, &order).encode(), approval(&w, b"m"));
        w.parties[1].join_ideal(&request).unwrap();
        assert!(w.parties[1].sign(&a, &entry(START, &seen, 1, &[])).is_ok(), "other attempts go on");
        assert_eq!(w.parties[1].sign(&a, &entry(START, &seen, 0, &[])).err(), end);
    }
}

#[test]
fn a_failed_batch_drops_what_it_carried() {
    for (without, end) in [(0, refused(0, Abort::Used)), (rule::DROP_AT_FAIL, None)] {
        let (mut w, seen) = start(Form::Exact, 1, 1, without);
        let order =
            Order { signers: 0b110, approvers: 0, attempts: carry([name(&seen, 0, 0), None, None, None]) };
        let request = request(&mut w, &order).encode();
        for p in &mut w.parties {
            p.join(&[1; 48], &request).unwrap();
            assert_eq!(p.step(&[0; 32]).err(), Some(Abort::Test));
        }
        assert!(batch(&mut w, carry([None, name(&seen, 0, 1), None, None])).is_ok(), "the others are free");
        assert_eq!(batch(&mut w, order.attempts).err(), end);
    }
}

#[test]
fn a_void_attempt_drops_its_blocks_and_frees_its_nonce() {
    for (without, end) in [(0, refused(1, Abort::Used)), (rule::VOID, None)] {
        let mut w = world(Form::Coarse, 1, "void", Twist { void: Some(0), ..Twist::default() }, without);
        let seen = batch(&mut w, vec![vec![None; 4]; 2]).unwrap();
        assert_eq!(ask(&mut w, b"m", &entry(START, &seen, 0, &[])).err(), Some(Abort::Order));
        assert!(ask(&mut w, b"m", &entry(START, &seen, 1, &[])).is_ok());
        w.ideal = Some(Twist::default());
        assert!(batch(&mut w, carry([name(&seen, 0, 0), None, None, None])).is_ok());
        assert_eq!(batch(&mut w, carry([None, name(&seen, 0, 1), None, None])).err(), end);
    }
}

#[test]
fn a_dropped_item_closes_its_attempt() {
    let (mut w, seen) = start(Form::Exact, 1, 2, 0);
    let (list, a) = ([&seen.digest[..8], &[3, 0]].concat(), approval(&w, b"m"));
    assert_eq!(w.parties[1].held(), (8, 2));
    w.parties[1].salt(&[1; 64], &list).unwrap();
    assert_eq!(w.parties[1].held(), (7, 1));
    assert_eq!(w.parties[1].sign(&a, &entry(START, &seen, 0, &[])).err(), Some(Abort::Order));
    assert!(w.parties[1].sign(&a, &entry(START, &seen, 1, &[])).is_ok());
    w.parties[1].withdraw();
    assert_eq!(w.parties[1].held(), (7, 0));
    w.parties[1].discard();
    assert_eq!(w.parties[1].held(), (0, 0));
}

/// The same change at two places of the sum over F does not cancel in Check.
#[test]
fn two_equal_changes_fail_the_check() {
    for change in [0, 1] {
        let (mut w, seen) = start(Form::Coarse, 1, 1, rule::MARGIN | rule::HINTS);
        let mut reply = top(&mut w, &seen, 0, b"o").unwrap().top;
        for _ in 0..3 {
            reply = bytes(&add(&ask(&mut w, b"o", &on(&seen, 0, &reply)).unwrap(), 512));
        }
        let sent = ask(&mut w, b"o", &on(&seen, 0, &reply)).unwrap();
        let (sums, a) = (tags(&sent, 0), approval(&w, b"o"));
        let mut over_f = residues(&sums, 11);
        over_f[..2].iter_mut().for_each(|x| *x = mldsa::ring::add(*x, change));
        let last = [&bytes(&add(&sent, 1280))[..], &bytes(&over_f), &sums[32..]].concat();
        let end = w.parties[1].sign(&a, &entry(REPLY, &seen, 0, &last)).err();
        assert_eq!(end, (change == 1).then_some(Abort::Test));
    }
}

/// An item that is dropped while its batch is in work closes the new attempt at the pass.
#[test]
fn an_attempt_with_a_dropped_item_is_closed_at_the_pass() {
    for lie in [false, true] {
        let (mut w, seen) = start(Form::Coarse, 1, 2, rule::MARGIN | rule::HINTS);
        let order =
            Order { signers: 0b110, approvers: 0, attempts: carry([name(&seen, 1, 0), None, None, None]) };
        let request = request(&mut w, &order).encode();
        let rids: Vec<_> = w.parties.iter_mut().map(|p| p.join_ideal(&request).unwrap()).collect();
        let parties: Vec<_> = w.parties.iter().collect();
        let (made, next, _) =
            nunatak_cores::ideal::batch(&parties, &order, &rids[0], &[5; 32], Twist::default());
        let mut reply = top(&mut w, &seen, 0, b"o").unwrap().top;
        for _ in 0..3 {
            reply = bytes(&add(&ask(&mut w, b"o", &on(&seen, 0, &reply)).unwrap(), 512));
        }
        let sent = ask(&mut w, b"o", &on(&seen, 0, &reply)).unwrap();
        let mut last = [bytes(&add(&sent, 1280)), tags(&sent, 0)].concat();
        last[3680 + 40] ^= lie as u8;
        let a = approval(&w, b"o");
        assert_eq!(w.parties[1].sign(&a, &entry(REPLY, &seen, 0, &last)).err(), lie.then_some(Abort::Test));
        w.parties.iter_mut().zip(made).for_each(|(p, made)| p.pass_ideal(made).unwrap());
        assert_eq!(w.parties[1].sign(&a, &entry(START, &next, 0, &[])).err(), lie.then_some(Abort::Order));
    }
}

/// Joins an ideal batch everywhere, and gives what party 1 would hold at its pass.
fn joined(w: &mut World, attempts: Vec<Vec<Option<Name>>>) -> Made {
    joined_at(w, attempts, 1)
}

/// The same for party j.
fn joined_at(w: &mut World, attempts: Vec<Vec<Option<Name>>>, j: usize) -> Made {
    let order = Order { signers: 0b110, approvers: 0, attempts };
    let request = request(w, &order).encode();
    let rids: Vec<_> = w.parties.iter_mut().map(|p| p.join_ideal(&request).unwrap()).collect();
    let parties: Vec<_> = w.parties.iter().collect();
    nunatak_cores::ideal::batch(&parties, &order, &rids[0], &[5; 32], Twist::default()).0.remove(j)
}

/// The second batch carries all items of the first, so only the name of its attempt holds its last digest.
#[test]
fn a_batch_under_the_name_of_an_attempt_is_refused() {
    for again in [false, true] {
        let (mut w, seen) = start(Form::Coarse, 1, 1, 0);
        let next = batch(&mut w, carry([0, 1, 2, 3].map(|part| name(&seen, 0, part)))).unwrap();
        let mut made = joined(&mut w, vec![vec![None; 4]]);
        made.digest = if again { next.digest } else { made.digest };
        assert_eq!(w.parties[1].pass_ideal(made).err(), again.then_some(Abort::Used));
        assert_eq!(w.parties[1].held(), if again { (4, 1) } else { (8, 2) });
    }
}

/// Party j passes a new batch under its own last digest, and refuses it under a digest that memory names.
fn passes_under(mut w: World, j: usize, known: Option<[u8; 64]>) {
    let mut made = joined_at(&mut w, vec![vec![None; 4]], j);
    made.digest = known.unwrap_or(made.digest);
    assert_eq!(w.parties[j].pass_ideal(made).err(), known.map(|_| Abort::Used));
}

/// Two batches carry all items of a first one, so only the names of their attempts hold their last digests.
#[test]
fn the_name_of_each_of_two_attempts_is_refused() {
    for again in [None, Some(0), Some(1)] {
        let (mut w, seen) = start(Form::Coarse, 1, 2, 0);
        let next =
            [0, 1].map(|k| batch(&mut w, carry([0, 1, 2, 3].map(|part| name(&seen, k, part)))).unwrap());
        assert_eq!(w.parties[1].held(), (8, 2));
        passes_under(w, 1, again.map(|at: usize| next[at].digest));
    }
}

/// A helper keeps no attempt, so one item alone names each of two batches.
#[test]
fn the_name_of_each_of_two_batches_of_items_is_refused() {
    for again in [None, Some(0), Some(1)] {
        let (mut w, seen) = start(Form::Coarse, 1, 1, 0);
        let both = [seen.digest, batch(&mut w, carry([None; 4])).unwrap().digest];
        let others = both.map(|g| [1u8, 2, 3].map(|i| [&g[..8], &[i, 0]].concat()).concat()).concat();
        w.parties[0].salt(&[1; 64], &others).unwrap();
        assert_eq!(w.parties[0].held(), (2, 0));
        passes_under(w, 0, again.map(|at: usize| both[at]));
    }
}

/// A signer keeps one free item of a first batch beside an attempt of a second.
#[test]
fn the_name_of_a_free_item_is_refused_beside_an_attempt() {
    for (part, again) in (0..4).flat_map(|part| [(part, false), (part, true)]) {
        let (mut w, seen) = start(Form::Coarse, 1, 1, 0);
        batch(&mut w, carry([None; 4])).unwrap();
        let dropped = (0..4).filter(|i| *i != part).map(|i| [&seen.digest[..8], &[i as u8, 0]].concat());
        w.parties[1].salt(&[1; 64], &dropped.collect::<Vec<_>>().concat()).unwrap();
        assert_eq!(w.parties[1].held(), (5, 1));
        passes_under(w, 1, again.then_some(seen.digest));
    }
}

/// The last item of the first batch is spent, and an attempt in flight still names it.
#[test]
fn a_batch_under_the_name_of_a_spent_item_is_refused() {
    for again in [false, true] {
        let (mut w, seen) = start(Form::Coarse, 1, 1, 0);
        let next = batch(&mut w, carry([None, name(&seen, 0, 1), None, None])).unwrap();
        let others = [0, 2, 3].map(|i| [&seen.digest[..8], &[i, 0]].concat()).concat();
        w.parties[1].salt(&[1; 64], &others).unwrap();
        let reply = top(&mut w, &next, 0, b"m").unwrap().top;
        ask(&mut w, b"m", &on(&next, 0, &reply)).unwrap();
        assert_eq!(w.parties[1].held(), (3, 1));
        let mut made = joined(&mut w, vec![vec![None; 4]]);
        made.digest = if again { seen.digest } else { made.digest };
        assert_eq!(w.parties[1].pass_ideal(made).err(), again.then_some(Abort::Used));
        assert_eq!(w.parties[1].held(), if again { (3, 1) } else { (7, 2) });
    }
}

/// The same for each part once all are spent, the nonce last.
#[test]
fn a_batch_under_the_name_of_a_spent_nonce_is_refused() {
    for (part, again) in (0..4).flat_map(|part| [(part, false), (part, true)]) {
        let (mut w, seen) = start(Form::Coarse, 1, 1, rule::MARGIN | rule::HINTS);
        let kept = [0, 1, 2, 3].map(|i| name(&seen, 0, i).filter(|_| i == part));
        let next = batch(&mut w, carry(kept)).unwrap();
        let dropped = (0..4).filter(|i| *i != part).map(|i| [&seen.digest[..8], &[i as u8, 0]].concat());
        let others = dropped.collect::<Vec<_>>().concat();
        w.parties[1].salt(&[1; 64], &others).unwrap();
        let mut reply = top(&mut w, &next, 0, b"m").unwrap().top;
        for _ in 0..3 {
            reply = bytes(&add(&ask(&mut w, b"m", &on(&next, 0, &reply)).unwrap(), 512));
        }
        ask(&mut w, b"m", &on(&next, 0, &reply)).unwrap();
        assert_eq!(w.parties[1].held(), (0, 1));
        let mut made = joined(&mut w, vec![vec![None; 4]]);
        made.digest = if again { seen.digest } else { made.digest };
        assert_eq!(w.parties[1].pass_ideal(made).err(), again.then_some(Abort::Used));
        assert_eq!(w.parties[1].held(), if again { (0, 1) } else { (4, 2) });
    }
}

/// A false tag empties memory while a batch is in work, so only its request names the earlier batch.
#[test]
fn a_batch_under_the_name_of_a_carried_item_is_refused() {
    for again in [false, true] {
        let (mut w, seen) = start(Form::Coarse, 1, 2, rule::MARGIN | rule::HINTS);
        let mut made = joined(&mut w, carry([name(&seen, 1, 0), None, None, None]));
        let mut reply = top(&mut w, &seen, 0, b"o").unwrap().top;
        for _ in 0..3 {
            reply = bytes(&add(&ask(&mut w, b"o", &on(&seen, 0, &reply)).unwrap(), 512));
        }
        let sent = ask(&mut w, b"o", &on(&seen, 0, &reply)).unwrap();
        let mut last = [bytes(&add(&sent, 1280)), tags(&sent, 0)].concat();
        last[3680 + 40] ^= 1;
        let a = approval(&w, b"o");
        assert_eq!(w.parties[1].sign(&a, &entry(REPLY, &seen, 0, &last)).err(), Some(Abort::Test));
        made.digest = if again { seen.digest } else { made.digest };
        assert_eq!(w.parties[1].pass_ideal(made).err(), again.then_some(Abort::Used));
        assert_eq!(w.parties[1].held(), if again { (0, 0) } else { (3, 0) });
    }
}

/// The refusal fails the batch, so the item that it carried is dropped.
#[test]
fn a_batch_under_a_known_name_drops_what_it_carried() {
    for again in [false, true] {
        let (mut w, seen) = start(Form::Coarse, 1, 1, 0);
        let mut made = joined(&mut w, carry([name(&seen, 0, 0), None, None, None]));
        made.digest = if again { seen.digest } else { made.digest };
        assert_eq!(w.parties[1].pass_ideal(made).err(), again.then_some(Abort::Used));
        assert_eq!(w.parties[1].held(), if again { (3, 0) } else { (7, 1) });
    }
}

#[test]
fn entries_come_in_turn() {
    let (mut w, seen) = start(Form::Exact, 1, 16, 0);
    let (a, other) = (approval(&w, b"m"), approval(&w, b"other"));
    let stranger = world(Form::Exact, 1, "another key", Twist::default(), 0);
    let e = |kind: u8, k: usize, reply: &[u8]| entry(kind, &seen, k, reply);
    let (top, over) = ([0u8; 768], [0xff; 1472]);
    let cases: [(Vec<u8>, &Approval, Vec<u8>, Abort); 11] = [
        (e(START, 0, &[]), &a, e(START, 0, &[]), Abort::Order),
        (e(START, 1, &[]), &a, e(NEXT, 1, &[]), Abort::Order),
        ([e(START, 2, &[]), e(REPLY, 2, &top)].concat(), &a, e(REPLY, 2, &top), Abort::Order),
        (e(START, 3, &[]), &other, e(REPLY, 3, &top), Abort::Order),
        ([e(START, 4, &[]), e(REPLY, 4, &top)].concat(), &other, e(NEXT, 4, &[]), Abort::Order),
        (e(START, 5, &[]), &a, e(REPLY, 5, &top[1..]), Abort::Malformed),
        ([e(START, 6, &[]), on(&seen, 6, &top)].concat(), &a, e(REPLY, 6, &over), Abort::Malformed),
        ([e(START, 7, &[]), e(CLOSE, 7, &[])].concat(), &a, e(REPLY, 7, &top), Abort::Order),
        (e(START, 8, &[]), &a, e(5, 8, &[]), Abort::Malformed),
        (e(START, 9, &[]), &a, e(REPLY, 9, &[])[..9].to_vec(), Abort::Malformed),
        (e(START, 10, &[]), &a, e(START, 16, &[]), Abort::Order),
    ];
    for (k, (first, then, second, why)) in cases.iter().enumerate() {
        assert!(w.parties[1].sign(&a, first).is_ok(), "case {k}");
        assert_eq!(w.parties[1].sign(then, second).err(), Some(*why), "case {k}");
        assert_eq!(w.parties[1].held().1, 15 - k, "a refusal closes the attempts in flight");
    }
    assert_eq!(w.parties[1].sign(&a, &e(NEXT, 11, &[])).err(), Some(Abort::Order), "it has not started");
    assert_eq!(w.parties[1].sign(&approval(&stranger, b"m"), &e(START, 11, &[])).err(), Some(Abort::Order));
    assert_eq!(w.parties[0].sign(&a, &e(START, 11, &[])).err(), Some(Abort::Order), "a helper does not sign");
    assert_eq!(
        w.parties[1].sign(&other, &[e(CLOSE, 0, &[]), e(START, 11, &[])].concat()).map(|m| m.len()),
        Ok(768)
    );
    assert!(Approval::new(w.parties[0].group(), &[0; 256], b"m").is_none());
}

/// A block that fails closes the attempt, and frees the nonce and the later blocks.
#[test]
fn a_failed_block_closes_the_attempt() {
    let (mut w, seen) = start(Form::Coarse, 1, 1, 0);
    let reply = top(&mut w, &seen, 0, b"m").unwrap();
    ask(&mut w, b"m", &on(&seen, 0, &reply.top)).unwrap();
    let low: Vec<u32> = (0..512).map(|l| mldsa::ring::sub(0, reply.low_part(l) as u32)).collect();
    assert_eq!(ask(&mut w, b"m", &on(&seen, 0, &bytes(&low))).err(), Some(Abort::Order));
    assert_eq!(w.parties[1].held(), (3, 0));
    assert!(batch(&mut w, carry([name(&seen, 0, 0), None, name(&seen, 0, 2), name(&seen, 0, 3)])).is_ok());
}

/// One changed bit in a signer's answer or in a reply, at each step before the release, makes Check false.
#[test]
fn false_values_after_the_message_fail_the_check() {
    for form in [Form::Exact, Form::Coarse] {
        let loose = rule::MARGIN | rule::REMAINDER | rule::MASK_RANGE | rule::HINTS | rule::NONCE_RANGE;
        let run = |at: Option<(usize, bool, usize)>| {
            let (mut w, mut m) = (world(form, 2, "false values 1", Twist::default(), loose), Meter::new(5));
            w.coordinator.look_ahead = false;
            w.batch(&mut m, 1).unwrap();
            m.tamper(move |hop, mut message| {
                if let Some((step, from_party, byte)) = at
                    && (hop.phase, hop.step, hop.party, hop.from_party)
                        == (Phase::Online, step, 3, from_party)
                {
                    message[byte] ^= 1;
                }
                Some(message)
            });
            m.begin(Phase::Online);
            let turn = w.coordinator.begin(b"", b"m").unwrap();
            let end = w.go_on(&mut m, turn, b"", b"m").err();
            (end, w.coordinator.counts.released, w.parties.iter().map(|p| p.held().0).collect::<Vec<_>>())
        };
        assert_eq!(run(None).1, 1);
        let answers = [(0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (4, 3680), (4, 3680 + 32)];
        for (step, byte) in answers {
            let (end, released, held) = run(Some((step, true, byte)));
            assert_eq!((end, released, held[2]), (refused(2, Abort::Test), 0, 0), "answer {step}");
        }
        for (step, byte) in [(1, 13), (2, 13), (4, 13), (5, 13), (5, 3690), (5, 3690 + 32)] {
            let (end, released, _) = run(Some((step, false, byte)));
            assert!(
                matches!(end, Some(Fail::Party(_, Silence::Aborted(Abort::Test)))) && released == 0,
                "reply {step}"
            );
        }
    }
}

#[test]
fn the_coordinator_refuses_malformed_answers() {
    let (mut w, mut m) = (world(Form::Exact, 1, "answers", Twist::default(), 0), Meter::new(3));
    let (group, setup) = (w.parties[0].group().clone(), [0; 64]);
    assert!(Coordinator::new(&group, &w.terms, &setup, 0b110, 0b111, 0).is_ok());
    assert!(Coordinator::new(&group, &w.terms, &setup, 0b100, 0b111, 0).is_err());
    assert!(matches!(w.coordinator.begin(b"", b"m"), Ok(Turn::Empty)));
    assert!(w.coordinator.begin(&[0; 256], b"m").is_err() && w.coordinator.round(&[]).is_err());
    assert_eq!(w.coordinator.request(1, &[vec![0; 64], vec![0; 64]]).err(), Some(Abort::Malformed));
    assert_eq!(
        w.coordinator.request(1, &[vec![0; 64], vec![0; 64], vec![0; 63]]).err(),
        Some(Abort::Malformed)
    );
    assert_eq!(w.coordinator.request(65, &vec![vec![0; 64]; 3]).err(), Some(Abort::Order));
    w.batch(&mut m, 3).unwrap();
    for answers in [vec![vec![0; 768]], vec![vec![0; 768], vec![0; 767]]] {
        w.coordinator.begin(b"", b"m").unwrap();
        assert_eq!(w.coordinator.round(&answers).err(), Some(Abort::Malformed));
    }
    w.coordinator.begin(b"", b"m").unwrap();
    assert!(w.coordinator.round(&[vec![0; 768], vec![0; 768]]).is_ok());
}
