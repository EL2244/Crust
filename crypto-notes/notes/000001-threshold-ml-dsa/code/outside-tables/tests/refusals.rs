//! Each refusal beside a twin that passes, with the state after it.
#[path = "common/play.rs"]
#[allow(dead_code)]
mod play;

use frazil::batch::Layout;
use harness::{Meter, seed::Seeds};
use outside_tables::Abort::{Malformed, Order as Out, Test, Used};
use outside_tables::coordinator::{Schedule, Turn};
use outside_tables::key::Record;
use outside_tables::order::Order;
use outside_tables::profile::Profile;
use outside_tables::view::{ANSWER, CLOSE, LIST, MASK, OPEN, RESPOND, SEEDS, SHOW, SPEND};
use outside_tables::{Approval, Coordinator, hand, streams, view};
use play::common::World;
use play::{Play, Run};
use seed_engine::name::Request;

/// The holders 0 and 1: the parties 4 and 5 beside the four helpers of Play, and 3 and 4 beside three.
const S: u64 = 0b011;

/// A list on new items of batch 0, from this index on.
fn listed(x: &mut Play, first: usize, count: usize) -> Run {
    let positions: Vec<_> = (first..first + count).map(|i| [x.name(0, 0, i), x.name(0, 1, i)]).collect();
    let mut run = x.plan(x.name(0, 2, first), &positions);
    x.all(&mut run, LIST, 0).unwrap();
    run
}

fn world(seed: u64, count: usize) -> Play {
    let mut x = Play::new(0, seed);
    x.batch(S, [count; 3]);
    x
}

fn with(b: &[u8], at: usize, x: u8) -> Vec<u8> {
    let mut out = b.to_vec();
    out[at] = x;
    out
}

#[test]
fn an_order_keeps_to_the_profile() {
    let p = Profile::row(4, 1, 3, 2).unwrap();
    let good = Order { counts: [128, 512, 128], short: true, turn: 3, signers: 0b101 };
    let body = good.encode(&[0; 128]);
    assert_eq!(Order::decode(&p, &body), Ok(good));
    let forms = [body[..body.len() - 1].to_vec(), [&body[..], &[0]].concat(), with(&body, 6, 2)];
    assert_eq!(forms.map(|b| Order::decode(&p, &b)), [Err(Malformed); 3]);
    for counts in [[129, 2, 1], [1, 514, 1], [1, 2, 129], [1, 3, 1], [0, 0, 1]] {
        assert_eq!(Order::decode(&p, &Order { counts, ..good }.encode(&[0; 128])), Err(Out));
    }
    for (at, x) in [(7, 4), (8, 0b1), (8, 0b111), (8, 0b1001), (15, 1)] {
        assert_eq!(Order::decode(&p, &with(&body, at, x)), Err(Out));
    }
}

#[test]
fn a_request_needs_key_sets_and_the_newest_salt() {
    let mut x = Play::new(0, 1);
    let rows = x.w.nodes[0].helper().enrol(S).unwrap();
    let old = x.request(S, [1, 2, 1]).1;
    let (order, request) = x.request(S, [3, 2, 1]);
    let edit = |f: &dyn Fn(&mut Request)| {
        let mut r = Request::decode(&request).unwrap();
        f(&mut r);
        r.encode()
    };
    let wrong = [
        old,
        edit(&|r| r.kid[0] ^= 1),
        edit(&|r| r.setup[0] ^= 1),
        edit(&|r| (r.preparers, r.outsiders) = (0b0111, 0b1000)),
        edit(&|r| r.body[8] = 0b111),
        edit(&|r| {
            r.outsiders = 0b10000;
            r.salts.push([0; 64]);
        }),
    ];
    for b in &wrong {
        assert_eq!((x.w.nodes[0].helper().join(b).err(), x.signer(4).join(b)), (Some(Out), Err(Out)));
    }
    for b in [edit(&|r| r.body.truncate(16)), edit(&|r| r.body.push(0))] {
        let ends = (x.w.nodes[0].helper().join(&b).err(), x.signer(4).join(&b));
        assert_eq!(ends, (Some(Malformed), Err(Malformed)));
    }
    assert_eq!(x.signer(4).join(&edit(&|r| r.body[8] = 0b110)), Err(Out));
    assert_eq!(x.signer(5).join(&edit(&|r| r.body[16 + 64] ^= 1)), Err(Out));
    assert_eq!((x.signer(6).join(&request), x.signer(4).join(&request[1..])), (Err(Out), Err(Malformed)));
    assert_eq!(x.w.nodes[0].helper().used(), [0, 0]);
    let replies = x.until_verdict(&order, &request);
    assert_eq!(x.signer(4).join(&request), Err(Out));
    let helper = x.w.nodes[0].helper();
    assert_eq!((helper.join(&request).err(), helper.salt(&[1; 64]).err()), (Some(Out), Some(Out)));
    assert!(helper.waits_for_verdict() && helper.verdict(&[1; 48], &replies[0]).is_ok());
    assert_eq!((helper.verdict(&[1; 48], &replies[0]).err(), helper.step(&[]).err()), (Some(Out), Some(Out)));
    let helper = x.w.nodes[1].helper();
    assert_eq!(helper.verdict(&[1; 48], &with(&replies[1], 0, replies[1][0] ^ 1)).err(), Some(Test));
    assert_eq!(helper.verdict(&[1; 48], &replies[1]).err(), Some(Out));
    let helper = x.w.nodes[2].helper();
    helper.abandon();
    assert_eq!((helper.verdict(&[1; 48], &replies[2]).err(), helper.used()), (Some(Out), [1, 3]));
    let enrol = [0b11, 0b1, 0b111, 0b1001].map(|s| helper.enrol(s).err());
    assert_eq!(enrol, [None, Some(Out), Some(Out), Some(Out)]);
    // Helper 0 sends rows for these signers, and sends the same ones after a batch.
    assert!(!rows.is_empty() && x.w.nodes[0].helper().enrol(S) == Ok(rows));
}

#[test]
fn take_needs_a_live_batch_and_true_commitments() {
    let mut x = Play::new(0, 2);
    // A commitment to a token, one to a seed, the MAC, and the length.
    for (at, why) in [(2688, Test), (2688 + 128, Test), (2688 + 256, Test), (0, Malformed)] {
        let b = x.prepare(S, [1, 2, 1]);
        let takes = x.batches[b].takes.clone();
        let wrong = if at > 0 { with(&takes[0], at, takes[0][at] ^ 1) } else { takes[0][1..].to_vec() };
        assert_eq!((x.signer(4).take(&wrong), x.signer(4).take(&takes[0])), (Err(why), Err(Out)));
        assert_eq!((x.signer(5).take(&takes[1]), x.signer(5).take(&takes[1])), (Ok(()), Err(Out)));
    }
    assert_eq!((x.signer(4).held(), x.signer(5).held()), ([0; 4], [4, 8, 4, 0]));
    let b = x.prepare(S, [1, 2, 1]);
    let takes = x.batches[b].takes.clone();
    x.signer(5).abandon();
    assert_eq!((x.signer(4).take(&takes[1]), x.signer(5).take(&takes[1])), (Err(Test), Err(Out)));
    // Take leaves the commitment w free, as the specification has it.
    let b = x.prepare(S, [1, 2, 1]);
    let take = x.batches[b].takes[0].clone();
    assert_eq!(x.signer(4).take(&with(&take, 0, take[0] ^ 1)), Ok(()));
}

/// A signer and a helper refuse the bytes of their newest salt. Older bytes pass, and the coordinator hands in the
/// recorded request and Take.
#[test]
fn a_signer_holds_a_batch_once() {
    let mut x = Play::new(0, 13);
    let (order, request) = x.request(S, [1, 2, 1]);
    let (replies, fresh) = (x.until_verdict(&order, &request), x.w.seeds.get("salt", 4, x.w.batches));
    let each = x.w.nodes.iter_mut().zip(&replies);
    let sent: Vec<_> = each.map(|(h, b)| h.helper().verdict(&[1; 48], b).unwrap()).collect();
    let take = x.w.coordinator.handed(&sent).unwrap().remove(0);
    assert_eq!(x.signer(4).take(&take), Ok(()));
    let old = x.w.seeds.get("salt", 0, x.w.batches);
    let refused = (x.signer(4).salt(&fresh), x.w.nodes[0].helper().salt(&old), x.signer(4).join(&request));
    assert_eq!(refused, (Err(Used), Err(Used), Err(Out)));
    let helper = x.w.nodes[0].helper();
    assert!(helper.join(&request).is_err() && helper.salt(&[8; 64]).is_ok() && helper.salt(&old).is_ok());
    let again = |x: &mut Play| {
        assert!(x.signer(4).salt(&[8; 64]).is_ok() && x.signer(4).salt(&[8; 64]) == Err(Used));
        x.signer(4).salt(&fresh).unwrap();
        (x.signer(4).join(&request), x.signer(4).take(&take), x.signer(4).take(&take), x.signer(4).held())
    };
    assert_eq!(again(&mut x), (Ok(()), Err(Used), Err(Out), [1, 2, 1, 0]));
    let b = x.batch(S, [1, 2, 1]);
    assert_eq!(again(&mut x), (Ok(()), Err(Used), Err(Out), [2, 4, 2, 0]));
    let (newer, its, message) = (x.batches[b].rid, x.batches[b].order, x.batches[b].takes[0].clone());
    x.signer(4).expect(&newer, &its);
    assert_eq!(x.signer(4).take(&message), Err(Used));
    // Eight bytes decide, since entries name a batch by these.
    let rid = Request::decode(&request).unwrap().name(&[]);
    for (at, why) in [(8, Used), (7, Test)] {
        x.signer(4).expect(&with(&rid, at, !rid[at]).try_into().unwrap(), &order);
        assert_eq!(x.signer(4).take(&take), Err(why));
    }
    // A batch that was dropped is not known.
    x.signer(4).discard();
    assert_eq!(again(&mut x), (Ok(()), Ok(()), Err(Out), [1, 2, 1, 0]));
}

#[test]
fn a_list_needs_its_approval_and_free_distinct_items_of_one_set() {
    let mut x = world(3, 18);
    x.batch(0b101, [1, 2, 1]);
    let item = |b, kind, i| x.name(b, kind, i);
    let two = [[item(0, 0, 0), item(0, 1, 0)], [item(0, 0, 1), item(0, 1, 1)]];
    let entry = |coin, positions: &[_]| x.entry(&x.plan(coin, positions), LIST, 0);
    let good = entry(item(0, 2, 0), &two);
    let all: Vec<_> = (0..17).map(|i| [item(0, 0, i), item(0, 1, i)]).collect();
    let wrong = [
        (entry(item(0, 2, 0), &[]), Malformed),
        (entry(item(0, 2, 0), &all), Malformed),
        (good[..good.len() - 1].to_vec(), Malformed),
        (entry(item(0, 2, 0), &[two[0], [two[0][0], two[1][1]]]), Used),
        (entry(item(0, 2, 0), &[two[0], [two[1][0], two[0][1]]]), Used),
        (entry(item(0, 2, 0), &[two[0], two[1], [two[0][0], all[2][1]]]), Used),
        (entry(item(0, 2, 0), &[two[0], two[1], [all[2][0], two[0][1]]]), Used),
        (with(&good, 2, good[2] ^ 1), Used),
        (with(&good, 10, 18), Used),
        (with(&good, 20, 18), Used),
        (with(&good, 30, 18), Used),
        (entry(item(1, 2, 0), &two), Out),
        (entry(item(0, 2, 0), &[[item(1, 0, 0), two[0][1]]]), Out),
        (entry(item(0, 2, 0), &[[two[0][0], item(1, 1, 0)]]), Out),
    ];
    let (longest, again) = (entry(item(0, 2, 1), &all[1..]), entry(item(0, 2, 2), &two[..1]));
    for (b, why) in wrong {
        assert_eq!(x.raw(4, Some(S), &b), Err(why));
    }
    assert_eq!([x.raw(4, None, &good), x.raw(4, Some(0b101), &good)], [Err(Out), Err(Out)]);
    let other = Record::claim(&x.p, &[0; 64], &x.w.record.group().encode()).unwrap();
    assert_eq!(x.signer(4).sign(Approval::new(&other, S, b"", b"m"), &good), Err(Out));
    assert!(Approval::new(&other, S, &[0; 256], b"m").is_none());
    assert_eq!(x.signer(4).held(), [19, 20, 19, 0]);
    assert_eq!(x.raw(5, Some(S), &[&again[..], &longest].concat()), Err(Out));
    assert_eq!(x.signer(5).held(), [17, 17, 17, 0]);
    assert_eq!(x.raw(4, Some(S), &good).map(|b| b.len()), Ok(64));
    assert_eq!([x.raw(4, Some(S), &good), x.raw(4, Some(S), &again)], [Err(Used), Err(Used)]);
    assert_eq!(x.signer(4).held(), [17, 18, 18, 1]);
    assert!(x.raw(5, Some(S), &longest).is_ok());
}

#[test]
fn a_false_entry_closes_its_list() {
    let mut x = world(4, 64);
    let steps = [(SEEDS, 0), (MASK, 0), (MASK, 1), (OPEN, 0), (OPEN, 1), (ANSWER, 0)];
    // The steps that are taken first, an entry, a byte and the bits that are flipped in it, and the reason.
    let cases = [
        (0, (MASK, 0), None, Out),
        (0, (SEEDS, 0), Some((12, 1)), Test),
        (0, (SEEDS, 0), Some((44, 1)), Test),
        (0, (SEEDS, 0), Some((11, 1)), Malformed),
        (1, (SEEDS, 0), None, Out),
        (1, (MASK, 1), None, Out),
        (1, (MASK, 0), Some((11, 2)), Malformed),
        (1, (OPEN, 0), None, Out),
        (2, (MASK, 0), None, Out),
        (2, (ANSWER, 0), None, Out),
        (2, (OPEN, 0), Some((18, 2)), Malformed),
        (4, (MASK, 0), None, Out),
        (4, (OPEN, 0), None, Out),
        (4, (RESPOND, 0), None, Out),
        (4, (SHOW, 0), None, Out),
        (4, (ANSWER, 0), Some((36, 16)), Malformed),
        (5, (ANSWER, 1), None, Out),
        (6, (MASK, 0), None, Out),
        (6, (ANSWER, 0), None, Out),
        (6, (ANSWER, 1), None, Out),
        (6, (RESPOND, 1), None, Out),
        (6, (SHOW, 0), Some((12, 1)), Test),
        (6, (SHOW, 0), Some((12, 2)), Out),
        (6, (SHOW, 0), Some((13, 1)), Test),
        (6, (SHOW, 0), Some((45, 1)), Test),
        (6, (CLOSE, 0), Some((11, 1)), Malformed),
    ];
    for (n, (first, (kind, i), change, why)) in cases.into_iter().enumerate() {
        let mut run = listed(&mut x, 2 * n, 2);
        steps[..first].iter().for_each(|&(kind, i)| x.all(&mut run, kind, i).unwrap());
        let (mut entry, before) = (x.entry(&run, kind, i), x.signer(4).held());
        change.into_iter().for_each(|(at, by)| entry[at] ^= by);
        assert_eq!(x.raw(4, None, &entry), Err(why), "{n}");
        assert_eq!(x.signer(4).held(), [before[0], before[1], before[2], 0]);
        let next = steps.get(first).map_or((RESPOND, 0), |s| *s);
        assert_eq!(
            (x.ask(&mut run, next.0, next.1, 4), x.ask(&mut run, next.0, next.1, 5)),
            (Err(Out), Ok(()))
        );
        x.signer(5).withdraw();
    }
    // D = P is refused, and P - 1 is taken.
    for (n, d) in [seed_engine::large::P, seed_engine::large::P - 1].into_iter().enumerate() {
        let mut run = listed(&mut x, 52 + n, 1);
        steps[..2].iter().for_each(|&(kind, i)| x.all(&mut run, kind, i).unwrap());
        let entry = [&x.entry(&run, OPEN, 0)[..12], &d.to_le_bytes()[..7]].concat();
        assert_eq!(x.raw(4, None, &entry).is_ok(), n == 1);
    }
    let run = listed(&mut x, 56, 1);
    let (seeds, open) = (x.entry(&run, SEEDS, 0), x.signer(4).held()[3]);
    assert_eq!((x.raw(4, None, &seeds[..11]), x.signer(4).held()[3]), (Err(Malformed), open));
    assert_eq!((x.raw(4, None, &seeds[..20]), x.raw(4, None, &seeds)), (Err(Malformed), Err(Out)));
    assert_eq!([x.raw(4, None, &[9; 12]), x.raw(4, None, &[SPEND; 11])], [Err(Malformed), Err(Malformed)]);
    let close = x.entry(&run, CLOSE, 0);
    assert_eq!(
        [x.raw(4, None, &close.repeat(256)), x.raw(4, None, &close.repeat(257))],
        [Ok(vec![]), Err(Malformed)]
    );
}

#[test]
fn only_a_showing_of_one_frees_items() {
    let mut x = world(5, 60);
    let (mut seen, mut first) = ([false; 2], 0);
    while seen != [true; 2] {
        let mut run = listed(&mut x, first, 3);
        x.all(&mut run, SEEDS, 0).unwrap();
        let (b, before) = (x.test(&mut run, 0), x.signer(4).held());
        x.all(&mut run, MASK, 1).unwrap();
        let respond = x.entry(&run, RESPOND, 0);
        assert!(x.raw(4, None, &respond).is_ok() && x.raw(4, None, &respond) == x.raw(4, None, &respond));
        x.all(&mut run, SHOW, 0).unwrap();
        let show = x.entry(&run, SHOW, 0);
        if b == 1 {
            assert_eq!(x.signer(4).held(), [before[0] + 2, before[1] + 1, before[2], 0]);
            assert_eq!([x.raw(4, None, &respond), x.raw(4, None, &show)], [Err(Out), Ok(vec![])]);
            let relist = |x: &Play, a, k| {
                x.entry(&x.plan(x.name(0, 2, first + 1), &[[x.name(0, 0, a), x.name(0, 1, k)]]), LIST, 0)
            };
            let ends = [(first, first + 2), (first + 1, first + 1), (first + 1, first + 2)]
                .map(|(a, k)| relist(&x, a, k));
            assert_eq!(ends.map(|b| x.raw(4, Some(S), &b).err()), [Some(Used), Some(Used), None]);
        } else {
            assert_eq!(x.signer(4).held(), before);
            x.all(&mut run, OPEN, 1).unwrap();
            assert_eq!((x.ask(&mut run, ANSWER, 1, 4), x.raw(4, None, &show)), (Ok(()), Err(Out)));
            assert_eq!(x.signer(4).held(), [before[0], before[1], before[2], 0]);
        }
        (4..6).for_each(|j| x.signer(j).withdraw());
        (seen[b as usize], first) = (true, first + 3);
    }
}

#[test]
fn spending_closes_lists_and_is_final() {
    let mut x = world(6, 12);
    let spend = |x: &Play, kind: u8, i| [&[SPEND], &x.name(0, kind, i).short()[..], &[kind]].concat();
    for kind in 0..3 {
        let first = 2 * kind as usize;
        listed(&mut x, first, 1);
        let (other, own) = (spend(&x, kind, 11), spend(&x, kind, first));
        assert!(x.raw(4, None, &other).is_ok() && x.signer(4).held()[3] == 1);
        assert!(x.raw(4, None, &own).is_ok() && x.signer(4).held()[3] == 0);
    }
    assert_eq!((x.signer(4).held(), x.signer(5).held()), ([8, 8, 8, 0], [9, 9, 9, 3]));
    let (whole, wrong) = (spend(&x, 3, 0), spend(&x, 4, 0));
    assert_eq!([x.raw(5, None, &wrong), x.raw(5, None, &whole)], [Err(Malformed), Ok(vec![])]);
    assert_eq!(x.signer(5).held(), [0; 4]);
    x.signer(4).discard();
    assert_eq!(x.signer(4).held(), [0; 4]);
}

#[test]
fn a_spent_batch_closes_a_list_by_its_coin_alone() {
    let mut x = world(9, 2);
    x.batch(S, [1, 2, 1]);
    x.batch(0b101, [1, 2, 1]);
    for (b, signers) in [(1, S), (2, 0b101)] {
        let items = if b == 1 { 0 } else { 2 };
        let entry = x.entry(&x.plan(x.name(b, 2, 0), &[[x.name(items, 0, 0), x.name(items, 1, 0)]]), LIST, 0);
        assert!(x.raw(4, Some(signers), &entry).is_ok());
    }
    let spend = [&[SPEND], &x.name(1, 0, 0).short()[..], &[3]].concat();
    assert!(x.signer(4).held()[3] == 2 && x.raw(4, None, &spend).is_ok() && x.signer(4).held()[3] == 1);
    x.signer(4).withdraw_from(S);
    assert_eq!(x.signer(4).held(), [1, 2, 2, 1]);
    // A message that opens and closes a list, and then fails, leaves the older list open.
    let run = x.plan(x.name(0, 2, 0), &[[x.name(0, 0, 1), x.name(0, 1, 1)]]);
    let message = [x.entry(&run, LIST, 0), x.entry(&run, CLOSE, 0), vec![9]].concat();
    assert_eq!((x.raw(4, Some(S), &message), x.signer(4).held()), (Err(Malformed), [0, 1, 1, 1]));
    x.signer(4).withdraw_from(0b101);
    assert_eq!(x.signer(4).held(), [0, 1, 1, 0]);
}

#[test]
fn abandon_forgets_the_salt_and_a_refusal_fails_the_batch() {
    let mut x = Play::new(0, 10);
    let request = x.request(S, [1, 2, 1]).1;
    x.w.nodes[0].helper().abandon();
    x.signer(4).abandon();
    let ends = [0, 1].map(|a| x.w.nodes[a].helper().join(&request).err());
    assert_eq!(
        (ends, x.signer(4).join(&request), x.signer(5).join(&request)),
        ([Some(Out), None], Err(Out), Ok(()))
    );
    x.w.nodes[1].helper().abandon();
    // An odd square: the first reply after that to Join holds the squares.
    for turn in 0..2 {
        let request = x.request(S, [1, 2, 1]).1;
        let helpers = &mut x.w.nodes[..4];
        let sent: Vec<_> = helpers.iter_mut().map(|h| h.helper().join(&request).unwrap()).collect();
        let replies = x.w.coordinator.batch(&sent).unwrap().0;
        let sent: Vec<_> =
            helpers.iter_mut().zip(&replies).map(|(h, b)| h.helper().step(b).unwrap()).collect();
        let replies = x.w.coordinator.batch(&sent).unwrap().0;
        let (order, terms) =
            (Order::decode(&x.p, &Request::decode(&request).unwrap().body).unwrap(), x.w.terms);
        let (layout, plan) = Layout::new(&x.p.inner, &terms, &order.inner(), 0).unwrap();
        let (nonce, kits) = (&layout.nonces[0].lifts, &layout.kits);
        let lifts = [
            [&nonce[0][0], &nonce[1][0], &kits[0].circle[0]],
            [&kits[0].low[0], &kits[1].circle[0], &kits[1].low[0]],
        ];
        for (a, lift) in lifts[turn].into_iter().enumerate() {
            let at = plan.reply_at(plan.place_of_public(lift.square.unwrap()), a).start;
            let helper = helpers[a].helper();
            assert_eq!(helper.step(&with(&replies[a], at, replies[a][at] ^ 1)).err(), Some(Test));
            assert!(helper.salt(&[1; 64]).is_ok() && helper.step(&replies[a]).err() == Some(Out));
        }
        assert!(helpers[3].helper().step(&replies[3]).is_ok());
        helpers[3].helper().abandon();
    }
}

#[test]
fn the_coordinator_retires_sets_and_forgets_messages() {
    let p = Profile::row(3, 1, 4, 2).unwrap();
    let mut w = World::dealt(&p, Seeds::Run(3), 0).small(3);
    w.short = true;
    let other = Profile::row(4, 1, 4, 2).unwrap();
    let terms = seed_engine::keys::Terms { n: other.m, slots: other.slots(), ..w.terms };
    assert_eq!(Coordinator::new(&w.record, &terms, w.coordinator.schedule()).err(), Some(Out));
    w.sign(&mut Meter::new(7), S, b"m").unwrap();
    assert_eq!(
        (w.coordinator.resume().err(), w.coordinator.order(S, 129, true).err()),
        (Some(Out), Some(Out))
    );
    assert!(w.nodes[3].signer().held() != [0; 4] && w.coordinator.retire(0b101).is_err());
    w.sign(&mut Meter::new(7), 0b1100, b"m").unwrap();
    let free = |w: &World| w.coordinator.order(0b1100, 0, true).unwrap().counts;
    let before = free(&w);
    let end = w.coordinator.retire(S).unwrap().concat();
    assert!(
        (3..5).all(|j| w.nodes[j].signer().sign(None, &end).is_ok() && w.nodes[j].signer().held() == [0; 4])
    );
    assert!(free(&w) == before && w.sign(&mut Meter::new(7), 0b1100, b"m").is_ok());
    assert!(w.sign(&mut Meter::new(7), S, b"m").is_ok());
    // A batch of one list, which is given up: the Spend rides on the next message.
    w.discard();
    let one = Order { counts: [1, 1, 1], ..w.coordinator.order(S, 1, true).unwrap() };
    w.batch(&mut Meter::new(7), &one).unwrap();
    assert!(matches!(w.coordinator.begin(S, b"", b"m"), Ok(Turn::List(_))));
    assert_eq!(w.coordinator.retire(S).err(), Some(Out));
    w.coordinator.abandon();
    w.batch(&mut Meter::new(7), &one).unwrap();
    let Ok(Turn::List(next)) = w.coordinator.resume() else { panic!("a list") };
    assert_eq!([next[0], next[12], next[24]], [CLOSE, SPEND, LIST]);
    w.coordinator.abandon();
    assert_eq!(w.coordinator.retire(S).unwrap()[0][..24], next[..24]);
    assert!(w.coordinator.retire(S).unwrap().is_empty());
    w.coordinator.discard();
    assert_eq!(w.coordinator.resume().err(), Some(Out));
}

#[test]
fn a_refused_message_drops_a_batch_that_is_used_up() {
    let mut x = world(12, 2);
    (0..63).for_each(|_| _ = x.batch(S, [0, 2, 0]));
    let spends: Vec<_> =
        (0..2).flat_map(|i| [&[SPEND], &x.name(1, 1, i).short()[..], &[1]].concat()).collect();
    let request = x.request(S, [0, 2, 0]).1;
    assert_eq!(x.signer(4).join(&request), Err(Out));
    assert_eq!(x.raw(4, None, &[&spends[..], &[9]].concat()), Err(Malformed));
    assert_eq!(x.signer(4).join(&request), Ok(()));
}

#[test]
fn sets_read_holders_above_31() {
    let mut w = World::dealt(&Profile::row(3, 1, 40, 2).unwrap(), Seeds::Run(4), 0).small(3);
    let (sets, record) = ([1 | 1 << 33, 1 | 1 << 39], w.record.clone());
    let head = |s| streams::stream(&[1; 32], &streams::Label::Enrol([2; 64], s), 0, 0, 3).byte();
    let coin = view::Name { rid: [0; 64], kind: 2, index: 0 };
    let first = |s| view::list(&record, (s, &[0; 64]), (&coin, &[]), &[]);
    assert!(head(sets[0]) != head(sets[1]) && first(sets[0]) != first(sets[1]));
    w.short = true;
    sets.iter().for_each(|&s| drop(w.sign(&mut Meter::new(43), s, b"m").unwrap()));
}

#[test]
fn the_coordinator_holds_a_batch_once() {
    let mut x = Play::new(0, 11);
    let (order, request) = x.request(S, [1, 2, 1]);
    let replies = x.until_verdict(&order, &request);
    let each = x.w.nodes.iter_mut().zip(&replies);
    let sent: Vec<_> = each.map(|(h, b)| h.helper().verdict(&[1; 48], b).unwrap()).collect();
    let rid = Request::decode(&request).unwrap().name(&[]);
    assert!(x.w.coordinator.handed(&sent).is_ok());
    assert_eq!(x.w.coordinator.hold(&rid, &order, &sent).err(), Some(Used));
    let mut other =
        |at: usize| x.w.coordinator.hold(&with(&rid, at, !rid[at]).try_into().unwrap(), &order, &sent).err();
    assert_eq!([other(8), other(7), other(8), other(7)], [Some(Used), None, Some(Used), Some(Used)]);
}

/// After a pass the signers miss the lists on 200 batches, which the coordinator alone holds.
#[test]
fn owed_entries_stay_under_the_cap_of_a_message() {
    let (mut x, mut m) = (Play::new(0, 13), Meter::new(7));
    let (order, request) = x.request(S, [2, 2, 2]);
    let replies = x.until_verdict(&order, &request);
    let each = x.w.nodes.iter_mut().zip(&replies);
    let sent: Vec<_> = each.map(|(h, b)| h.helper().verdict(&[1; 48], b).unwrap()).collect();
    (x.w.enrolled, x.w.short, x.w.size) = (vec![S], true, 4);
    x.w.coordinator.reschedule(Schedule { width: 2, early: false, length: 1, least: 1 }).unwrap();
    let outage = |w: &mut World, first: u8| {
        w.sign(&mut Meter::new(7), S, b"m").unwrap();
        for i in 0..200 {
            w.coordinator.hold(&core::array::from_fn(|k| [i, first][k % 2]), &order, &sent).unwrap();
        }
        while let Ok(Turn::List(_)) = w.coordinator.begin(S, b"", b"m") {
            w.coordinator.abandon();
        }
    };
    x.batch(S, [12; 3]);
    outage(&mut x.w, 0);
    x.batch(S, [4; 3]);
    // A List takes the newest entries, and among them the Close of the list before it.
    for _ in 0..2 {
        let Ok(Turn::List(list)) = x.w.coordinator.resume() else { panic!("a list") };
        assert!(list.len() == 12 * 255 + 32 && x.raw(4, Some(S), &list).is_ok());
        assert_eq!(x.signer(4).held()[3], 2);
        x.w.coordinator.abandon();
    }
    // The older ones follow, down to the first showing.
    (0..3).for_each(|_| drop(x.w.sign(&mut m, S, b"m").unwrap()));
    assert!((4..6).all(|j| x.signer(j).held()[3] == 1));
    outage(&mut x.w, 1);
    let end = x.w.coordinator.retire(S).unwrap();
    assert!(end.len() == 3 && end[0].len() == 12 * 256);
    assert!((4..6).all(|j| end.iter().all(|b| x.raw(j, None, b).is_ok()) && x.signer(j).held() == [0; 4]));
}

#[cfg(feature = "whitened")]
#[test]
fn whitened_streams_are_refused() {
    use outside_tables::key::{Host, Share};
    use outside_tables::{Helper, pairs::Pairs};
    use seed_engine::keys::{Long, deal};
    let p = Profile::row(3, 1, 4, 2).unwrap();
    for (long, end) in [(Long::Keccak, None), (Long::Whitened, Some(Out))] {
        let pairs = Pairs::deal(&p, &[1; 64]).remove(0);
        let terms = play::common::terms(&pairs, long);
        let mut keys = deal(&terms, &[5; 64], &[1; 64]).unwrap();
        let share = frazil::lab::deal(&p.inner, &keys, &[2; 64]).0.remove(0);
        let share = Share::dealt(share, &keys[0], &pairs);
        assert_eq!(Host::new(&p, &terms, &keys[0].name, &pairs.tie()).err(), end);
        assert_eq!(Coordinator::new(share.record(), &terms, play::common::TWO).err(), end);
        assert_eq!(Helper::new(share, keys.remove(0), &pairs).err(), end);
    }
}

#[test]
fn batches_and_lists_have_their_bounds() {
    let mut x = world(7, 66);
    (0..64).for_each(|i| drop(listed(&mut x, i, 1)));
    let more = x.entry(&x.plan(x.name(0, 2, 64), &[[x.name(0, 0, 64), x.name(0, 1, 64)]]), LIST, 0);
    assert_eq!(x.raw(4, Some(S), &more), Err(Out));
    x.signer(4).withdraw();
    assert!(x.raw(4, Some(S), &more).is_ok());
    (0..63).for_each(|_| _ = x.batch(S, [0, 2, 0]));
    let request = x.request(S, [0, 2, 0]).1;
    assert_eq!(x.signer(4).join(&request), Err(Out));
    x.signer(4).discard();
    assert_eq!(x.signer(4).join(&request), Ok(()));
}

#[test]
fn the_coordinator_tests_counts_lengths_and_turns() {
    let mut x = Play::new(0, 8);
    let usual = Schedule { width: 2, early: false, length: 6, least: 1 };
    let rows: Vec<_> = (0..4).map(|a| x.w.nodes[a].helper().enrol(0b101).unwrap()).collect();
    let c = &mut x.w.coordinator;
    for s in [
        Schedule { least: 0, ..usual },
        Schedule { least: 7, ..usual },
        Schedule { length: 17, ..usual },
        Schedule { width: 17, ..usual },
    ] {
        assert_eq!(c.reschedule(s), Err(Out));
    }
    assert_eq!((c.reschedule(usual), c.schedule()), (Ok(()), usual));
    let mut short = rows.clone();
    short.iter_mut().for_each(|b| b.push(0));
    let ends = [
        c.enrolled(1, &rows),
        c.enrolled(0b101, &rows[1..]),
        c.enrolled(0b101, &short),
        c.enrolled(0b101, &rows),
    ];
    assert_eq!((ends, c.enrolled(0b101, &rows)), ([Err(Out), Err(Out), Err(Malformed), Ok(())], Err(Out)));
    let order = c.order(0b101, 2, true).unwrap();
    assert_eq!((c.order(S, 2, true).err(), c.begin(S, b"", b"m").err()), (Some(Out), Some(Out)));
    let request = |c: &mut Coordinator, o, n, len| c.request(&o, &vec![vec![0; len]; n]).err();
    let ends = [(order, 0, 64), (order, 6, 63), (Order { signers: S, ..order }, 6, 64)]
        .map(|(o, n, len)| request(c, o, n, len));
    assert_eq!(ends, [Some(Out), Some(Malformed), Some(Out)]);
    assert_eq!(
        [c.batch(&[]).err(), c.handed(&[]).err(), c.round(&[]).err(), c.resume().err()],
        [Some(Out); 4]
    );
    // Hand-offs of the right form come too early, and end the batch.
    let hands: Vec<_> = (0..4).map(|a| vec![0; hand::sent_bytes(&x.p, &order, a)]).collect();
    let joins = vec![vec![0; 96]; 4];
    assert!(hand::add(&x.p, &order, &hands).is_ok());
    assert_eq!((request(c, order, 6, 64), c.batch(&joins).err()), (None, None));
    assert_eq!(
        (request(c, order, 6, 64), c.handed(&hands).err(), c.batch(&joins).err()),
        (None, Some(Out), Some(Out))
    );
    assert_eq!(
        (c.begin(0b101, &[0; 256], b"m").err(), c.begin(0b101, b"", b"m")),
        (Some(Out), Ok(Turn::Empty))
    );
    x.batch(S, [24, 24, 24]);
    // No answers, a short one, a long one, and a false term in Answer.
    for (case, why) in [Out, Malformed, Malformed, Test].into_iter().enumerate() {
        let (mut turn, mut round) = (x.w.coordinator.begin(S, b"", b"m").unwrap(), 0);
        assert_eq!(x.w.coordinator.begin(S, b"", b"m").err(), Some(Out));
        let end = loop {
            let (Turn::List(b) | Turn::Step(b)) = turn else { panic!("a message") };
            let mut answers: Vec<_> = (4..6).map(|j| x.raw(j, Some(S), &b).unwrap()).collect();
            match (case, round) {
                (0, 1) => answers.clear(),
                (1, 1) => drop(answers[1].pop()),
                (2, 1) => answers[0].push(0),
                (3, 3) => answers[0][0] ^= 1,
                _ => {}
            }
            round += 1;
            match x.w.coordinator.round(&answers) {
                Ok(next) => turn = next,
                Err(why) => break why,
            }
        };
        assert_eq!((end, x.w.coordinator.round(&[vec![], vec![]]).err()), (why, Some(Out)));
    }
    assert_eq!(x.w.coordinator.counts.spent, [24, 24, 4]);
}

#[test]
fn the_first_fault_decides() {
    let mut x = world(14, 4);
    x.batch(0b101, [1, 2, 1]);
    let item = |b, kind, i| x.name(b, kind, i);
    let entry = |positions: &[_]| x.entry(&x.plan(item(0, 2, 0), positions), LIST, 0);
    let (first, other) = ([item(0, 0, 0), item(0, 1, 0)], [item(1, 0, 0), item(1, 1, 0)]);
    let lists = [entry(&[first, first, other]), entry(&[first, other, first])];
    assert_eq!(lists.map(|b| x.raw(4, Some(S), &b)), [Err(Used), Err(Out)]);
    // A value out of range in the rows of the first sender, and in the first attempt of the first helper.
    let full = |b: &[u8], from: usize, len: usize| [&b[..from], &vec![255; len], &b[from + len..]].concat();
    let mut rows: Vec<_> = (0..4).map(|a| x.w.nodes[a].helper().enrol(0b110).unwrap()).collect();
    rows[2] = full(&rows[2], 0, 3);
    assert_eq!(x.w.coordinator.enrolled(0b110, &rows), Err(Malformed));
    let (order, request) = x.request(0b110, [2, 2, 1]);
    let replies = x.until_verdict(&order, &request);
    let each = x.w.nodes.iter_mut().zip(&replies);
    let sent: Vec<_> = each.map(|(h, b)| h.helper().verdict(&[1; 48], b).unwrap()).collect();
    for wrong in [full(&sent[0], 0, 6000), sent[0][1..].to_vec()] {
        let all = [&[wrong][..], &sent[1..]].concat();
        assert_eq!(x.w.coordinator.hold(&[9; 64], &order, &all).err(), Some(Malformed));
    }
    assert!(x.w.coordinator.hold(&[9; 64], &order, &sent).is_ok());
    // The same in the first of two masked numbers of the first signer.
    let mut y = Play::new(0, 15);
    y.w.coordinator.reschedule(Schedule { width: 2, early: false, length: 2, least: 1 }).unwrap();
    y.batch(S, [4; 3]);
    let Ok(Turn::List(list)) = y.w.coordinator.begin(S, b"", b"m") else { panic!("a list") };
    let answers: Vec<_> = (4..6).map(|j| y.raw(j, Some(S), &list).unwrap()).collect();
    let Ok(Turn::Step(step)) = y.w.coordinator.round(&answers) else { panic!("a step") };
    let mut answers: Vec<_> = (4..6).map(|j| y.raw(j, None, &step).unwrap()).collect();
    answers[0] = full(&answers[0], 0, 7);
    assert_eq!((answers[0].len(), y.w.coordinator.round(&answers).err()), (14, Some(Malformed)));
}
