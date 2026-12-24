//! A set of key tags that is made while a new part comes (proofs/stateless-keygen.md, section 7).
//!
//! Honest party 0 loses its disk and draws anew. A request for a set of key tags and the new part reach an honest
//! giver at once. If the giver reads the pair key again after the first polynomial, this one leaves under the old pad,
//! and the rest and the MAC under the new key. The last play sets the same race at the prover. The crate gives a value
//! of a set 24 bits and its host takes one call at a time. The variants give a value 23 bits, and two of them let two
//! calls meet. Each trial starts all four parties from the same disks and holds one loss.
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod pairs;
use attacks_stateless::algebra::solve;
use attacks_stateless::bits::threads;
use attacks_stateless::hosts::{at_once, delivery_at_once};
use attacks_stateless::{report, roomy};
use common::{Approves, coordinator};
use mldsa::ring::sub;
use mldsa::{Poly, Q};
use nunatak_stateless::bytes::Code;
use nunatak_stateless::coordinator::Status;
use nunatak_stateless::keygen::key::{give_one, given_len, open_given, read_key_tags};
use nunatak_stateless::keygen::wire::{Delivery, Reply, Request};
use nunatak_stateless::link::{Kind, Session, formatted, unpack};
use nunatak_stateless::oracle::{item_mask, mac};
use nunatak_stateless::tags::{self, Tag};
use pairs::{Group, J, Judge, Talk, ask};

/// The results of a step on each number below n, on several threads.
fn each<T: Send>(n: usize, step: impl Fn(usize) -> T + Sync) -> Vec<T> {
    std::thread::scope(|scope| {
        let part = |k: usize| roomy(|| (k..n).step_by(threads()).map(|i| (i, step(i))).collect::<Vec<_>>());
        let parts: Vec<_> = (0..threads()).map(|k| scope.spawn(move || part(k))).collect();
        let mut all: Vec<_> = parts.into_iter().flat_map(|p| p.join().expect("a part")).collect();
        all.sort_by_key(|x| x.0);
        all.into_iter().map(|x| x.1).collect()
    })
}

/// The test of range alone, on sets whose first block lies under the pad of another key.
#[test]
fn the_chance_of_a_raced_set() {
    let (kd, set, n) = ([1; 64], vec![[0; 9]; 2816], given_len(true));
    let passes = each(4000, |i| {
        let [old, new] = ["old", "new"].map(|key| harness::seed::fixed(key, i as u64));
        let mut given = give_one(&new, &kd, 1, 0, 2, true, &set);
        given.body[..n / 11].copy_from_slice(&give_one(&old, &kd, 1, 0, 2, true, &set).body[..n / 11]);
        let code = Code::new().fixed(&kd).number(1).number(1).number(0).number(2).string(&given.body[..n]);
        given.body[n..].copy_from_slice(&mac(&new, b"key-tags", &code.bytes));
        read_key_tags(&open_given(&new, &kd, 0, &given).expect("a MAC that holds")).is_some()
    });
    let count = passes.iter().filter(|&&p| p).count();
    report("sets with one block under another pad", &format!("passed {count} of 4000"), "passed 0 of 4000");
}

/// One loss of party 0. Giver 1 is asked for the set about party 2, and giver 2 for that about J. The coordinator
/// delivers these sets ahead of those that PairWith gives. It gives the XOR of both forms of the set about J.
fn loss(base: &Group, trial: usize) -> (Group, Vec<u8>) {
    let mut group = base.again();
    let (pairings, finals) = group.repair(0, Some([trial as u8; 32]));
    let (mut early, mut late) = (Vec::new(), group.pair(J, &pairings[J]));
    for (giver, about) in [(1, 2), (2, J)] {
        let (fetch, pairing) = (Request::Tags { to: 0, about }, pairings[giver].as_ref().expect("a pairing"));
        let replies = at_once(&mut group.makers[giver], &fetch.encode(), &pairing.encode());
        match replies.map(|r| Reply::decode_named(&r).expect("a reply").1) {
            [Reply::Given(set), Reply::Final { given, .. }] => (early.push(set), late.extend(given)),
            _ => panic!("sets"),
        };
        group.signers[giver] = group.signer(giver);
    }
    let again = late.iter().find(|g| g.from == 2 && g.about == J).expect("a set");
    let xor = early[1].body.iter().zip(&again.body).map(|(a, b)| a ^ b).collect();
    group.deliver(0, finals, [early, late].concat());
    (group, xor)
}

/// How many of 8 messages a choice of roles signs, and the refusals.
fn signs(group: &mut Group, roles: [usize; 3]) -> String {
    let (mut signed, mut refusals) = (0, Vec::new());
    for m in 0..8 {
        let approved = formatted(b"", format!("message {m}").as_bytes()).expect("a message");
        let c = coordinator(&group.own.pk, group.own.kd, &approved, 1, 1, 0, 2, vec![roles]);
        let mut c = c.expect("a coordinator").with_passes(1);
        while *c.status() == Status::Going {
            for (party, bytes) in c.requests() {
                let reply = group.signers[party].answer_on(&bytes, &approved);
                c.take(party, &bytes, reply);
            }
        }
        signed += usize::from(c.signer().is_some());
        refusals.extend_from_slice(c.refusals());
    }
    refusals.dedup();
    format!("signed {signed} of 8, refusals {refusals:?}")
}

/// Each tag on polynomials 0 to 4 that party 0 shows J in step 7 on a message, less the value that J expects.
fn misses(group: &Group, m: usize) -> Vec<(Poly, Tag)> {
    let (own, mut signers) = (&group.own, (0..4).map(|i| group.signer(i)).collect::<Vec<_>>());
    let message = formatted(b"", format!("message {m}").as_bytes()).expect("a message");
    let session = |kind, items| Session { kind, plan: 1, roles: [2, 0, J], message: message.clone(), items };
    let mut nonces =
        Talk::new(own, &session(Kind::Nonces, (0..4).map(|nu| (nu, 0)).collect()), Default::default());
    nonces.run(&mut signers, 7).expect("roundings");
    let mut talk =
        Talk::new(own, &session(Kind::Attempts, (0..8).map(|i| (i / 2, i % 2)).collect()), nonces.cookies);
    talk.run(&mut signers, 8).expect("step 7");
    let (challenges, seven) = (talk.challenges(own), talk.read(own, 8, 1));
    let (chi, lasting) = tags::lasting(&own.seeds[0], &own.kd, own.rules, J);
    let (mut at, mut passed, mut out) = (0, 4, Vec::new());
    for (&(nu, _), c) in talk.session.items.iter().zip(challenges) {
        if passed == nu {
            continue;
        }
        let kind = seven[at];
        at += if kind == 0 { 2 + 736 + 27 } else { 1 + 4416 + 27 };
        if kind == 2 {
            let psi = unpack(&seven, &mut at, 1280, 23).expect("values");
            let code = [1, nu].map(u32::to_le_bytes).concat();
            let masks =
                [0, 1, 2, 3, 4].map(|p| item_mask(&own.seeds[0], &own.kd, &talk.mu, &code, p, J as u32));
            let want = tags::expect(&chi, &masks, &lasting, &c, &[0, 1, 2, 3, 4], &psi);
            let tag = tags::decode(&seven, at).expect("a tag");
            out.push((c, std::array::from_fn(|row| sub(tag[row], want[row]))));
            (at, passed) = (at + 27, nu);
        }
    }
    out
}

/// The plays go on from the first trial in which party 0 stores a false set, or from the first trial if none does.
#[test]
#[ignore = "its variant runs it"]
fn a_set_and_a_part_at_once() {
    roomy(|| {
        let base = Group::generate("attacks-stateless/pairs");
        let judge = Judge::of(&base);
        let about_j = judge.key_tags(J);
        let wrong = each(200, |trial| {
            let group = loss(&base, trial).0;
            [judge.false_set(&group, 2, 1), judge.false_set(&group, J, 2)]
        });
        let count = wrong.as_flattened().iter().filter(|&&w| w).count();
        report(
            "200 trials of one loss, two sets each",
            &format!("false sets stored {count} of 400"),
            "false sets stored 0 of 400",
        );
        let mut group = loss(&base, wrong.iter().position(|w| w[0]).unwrap_or(0)).0;
        let all = "signed 8 of 8, refusals []";
        report("the honest triple, giver 1 deals, party 0 is E1", &signs(&mut group, [1, 0, 2]), all);
        report("the honest triple, giver 1 deals, party 0 is E2", &signs(&mut group, [1, 2, 0]), all);
        report("the honest triple, with party 0 as the dealer", &signs(&mut group, [0, 1, 2]), all);
        // A miss is the sum of c_k (false U_k - true U_k). J stops if the tags of one message miss nothing.
        let (group, xor) = loss(&base, wrong.iter().position(|w| w[1]).unwrap_or(0));
        let any = misses(&group, 0).iter().any(|m| m.1 != [0; 9]);
        let lists = if any { each(150, |m| misses(&group, m)) } else { Vec::new() };
        let messages = (0..=lists.len()).find(|&m| lists[..m].concat().len() >= 264).unwrap_or(lists.len());
        let seen = lists.concat();
        let (used, mut read, mut right) = (seen.len().min(264), 0, 0);
        let mixed = unpack(&xor, &mut 0, 2304, 23).expect("values");
        for row in (0..9).filter(|_| any) {
            let rows = seen[..used].iter().map(|(c, miss)| c.iter().copied().chain([miss[row]]).collect());
            for (k, step) in solve(rows.collect(), 256).unwrap_or_default().into_iter().enumerate() {
                // Where two values differ in the bits of x, (x + their difference) / 2 holds the ones of the second.
                let x = i64::from(mixed[9 * k + row]);
                let sums = [i64::from(step), i64::from(step) - i64::from(Q)].map(|d| x + d);
                let fit: Vec<_> =
                    sums.into_iter().filter(|s| *s >= 0 && s % 2 == 0 && (s / 2) & !x == 0).collect();
                if let [sum] = fit[..] {
                    read += x.count_ones();
                    right += (x & !((x & !(sum / 2)) ^ i64::from(about_j[k][row]))).count_ones();
                }
            }
        }
        let outcome =
            format!("tags {used} on {messages} messages, bits read {read}, right {right}, of 52992");
        report(
            "J as the verifier, on polynomial 0",
            &outcome,
            "tags 0 on 0 messages, bits read 0, right 0, of 52992",
        );
    })
}

/// Party 0 lacks the sets of giver 1. The giver makes the set about party 2, then loses its disk and draws anew, and
/// the set and the new part reach party 0 at once.
fn late_set(base: &Group, trial: usize) -> Group {
    let mut group = base.again();
    let Ok(Reply::Given(set)) = ask(&mut group.makers[1], &Request::Tags { to: 0, about: 2 }) else {
        panic!("a set")
    };
    let (pairings, finals) = group.repair(1, Some([trial as u8; 32]));
    let delivery = Delivery { finals: finals.clone(), given: vec![set], last: true };
    let pairing = pairings[0].as_ref().expect("a pairing").encode();
    let reply = delivery_at_once(&mut group.makers[0], &delivery.encode(), &pairing);
    let Ok((_, Reply::Final { given, .. })) = Reply::decode_named(&reply) else { panic!("sets") };
    let given = [given, group.pair(2, &pairings[2]), group.pair(J, &pairings[J])].concat();
    group.deliver(1, finals.clone(), given);
    let Ok(Reply::Given(set)) = ask(&mut group.makers[1], &Request::Tags { to: 0, about: 2 }) else {
        panic!("a set")
    };
    group.deliver(0, finals, vec![set]);
    group
}

#[test]
#[ignore = "its variant runs it"]
fn a_delivery_and_a_part_together() {
    roomy(|| {
        let mut base = Group::generate("attacks-stateless/pairs");
        let judge = Judge::of(&base);
        let (pairings, finals) = base.repair(0, None);
        let given = [1, 2, J].map(|p| base.pair(p, &pairings[p])).concat();
        base.deliver(0, finals, given.into_iter().filter(|g| g.from != 1).collect());
        let wrong = each(100, |trial| judge.false_set(&late_set(&base, trial), 2, 1));
        let count = wrong.iter().filter(|&&w| w).count();
        report(
            "100 trials of one loss of the giver",
            &format!("false sets stored {count} of 100"),
            "false sets stored 0 of 100",
        );
        let mut group = late_set(&base, wrong.iter().position(|&w| w).unwrap_or(0));
        let all = "signed 8 of 8, refusals []";
        report("the honest triple, giver 1 deals, party 0 is E1", &signs(&mut group, [1, 0, 2]), all);
    })
}
