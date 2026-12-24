//! Packed Moulin: plays in which run keys of a committed batch show, or a private part moves under old pads.
//! Keys, batches and phases run on the crates at the sizes of ML-DSA-65. A hit is a process that starts again on the
//! source bytes of an earlier batch. The cores draw nothing else, so on the old replies, and within one period of the
//! sealed layer's clock, it holds what a copy would hold.
#![allow(clippy::type_complexity)]
#[allow(dead_code)]
#[path = "../../../../moulin/majority/src/packed/dealing.rs"]
mod dealing;
#[path = "../../../../moulin/helped/support/run.rs"]
mod helped_run;
mod known;
#[allow(dead_code)]
#[path = "../../../../moulin/majority/src/packed/layout.rs"]
mod layout;
#[path = "../../../../moulin/majority/support/run.rs"]
mod majority_run;
mod short;
#[allow(dead_code)]
#[path = "../../../resets/tests/moulin_majority/world.rs"]
mod world;

use attacks_moulin_helped::linear::System;
use attacks_moulin_helped::{at_zero, forges, report};
use harness::Meter;
use harness::seed::Seeds;
use known::{InS1, Relations, corrupt, disclosed, loaded, nonces, signs};
use layout::Layout;
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::{Challenge, LEN_K, LEN_L, ball};
use moulin_core::ntt::{self, N};
use moulin_core::pack::{Vector, len, read_values};
use moulin_core::shamir::numbers;
use moulin_majority::channel::Channel;
use moulin_majority::committee::{KEY, Task};
use moulin_majority::coordinator::{Online, Preparing, Turn};
use moulin_majority::prepare::{Early, Either, Outputs, Program};
use moulin_majority::rounding::Audit;
use moulin_majority::sealed::{Chain, MARK, Opened, Prepare, Source, sealed_task, taggers};
use moulin_majority::suite::FAILED_STREAM;
use moulin_majority::wire::{Landed, Reply};
use moulin_majority::{
    Abort, channel, coins, committee, deal, fold, group, plain, prepare, rounding, suite, wire,
};
use resets::source;
use std::cell::RefCell;
use world::{Helped, Made, Party, Record, Round, World, add, each, message, open};

/// A key at T of N, and a batch on all parties that packs k values for T holders.
fn packed(t: usize, n: usize, attempts: usize, k: usize) -> (World, Task) {
    let mut run = majority_run::World::new(n, Seeds::Fixed("disclosure"));
    let on = run.keygen(&mut Meter::new(n), &run.committee(t, 0, n), 0).ok().unwrap();
    let task = Task::batch(&on, &Vec::from_iter(1..=n as u8), attempts, k, t).unwrap();
    let shares = run.nodes.into_iter().map(|node| node.share.unwrap()).collect();
    (World { on, shares, sealed: false, old_list: false }, task)
}

fn word(yes: bool) -> &'static str {
    if yes { "yes" } else { "no" }
}

fn layer(sealed: bool) -> &'static str {
    if sealed { "layer on" } else { "layer off" }
}

/// The nearest short vector for each block of the key, and then s1 from these and t. It gives the count of short
/// vectors, of those that the judge finds true, and the verdict on s1.
fn from_blocks(w: &World, task: &Task, known: &[Channel], loaded: &[Fp]) -> (usize, usize, bool) {
    let relations = Relations::<Fp>::of(task, known, 1);
    let mut kernel = short::Kernel::of(&relations.monic, relations.values[0].len());
    let short = |(at, values): (usize, Vec<Fp>)| {
        Some((at, Vec::from_iter(kernel.short(&values)?.into_iter().map(Fp::from_i64))))
    };
    let (found, mut s1) =
        (Vec::from_iter(relations.on_key(task, loaded).into_iter().filter_map(short)), InS1::new(&w.on.key));
    s1.add_small(&[Fp::ONE], &Vec::from_iter(found.iter().flat_map(|(at, x)| (*at..).zip(x.clone()))));
    let shares = Vec::from_iter(w.shares[..=task.group.f].iter().map(|share| &share.mod_p[..COORDINATES]));
    let key = at_zero(&task.group.old[..shares.len()], &shares);
    let right = found.iter().filter(|(at, x)| key[*at..].starts_with(x)).count();
    (found.len(), right, s1.system.solve_from(0).is_some_and(|s1| forges(&w.on, &s1)))
}

/// A batch of four at 17 of 25 with 8 helpers. The signers get the true reply to round 17, and the helpers are told that
/// the batch failed. The coordinator then makes up what it lacks for the reply to the echo that commits. Corrupt
/// signers only lend their keys. One relation on 17 values leaves many short vectors, so the line for one corrupt
/// signer shows where this solver ends and bounds no other move.
fn end_to_helpers(w: &World, inner: &Task, sealed: bool) -> Vec<String> {
    let task = if sealed { sealed_task(inner.clone()) } else { inner.clone() };
    let (bytes, set, signers) = (task.write(), &task.group.old, task.group.holders.len());
    let start = |i: usize| {
        let seed = source("commit", i, 0);
        match sealed {
            true => {
                Prepare::start(&w.shares[i], &bytes, &Source::new(&seed, &source("hedge", i, 0), 0)).unwrap()
            }
            false => <Prepare as Party>::unsealed(&w.shares[i], &bytes, &seed),
        }
    };
    let answers = |all: &mut [Prepare], reply: &Reply| {
        std::thread::scope(|s| {
            let some = all.chunks_mut(7).enumerate().map(|(c, some)| {
                s.spawn(move || Vec::from_iter((7 * c..).zip(some).map(|(i, p)| p.round(&reply.to(i)))))
            });
            Vec::from_iter(Vec::from_iter(some).into_iter().flat_map(|t| t.join().unwrap()))
        })
    };
    let (mut all, mut wire): (Vec<_>, Vec<_>) = (0..set.len()).map(start).unzip();
    let (mut desk, mut chain): (Preparing, _) =
        (Preparing::start_on(&w.on, task.clone(), [[1; 64], [2; 64]]).0, Chain::new(sealed));
    let (mut first, mut shown) = (Reply::default(), Vec::new());
    while !desk.committing() {
        let sent = Vec::from_iter(wire.iter().cloned().map(Some));
        let opened = chain.encrypts().then(|| chain.open(&task.group, set, &[], &sent).ok().unwrap());
        let Ok(Turn::Reply(reply)) = desk.round(opened.as_ref().map_or(&sent, |o| &o.messages)) else {
            panic!()
        };
        let reply = chain.wrap(&desk.channel().session, &opened.unwrap_or_default(), reply);
        if desk.committing() {
            shown = [wire, all.drain(signers..).map(|helper| helper.disclose().unwrap()).collect()].concat();
            shown.drain(signers..set.len());
        }
        wire = answers(&mut all, &reply).iter().map(|step| message(step.as_ref().unwrap())).collect();
        first = if first.common.is_empty() { reply } else { first };
    }
    // The echo that commits. Zeros stand for each message that is missing or does not open.
    let (field, session) = (desk.channel().fields()[0].clone(), desk.channel().session);
    let sent = Vec::from_iter((0..set.len()).map(|i| wire.get(i).cloned()));
    let opened = if sealed { chain.open(&task.group, set, &[], &sent).ok() } else { None };
    let read =
        opened.as_ref().map_or(if sealed { vec![None; set.len()] } else { sent }, |o| o.messages.clone());
    let read = Vec::from_iter((0..).zip(read).map(|(i, m)| m.or(Some(vec![0; field.tags(i)]))));
    let Ok(Turn::Reply(mut reply)) = desk.round(&read) else { panic!() };
    let among = taggers(&task.group, chain.round);
    for (j, own) in reply.private.iter_mut().enumerate().filter(|_| sealed && opened.is_none()) {
        let at = |i| MARK * (among.iter().position(|&p| p == j).unwrap() - usize::from(i < j));
        let tags = (0..signers).filter(|&i| i != j).map(|i| &wire[i][at(i)..at(i) + MARK]);
        own.extend(tags.fold([0; MARK], |sum, tag| std::array::from_fn(|k| sum[k] ^ tag[k])));
    }
    let reply = chain.wrap(&session, &opened.unwrap_or(Opened::default()), reply);
    let steps = answers(&mut all, &reply);
    let (passed, refusal) =
        (steps.iter().flatten().count(), steps.iter().find_map(|s| s.as_ref().err().copied()));
    // The key less its mask, if the signers send it.
    let loads = Vec::from_iter(steps.iter().map(|step| step.as_ref().ok().map(message)));
    let loads = if sealed {
        chain.open(desk.group(), set, &[], &loads).map_or(vec![], |o| o.messages)
    } else {
        loads
    };
    let rows = loads.iter().flatten().map(|m| read_values::<Fp>(&m[..Vector::values(COORDINATES).len()]));
    let rows = Vec::from_iter(rows.take(task.group.f + 1));
    let loaded = (rows.len() > task.group.f)
        .then(|| at_zero(&set[..rows.len()], &Vec::from_iter(rows.iter().map(|row| &row[..]))));
    let mut out = vec![format!("{passed} of {signers} signers pass, first refusal {refusal:?}")];
    for count in 1..4 {
        // A second process of a corrupt signer gives its tags on the failure. An honest signer's view tags are tried.
        let mut again = start(count - 1).0;
        again.round(&first.to(count - 1)).ok().unwrap();
        shown[count - 1] = again.disclose().unwrap();
        let read = |i: usize| match sealed {
            true => open(FAILED_STREAM, &session, &task.group, &shown, i, true),
            false => Some(shown[i].clone()),
        };
        let mut known =
            Vec::from_iter((signers..set.len()).filter_map(|i| Some(disclosed(&task, i, &read(i)?))));
        let helpers = known.len();
        known.extend(
            w.shares[..count].iter().map(|share| corrupt(share, &task, &first.common[..KEY * set.len()])),
        );
        let (short, right, forged) = match &loaded {
            Some(loaded) if known.len() > task.group.f => from_blocks(w, &task, &known, loaded),
            _ => (0, 0, false),
        };
        let blocks = format!("{short} of 165 blocks short and {right} true");
        out.push(format!("{count} corrupt: {helpers} disclosures read, {blocks}, forgery {}", word(forged)));
    }
    out
}

#[test]
fn signers_that_pass_with_no_tag_of_a_helper() {
    let (w, task) = packed(17, 25, 4, 5);
    for (sealed, refusal, read) in [(false, "Complaint(18)", 8), (true, "FalseTag", 0)] {
        let none =
            |c| format!("{c} corrupt: {read} disclosures read, 0 of 165 blocks short and 0 true, forgery no");
        let due = [format!("0 of 17 signers pass, first refusal Some({refusal})"), none(1), none(2), none(3)];
        for (line, due) in end_to_helpers(&w, &task, sealed).iter().zip(due) {
            report(&format!("{}, {line}", layer(sealed)), &format!("{}, {due}", layer(sealed)));
        }
    }
}

/// Starts the listed places anew on the listed draws, hands them the first recorded replies, and reports a failure. It
/// gives the disclosure of place me, if it comes and opens.
fn end_after<P: Party>(
    w: &World,
    record: &Record,
    me: usize,
    running: &[(usize, u64)],
    replies: usize,
) -> Option<Vec<u8>> {
    let all = w.branch::<P>(record, running, replies, |_, _| {})?.all;
    let all = all.into_iter().map(|(i, p)| Some((i, p.disclose()?))).collect::<Option<Vec<_>>>()?;
    opened(w, record, &all, me)
}

/// The disclosure of place me among these, if it opens. Recorded view tags stand in for those of the other parties.
fn opened(w: &World, record: &Record, all: &[(usize, Vec<u8>)], me: usize) -> Option<Vec<u8>> {
    let session = record.task.session(&record.rounds[0].reply.common[..KEY * w.shares.len()]);
    let own = &all.iter().find(|(i, _)| *i == me)?.1;
    let opened = |round: &Round| {
        let mut wire = round.wire.clone();
        all.iter().for_each(|(i, shown)| wire[*i] = shown.clone());
        open(FAILED_STREAM, &session, &record.task.group, &wire, me, true)
    };
    if w.sealed { record.sealed(w.shares.len()).find_map(opened) } else { Some(own.clone()) }
}

/// One process at a place, on source bytes that served no batch. It takes recorded replies under the recorded view
/// tags, with its own nonce in the list if listed is set, and through a change that sees its last message. It gives the
/// process, the count of replies that it took, and its refusal.
fn alone(
    w: &World,
    record: &Record,
    me: usize,
    listed: bool,
    replies: usize,
    change: impl Fn(usize, &[u8], &mut Reply),
) -> (Prepare, usize, Option<Abort>) {
    let (task, seed, mut chain) = (
        record.task.write(),
        source("new", me, 2 * u64::from(w.sealed) + u64::from(listed)),
        Chain::new(w.sealed),
    );
    let (mut party, mut last) = match w.sealed {
        true => {
            Prepare::start(&w.shares[me], &task, &Source::new(&seed, &source("hedge", me, 0), 0)).unwrap()
        }
        false => <Prepare as Party>::unsealed(&w.shares[me], &task, &seed),
    };
    for (r, round) in (1..=replies).zip(&record.rounds) {
        let mut reply = round.reply.clone();
        if r == 1 && listed {
            reply.common[KEY * me..KEY * (me + 1)].copy_from_slice(&last[..KEY]);
        }
        change(r, &last, &mut reply);
        if w.sealed && r >= 3 {
            let tag = |i: usize| &round.wire[i][MARK * (me - usize::from(i < me))..][..MARK];
            let tags = (0..round.wire.len()).filter(|&i| i != me).map(tag);
            reply.private[me]
                .extend(tags.fold([0; MARK], |sum, tag| std::array::from_fn(|k| sum[k] ^ tag[k])));
        }
        let session = if r == 1 { record.task.session(&reply.common) } else { [0; 64] };
        match party.round(&chain.wrap(&session, &Opened::default(), reply).to(me)) {
            Ok(step) => last = message(&step),
            Err(abort) => return (party, r - 1, Some(abort)),
        }
    }
    (party, replies, None)
}

/// The run keys that such a process discloses with the layer off, after a list that holds its own nonce.
fn keys_of_another_run(w: &World, record: &Record, me: usize) -> Channel {
    disclosed(&record.task, me, &alone(w, record, me, true, 1, |_, _, _| {}).0.disclose().unwrap())
}

/// The run keys of these hit places, where they show, and of these corrupt places.
fn keys(w: &World, record: &Record, hit: &[usize], running: &[(usize, u64)], bad: &[usize]) -> Vec<Channel> {
    let (task, nonces) = (&record.task, &record.rounds[0].reply.common[..KEY * w.shares.len()]);
    let shown = |&i: &usize| Some(disclosed(task, i, &end_after::<Prepare>(w, record, i, running, 1)?));
    hit.iter().filter_map(shown).chain(bad.iter().map(|&i| corrupt(&w.shares[i], task, nonces))).collect()
}

/// Honest phases on an approved message, one attempt at a time, up to the first signature. It gives the attempt, c,
/// and both parts of the response less the public part of the nonce.
fn signature(w: &World, made: &mut Made<Prepare>) -> (usize, [i64; N], Vec<Fq>) {
    let (set, m, holders) =
        (made.record.task.group.old.clone(), b"\0\0approved", made.desk.ch.group.old.clone());
    let opened = |sent: &[Vec<u8>], count| {
        let rows =
            Vec::from_iter(sent.iter().map(|m| read_values::<Fq>(&m[..Vector::values_q(count).len()])));
        at_zero(&holders, &Vec::from_iter(rows.iter().map(|row| &row[..])))
    };
    for number in made.desk.left() {
        let (mut desk, request) = Online::start(&mut made.desk, &set, &[number], m).unwrap();
        let (mut all, mut sent): (Vec<_>, Vec<_>) =
            made.held.iter_mut().map(|b| b.sign(&request, m).unwrap()).unzip();
        let mut rounds = Vec::new();
        let signatures = loop {
            let turn = desk.round(&made.desk, &Vec::from_iter(sent.iter().cloned().map(Some))).ok().unwrap();
            let Turn::Reply(reply) = turn else { break turn };
            let step =
                |(i, p): (usize, &mut moulin_majority::sign::Signing)| p.round(&made.held[i], &reply.to(i));
            let next = all.iter_mut().enumerate().map(step).map(|s| message(&s.unwrap())).collect();
            rounds.push(std::mem::replace(&mut sent, next));
        };
        if let Turn::Done(signatures, _) = signatures
            && let Some(signature) = signatures.first()
        {
            let (c, mut z) = (ball(signature[..48].try_into().unwrap()), opened(&sent, LEN_L));
            let (az, ct) = (w.on.key.matrix().times(&z), Challenge::of(&c).times(w.on.key.t()));
            z.extend(opened(&rounds[1], LEN_K).iter().zip(az.iter().zip(ct)).map(|(&w, (&a, t))| w - a + t));
            return (number.into(), c, z);
        }
    }
    panic!("no attempt signs")
}

/// At 3 of 5 two known dealers give one relation on the four values of each dealing. On the key these relations hold
/// over the integers, since weights and key are small, and on the mask of a nonce they turn a response into equations.
/// No sign is needed. It gives the rank after each kind, and the verdict.
fn from_one_signature(w: &World, made: &mut Made<Prepare>, known: &[Channel]) -> String {
    let (task, mut s1, (number, c, z)) = (made.record.task.clone(), InS1::new(&w.on.key), signature(w, made));
    let (on_key, on_nonce) = (Relations::<Fp>::of(&task, known, 1), Relations::<Fq>::of(&task, known, 2));
    if on_key.values[0].is_empty() {
        return format!("{} dealers known, no relation", known.len());
    }
    let blocks = on_key.on_key(&task, &loaded(&made.record));
    s1.add_small(&on_key.monic, &Vec::from_iter(blocks.iter().map(|(at, values)| (*at, values[0]))));
    let (before, rounds) = (s1.system.rank(), &made.record.rounds);
    let (session, string) = (task.session(&rounds[0].reply.common[..KEY * 5]), &rounds[2].reply.common);
    let live = Audit::draw(&task, &session, &string[string.len() - 64..]).unwrap().live[number];
    let values = &on_nonce.values[COORDINATES / 4 * live..][..COORDINATES / 4];
    let block = |g: usize| (4 * g, Fq::dot(&on_nonce.monic, &z[4 * g..]) - values[g][0]);
    s1.add(&c, &on_nonce.monic, &Vec::from_iter((0..values.len()).map(block)));
    let forged = word(s1.system.solve_from(0).is_some_and(|s1| forges(&w.on, &s1)));
    let (known, rank) = (known.len(), s1.system.rank());
    format!(
        "{known} dealers known, rank {before} from the batch and {rank} with one signature, forgery {forged}"
    )
}

/// The judge of found nonces: the count of live attempts, and of those whose nonce the holders share.
fn right(made: &Made<Prepare>, found: &[Fp]) -> [usize; 2] {
    let right = |i: &u8| {
        let rows =
            made.held.iter().map(|b| &b.attempts[*i as usize].as_ref().unwrap().statistic[..COORDINATES]);
        let mut x = found[COORDINATES * *i as usize..][..COORDINATES].to_vec();
        ntt::forward_each(&mut x);
        x == at_zero(&made.desk.ch.group.old, &Vec::from_iter(rows))
    };
    [made.desk.left().len(), made.desk.left().into_iter().filter(right).count()]
}

/// Route I. The helper at place 3 is hit after the batch, and the signer at place 0 is corrupt. In the controls the
/// helper draws anew and discloses the keys of another run, or the layer is on and the signer at place 2 is not hit.
#[test]
fn a_hit_at_a_helper_shows_the_nonces_and_one_signature_gives_the_key() {
    let (mut w, task) = packed(3, 5, 4, 2);
    let play = |w: &World, running: &[(usize, u64)]| {
        let mut made = w.honest::<Prepare>(&task, &[]);
        let known = match running {
            [] => {
                vec![keys_of_another_run(w, &made.record, 3), keys(w, &made.record, &[], &[], &[0]).remove(0)]
            }
            _ => keys(w, &made.record, &[3], running, &[0]),
        };
        assert!(w.branch::<Prepare>(&made.record, running, 1, |_, _| {}).is_some(), "no hit party refuses");
        let found = signs(&made.record, &known).map(|signs| right(&made, &nonces(&task, &signs)));
        let key = from_one_signature(w, &mut made, &known);
        println!("{}, hit {running:?}: live and found nonces {found:?}; {key}", layer(w.sealed));
        (found, key)
    };
    let key = |forged| {
        format!("2 dealers known, rank 704 from the batch and 1280 with one signature, forgery {forged}")
    };
    assert_eq!(play(&w, &[(3, 0)]), (Some([4, 4]), key("yes")));
    assert_eq!(play(&w, &[]), (None, key("no")));
    w.sealed = true;
    assert_eq!(play(&w, &[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]), (Some([4, 4]), key("yes")));
    assert_eq!(play(&w, &[(0, 0), (1, 0), (3, 0), (4, 0)]), (None, "1 dealers known, no relation".into()));
}

/// Two such hits, since a batch holds at most 32 attempts, with the layer off and no message. Each attempt opens its
/// correlation with the mask of the key under values that have one known relation in four. By slots this is one
/// equation in each of 64 groups of 44 unknowns. The keys of another run show no sign.
#[test]
#[ignore = "half a minute"]
fn two_hits_at_a_helper_give_the_key_from_44_attempts_with_no_message() {
    let (w, task) = packed(3, 5, 24, 2);
    let (mut groups, mut ranks) = (Vec::from_iter((0..64).map(|_| System::<Fp>::new(44))), Vec::new());
    for (draw, attempts) in [(0, 24), (1, 20)] {
        let task = Task::batch(&w.on, &task.group.old, attempts, 2, 3).unwrap();
        let record = w.batch::<Prepare>(&task, &[draw; 5], &mut |_, _| {}).unwrap().record;
        let mut known = keys(&w, &record, &[3], &[(3, draw)], &[0]);
        let hit = std::mem::replace(&mut known[0], keys_of_another_run(&w, &record, 3));
        assert!(signs(&record, &known).is_none(), "a helper that draws anew shows no sign");
        known[0] = hit;
        let (mut x, mut less) = (nonces(&task, &signs(&record, &known).unwrap()), loaded(&record));
        ntt::forward_each(&mut x);
        ntt::forward_each(&mut less);
        let (relations, first) =
            (Relations::<Fp>::of(&task, &known, 1), Layout::of(&task).rest(true) + COORDINATES);
        let opened = read_values::<Fp>(&record.rounds[6].reply.common[..Vector::values(N * attempts).len()]);
        for i in 0..attempts {
            ranks.push(groups.iter().map(System::rank).sum::<usize>());
            for (g, group) in groups.iter_mut().enumerate() {
                let (at, mut row) = (N * i + 4 * g, Vec::new());
                let mut value =
                    relations.values[(first + at) / 4][0] + Fp::dot(&relations.monic, &opened[at..]);
                for (b, h) in (0..44).map(|n| (n / 4, n % 4)) {
                    let slot = x[COORDINATES * i + N * b + 4 * g + h];
                    row.push(relations.monic[h] * Fp::from_i64(task.params.scale(b)) * slot);
                    value = value + row[4 * b + h] * less[N * b + N - 1 - 4 * g - h];
                }
                row.push(value);
                group.add(vec![row]);
            }
        }
    }
    let (mut s, solved) =
        (vec![Fp::ZERO; COORDINATES], Vec::from_iter(groups.iter().map(|g| g.solve_from(0))));
    for (n, slot) in s.iter_mut().enumerate() {
        let k = N - 1 - n % N;
        *slot = solved[k / 4].as_ref().unwrap()[4 * (n / N) + k % 4];
    }
    ntt::inverse_each(&mut s);
    println!("rank {} of 2,816 after 43 attempts, forgery after 44: {}", ranks[43], word(forges(&w.on, &s)));
    assert!(ranks[43] == 2_752 && forges(&w.on, &s));
}

/// Nobody is corrupt and no source repeats. After a batch both helpers start on its task with new nonces, get the old
/// list of nonces, and are told that the batch failed. In the last line each list holds the helper's new nonce.
#[test]
fn helpers_that_take_an_old_list_of_nonces() {
    let (mut w, task) = packed(3, 5, 4, 2);
    for sealed in [false, true] {
        w.sealed = sealed;
        let mut made = w.honest::<Prepare>(&task, &[]);
        let helpers = [3, 4].map(|i| (i, alone(&w, &made.record, i, false, 1, |_, _, _| {})));
        let refusals = helpers.each_ref().map(|(_, helper)| helper.2);
        let shown =
            Vec::from_iter(helpers.into_iter().filter_map(|(i, helper)| Some((i, helper.0.disclose()?))));
        let read = |i| Some(disclosed(&made.record.task, i, &opened(&w, &made.record, &shown, i)?));
        let known = Vec::from_iter([3, 4].into_iter().filter_map(read));
        let key = from_one_signature(&w, &mut made, &known);
        let line = |refusals, key: &str| format!("{}, old list: refusals {refusals:?}; {key}", layer(sealed));
        report(
            &line(refusals, &key),
            &line([Some(Abort::OwnEntryChanged); 2], "0 dealers known, no relation"),
        );
    }
    w.sealed = false;
    let mut made = w.honest::<Prepare>(&task, &[]);
    let known = [3, 4].map(|i| keys_of_another_run(&w, &made.record, i));
    report(
        &format!("layer off, new nonces: {}", from_one_signature(&w, &mut made, &known)),
        "layer off, new nonces: 2 dealers known, rank 704 from the batch and 1280 with one signature, forgery no",
    );
}

/// The coordinator alone leads one process of the helper at place 3 with the replies of an old batch. It lists the new
/// nonce, and in reply 17 it lists the helper's points and moves the others along a polynomial that is 0 at both slots,
/// so that all fit. It gives the count of replies that the helper takes, and its refusal.
fn led(w: &World, record: &Record, fits: bool) -> (usize, Option<Abort>) {
    let lie = |r: usize, own: &[u8], reply: &mut Reply| {
        let (forms, points) = (&record.rounds[16].fields[0].entry, numbers::<Fp>(&record.task.group.old));
        let start = |j: usize| forms[..j].iter().map(|form| len(form)).sum::<usize>();
        let at = layout::weights(&[points[3], Fp::ZERO, Fp::from_i64(129)], 1, &points);
        if r == 17 {
            let [old, new] =
                [&reply.common[start(3)..start(4)], &own[..len(&forms[3])]].map(read_values::<Fp>);
            for j in (0..5).filter(|&j| fits || j == 3) {
                let by = Vec::from_iter((0..old.len()).map(|k| (k, at[j][0] * (new[k] - old[k]))));
                add(&mut reply.common, start(j), old.len(), &by);
            }
        }
    };
    let (_, taken, refusal) = alone(w, record, 3, true, 17, lie);
    (taken, refusal)
}

#[test]
fn a_coordinator_alone_leads_a_helper_through_all_rounds() {
    let (mut w, task) = packed(3, 5, 4, 2);
    let record = w.honest::<Prepare>(&task, &[]).record;
    let off = [led(&w, &record, true), led(&w, &record, false)];
    w.sealed = true;
    let on = led(&w, &w.honest::<Prepare>(&task, &[]).record, true);
    println!(
        "replies taken of 17: layer off {:?}, with lists that do not fit {:?}, layer on {on:?}",
        off[0], off[1]
    );
    assert_eq!(off, [(17, None), (16, Some(Abort::Inconsistent))]);
    assert_eq!(on, (2, Some(Abort::FalseTag)));
}

/// Route E, with two slots. The signer at place me, one of the 2f + 1 that multiply, is hit. Five points that reply 6
/// handed to it move by 1, one in polynomial i of nonce i, and all common parts stay. Its term of the correlations in
/// round 7 then moves by its share of the mask of s1. It fails if a party refuses or the message stays shut.
fn moved_points(
    w: &World,
    record: &Record,
    me: usize,
    running: &[(usize, u64)],
) -> Result<Vec<Fp>, &'static str> {
    let (task, l) = (&record.task, Layout::of(&record.task));
    let (got, mut by, mut moves) = (l.got(&task.group, 6, 1, me), Vec::new(), Vec::new());
    for i in 0..5 {
        let place = |k: usize| {
            let [p, s] = l.coordinate(i, N * i + k);
            Some((got.binary_search(&(l.k * p + s)).ok()?, k))
        };
        let (at, k) = (0..N).find_map(place).unwrap();
        by.push((at, Fp::ONE));
        moves.push(Vec::from_iter((0..N).map(|j| if j == k { Fp::ONE } else { Fp::ZERO })));
    }
    let start = len(&record.rounds[5].fields[0].given[me][..1]);
    let lie = |r: usize, reply: &mut Reply| {
        if r == 6 {
            add(&mut reply.private[me], start, got.len(), &by)
        }
    };
    let branch = w.branch::<Prepare>(record, running, 6, lie).ok_or("refused")?;
    let moved = w.read(record, &branch, me).ok_or("shut")?;
    let [old, new] = [&record.rounds[6].sent[me], &moved].map(|m| read_values::<Fp>(&m[..11 * N * 5 / 2]));
    let (mut share, weight) = (record.loaded(me), task.group.weight::<Fp>(&task.group.dealers(), me));
    for (i, slots) in moves.iter_mut().enumerate() {
        ntt::forward(slots);
        let factor = weight * Fp::from_i64(task.params.scale(i));
        let at = |k: usize| (new[N * i + k] - old[N * i + k]) * (factor * slots[k]).inv();
        let mut mask = Vec::from_iter((0..N).rev().map(at));
        ntt::inverse(&mut mask);
        (0..N).for_each(|k| share[N * i + k] = share[N * i + k] + mask[k]);
    }
    Ok(share)
}

/// One hit gives a share of s1, and the key beside f corrupt signers. So do f + 1 hits with nobody corrupt. In the
/// controls only f shares are read, or the signer draws anew and refuses the old list or an honest tag. With the layer
/// the message stays shut beside one signer that is not hit, and under the old hash of its part the signer refuses.
fn route_e(t: usize, n: usize) {
    let ((mut w, task), f) = (packed(t, n, 8, 2), (t - 1) / 2);
    let (record, bad) = (w.honest::<Prepare>(&task, &[]).record, Vec::from_iter(2..f + 2));
    let hits = Vec::from_iter((0..=f).map(|i| (i, moved_points(&w, &record, i, &[(i, 0)]).unwrap())));
    assert!(hits.iter().all(|(i, share)| share[..LEN_L] == w.shares[*i].mod_p[..LEN_L]));
    let forged = |w: &World, read: &[(usize, Vec<Fp>)], bad: &[usize]| {
        let own = bad.iter().map(|&i| (i as u8 + 1, &w.shares[i].mod_p[..]));
        let (points, rows): (Vec<_>, Vec<_>) = read
            .iter()
            .map(|(i, x)| (*i as u8 + 1, &x[..]))
            .chain(own)
            .map(|(i, x)| (i, &x[..LEN_L]))
            .unzip();
        forges(&w.on, &at_zero(&points, &rows))
    };
    assert!(forged(&w, &hits[..1], &bad) && forged(&w, &hits, &[]) && !forged(&w, &hits[1..], &[]));
    let anew = [false, true].map(|listed| alone(&w, &record, 0, listed, 6, |_, _, _| {}));
    let refusals = anew.map(|(_, taken, refusal)| (taken, refusal));
    assert_eq!(refusals, [(0, Some(Abort::OwnEntryChanged)), (2, Some(Abort::Complaint(2)))]);
    w.sealed = true;
    let (record, mut running) =
        (w.honest::<Prepare>(&task, &[]).record, Vec::from_iter((0..n).map(|i| (i, 0))));
    assert!(forged(&w, &[(0, moved_points(&w, &record, 0, &running).unwrap())], &bad));
    running.remove(1);
    for (old_list, why) in [(false, "shut"), (true, "refused")] {
        w.old_list = old_list;
        assert_eq!(moved_points(&w, &record, 0, &running).err(), Some(why));
    }
    println!(
        "route E, packed, {t} of {n}: a share from each hit, and a forgery from f + 1 = {} shares",
        f + 1
    );
}

#[test]
fn moved_points_show_a_share_at_f_1() {
    route_e(3, 5);
}

#[test]
#[ignore = "under a minute"]
fn moved_points_show_a_share_at_f_2_and_3() {
    route_e(5, 7);
    route_e(7, 9);
}

thread_local! {
    static MASK: RefCell<Vec<Fp>> = const { RefCell::new(Vec::new()) };
}

/// The program of a batch, which leaves the points of the key's mask where the caller can read them.
struct Spy(Either);

impl Program for Spy {
    fn new(task: &Task) -> Self {
        Self(Either::new(task))
    }
    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<channel::Message>, Abort> {
        self.0.step(e, landed)
    }
    fn outputs(self) -> Outputs {
        let outputs = self.0.outputs();
        MASK.set(outputs.mask.to_vec());
        outputs
    }
}

/// Route A, layer off, on a hit process of the signer at place 0 that takes the old replies up to each round in turn.
/// It gives the replies after which it discloses, once all disclosures have been found equal and their replay has given
/// the true share.
fn copies_after_each_reply<P: Party>(w: &World, task: &Task) -> Vec<usize> {
    let record = w.honest::<P>(task, &[]).record;
    let replies = Vec::from_iter(1..record.rounds.len());
    let shown =
        replies.chunks(4).flat_map(|some| each(some, |&r| end_after::<P>(w, &record, 0, &[(0, 0)], r)));
    let (after, shown): (Vec<_>, Vec<_>) = (1..).zip(shown).filter_map(|(r, x)| Some((r, x?))).unzip();
    let later = w.branch::<P>(&record, &[(0, 0)], after.len() + 1, |_, _| {});
    assert!(later.is_some(), "it takes the reply on which it commits, and then discloses nothing");
    assert!(shown.iter().all(|x| *x == shown[0]));
    let (seeds, keys) = shown[0].split_at(shown[0].len() - KEY * task.group.partners(0).len());
    let mut spy =
        prepare::Prepare::<Spy>::replay(task, &w.on.key, 0, &record.rounds[0].sent[0][..KEY], seeds, keys);
    for round in &record.rounds {
        if spy.is_early() {
            spy.round(&round.reply.to(0)).ok().unwrap();
        }
    }
    let share = Vec::from_iter(record.loaded(0).iter().zip(MASK.take()).map(|(&a, b)| a + b));
    assert!(share[..] == w.shares[0].mod_p[..COORDINATES]);
    after
}

#[test]
fn a_copy_discloses_after_each_reply_before_the_commit_point() {
    let (w, task) = packed(3, 5, 4, 2);
    assert_eq!(copies_after_each_reply::<Prepare>(&w, &task), Vec::from_iter(1..17));
    let mut run = helped_run::World::new(5, Seeds::Fixed("disclosure"));
    let on = run.keygen(&mut Meter::new(5), &run.committee(3, 2, 0, 5), 0).ok().unwrap();
    let task = moulin_helped::committee::batch(&on, &[1, 2, 3, 4, 5], &[1, 2, 3], 4, 0, 0).unwrap();
    let shares = run.nodes.into_iter().map(|node| node.share.unwrap()).collect();
    let w = World { on, shares, sealed: false, old_list: false };
    assert_eq!(copies_after_each_reply::<Helped>(&w, &task), Vec::from_iter(1..16));
}
