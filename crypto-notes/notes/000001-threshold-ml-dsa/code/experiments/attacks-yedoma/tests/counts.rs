//! Plays on rules inside the crates. The tests expect the crates as built, and the folder variants holds the changes that
//! drop a rule, with the outcomes.
mod kit;
#[path = "runs/net.rs"]
mod net;
use harness::seed::Seeds;
use kit::common::keys::BUILD;
use kit::common::replay::{Record, minus, preimage, put, replay};
use kit::{begun, report, signs, stepped};
use mldsa::Set::MlDsa65;
use mldsa::ring;
use net::*;
use seed_engine::keys::Keys;
use seed_engine::program::members;
use seed_engine::sealed::{Process, load};
use seed_engine::setup::{self, Setup};
use seed_engine::{Abort, Set};
use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use yedoma::keygen::Host;
use yedoma::party::digests;
use yedoma::profile::Profile;
use yedoma::sealed::Seals;

/// Three holders with one process each, whose source gives the same bytes at each call, or at each second one. After a
/// batch has signed, the coordinator has all its items dropped and asks for salts until the bytes come again. The outcome: whether the old batch comes again,
/// signatures on the first message and on the second, and pairs that give the key; or the refusal of a salt.
fn repeating_source(p: &Profile, period: u8) -> Result<(bool, [usize; 3]), Abort> {
    let (mut net, order, bytes) = (Net::new(p, 11), order(p, 24, 10, |a| a), vec![[5; 64]; 3]);
    let mut all = net.start();
    net.batch_on(&mut all, &order, bytes.clone(), &[])?;
    let one = sign_each(&net, &mut all, (0b111, 0b11), b"one", &mut 0);
    let old = net.batches.remove(0).done.digest;
    let name = |i: usize| [&old[..8], &(i as u16).to_le_bytes()].concat();
    let names: Vec<u8> = (0..order.gate(order.gates)).flat_map(name).collect();
    for between in 1..period {
        all.iter_mut().try_for_each(|x| x.salt(&[5 + between; 64], &[]).map(drop))?;
    }
    net.batch_on(&mut all, &order, bytes, &names)?;
    let two = sign_each(&net, &mut all, (0b111, 0b11), b"two", &mut 0);
    let counts =
        [one.iter().flatten().count(), two.iter().flatten().count(), keys_from(net.group(), &one, &two)];
    Ok((net.batches[0].done.digest == old, counts))
}

#[test]
fn a_process_goes_back_to_a_closed_attempt() {
    let p = Profile::least(1);
    report("a constant source, plain form", repeating_source(&p, 1), Err(Abort::Used));
    report("a source of two values in turn, plain form", repeating_source(&p, 2), Ok((true, [4, 5, 4])));
    report(
        "a constant source, sealed form",
        repeating_source(&p.under(Seals::All), 1),
        Ok((false, [5, 6, 0])),
    );
}

/// A sealed set-up among three on fixed bytes, in these processes, which then read the stored keys.
fn set_up(p: &Profile, all: &mut [Process]) -> Result<Vec<Keys>, Abort> {
    let own: Vec<[u8; 64]> = (0..3).map(|j| Seeds::Run(12).get("kem", j, 0)).collect();
    let kems: Vec<_> = own.iter().map(setup::kem_key).collect();
    let terms = kit::terms_for(p, &kems);
    let (mut states, mut sent) = (Vec::new(), Vec::new());
    for (j, process) in all.iter_mut().enumerate() {
        let lasting = Seeds::Run(12).get("lasting", j, 0);
        let (state, salt) = Setup::sealed(&terms, j, &kems, &own[j], (&lasting, process), &[5; 64])?;
        states.push(state);
        sent.push(salt);
    }
    for round in 1..setup::ROUNDS {
        let replies = setup::relay(&terms, round, &sent)?;
        let next = states.into_iter().zip(&replies).map(|(x, r)| x.step(r));
        (states, sent) = next.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
    }
    let last = setup::relay(&terms, setup::ROUNDS, &sent)?;
    let ends = states.into_iter().zip(&last).zip(all);
    ends.map(|((x, r), process)| load(&x.finish(r)?.encode(), process)).collect()
}

/// Three processes run a sealed set-up and an honest key generation on a constant source. Then each reads its store again, or
/// runs a second set-up, and gets the old request and replies, but for a false rho. The outcome: whether t opens on
/// both matrices and gives the key, or the step that refused.
fn second_start(by_set_up: bool) -> Result<bool, (&'static str, Abort)> {
    let p = Profile::least(1).under(Seals::All);
    let mut all: Vec<_> = (0..3).map(|_| Process::new(&BUILD)).collect();
    let mut keys = set_up(&p, &mut all).unwrap();
    let (mut host, mut rec) = (Host::new(&p, &keys[0].terms, &keys[0].name).unwrap(), Record::default());
    let (mut parties, salts): (Vec<_>, Vec<_>) =
        keys.iter_mut().map(|k| begun(&p, k, &[5; 64]).unwrap()).unzip();
    rec.request = host.round(&salts).unwrap().remove(0);
    let mut next: Vec<_> =
        (0..3).map(|j| (parties[j].step(&keys[j], &rec.request).unwrap(), [0; 64])).collect();
    let g = loop {
        rec.views.push(next[0].1);
        rec.sent.push(next.into_iter().map(|x| x.0).collect());
        rec.replies.push(host.round(rec.sent.last().unwrap()).unwrap());
        let replies = rec.replies.last().unwrap();
        if rec.sent.len() == host.layout().0.rounds() + 2 {
            break parties.remove(0).finish(&replies[0]).unwrap().group().clone();
        }
        next = (0..3).map(|j| stepped(&mut parties[j], &keys[j], &replies[j]).unwrap()).collect();
    };
    let read = |(k, process): (&Keys, &mut Process)| load(&k.encode(), process);
    let again = if by_set_up { set_up(&p, &mut all) } else { keys.iter().zip(&mut all).map(read).collect() };
    let mut keys = again.map_err(|e| ("set-up", e))?;
    let mut parties: Vec<_> = keys.iter_mut().map(|k| begun(&p, k, &[5; 64]).unwrap().0).collect();
    for j in 0..3 {
        parties[j].step(&keys[j], &rec.request).map_err(|e| ("old request", e))?;
    }
    let ((plan, layout), rho) = (host.layout(), [9; 32]);
    let at = plan.place_of_public(layout.rho);
    let mut lie = |r: usize, x: &mut [Vec<u8>]| {
        if r == plan.round(at) {
            put(plan, x, at, &rho)
        }
    };
    let mut step = |j: usize, reply: &[u8]| stepped(&mut parties[j], &keys[j], reply);
    let relay = replay(plan, &rec, 0b111, plan.round(at) + 1, &mut step, &mut lie).unwrap().1.unwrap();
    let other: Vec<u32> = layout.t.iter().flat_map(|x| relay.public_residues(x.1).to_vec()).collect();
    let mut gap = mldsa::sample::expand_a(MlDsa65, &rho);
    (0..30).for_each(|i| ring::sub_assign(&mut gap.rows[i / 5][i % 5], &g.a.rows[i / 5][i % 5]));
    Ok(preimage(&gap, &minus(&other, g.t.as_flattened())).is_some_and(|s| signs(&g, &s)))
}

#[test]
fn a_second_reading_or_set_up_in_one_process() {
    report("a second reading", second_start(false), Err(("old request", Abort::Order)));
    report("a second set-up", second_start(true), Err(("old request", Abort::Order)));
}

/// The sealed form among three. Holder 0 is corrupt, holder 1 approves and is copied, and holder 2 is a good helper. For
/// each attempt the approvers get a request on a first message. The helper gets it too, or is asked for its tags alone,
/// by a message of kind 3. Then all run on a second message. The outcome: the senders of Top, a refusal of the helper on
/// the first message, and the bits of w_1 that showed ahead of the first signature or the first refusal.
type Shown = Result<usize, (usize, Abort)>;

fn tags(ahead: bool) -> (Vec<usize>, Option<Abort>, Shown) {
    let p = Profile::least(1).under(Seals::All);
    let mut net = Net::new(&p, 13);
    let mut all = net.start();
    net.batch(&mut all, &order(&p, 24, 10, |a| a));
    let (ready, gates, mut early, mut gate) = (net.ready(), net.gates(), Vec::new(), 0);
    for a in &ready {
        let mut run = Run::new(&net, &net.call(b"first", &[*a], gates[0]));
        run.to[2][0] = if ahead { 3 } else { yedoma::party::START };
        run.ask(&mut all, 0b111, None);
        run.answer(&mut truth);
        close(&mut all);
        early.push(run);
    }
    net.resume(&mut all, 0b11);
    let (senders, first) = (members(early[0].plan.places(1)[0].1), early[0].refused.first().map(|x| x.1));
    for (a, one) in ready.iter().zip(&early) {
        let two = Run::whole(&net, &mut all, &net.call(b"second", &[*a], gates[gate]));
        if let Some(x) = two.refused.first() {
            return (senders, first, Err(*x));
        }
        gate += two.spent as usize;
        if two.signature(b"second").is_some() {
            return (senders, first, Ok(same_top(one, &two)));
        }
    }
    panic!("no attempt signs")
}

#[test]
fn a_tag_before_the_start_of_a_run() {
    report("the helper is asked for tags alone", tags(true), (vec![0, 1, 2], Some(Abort::Malformed), Ok(0)));
    report("the helper gets the request", tags(false), (vec![0, 1, 2], None, Err((2, Abort::Used))));
}

/// A message to be approved and another message with one challenge on this w_1, and the count of messages that were
/// hashed. None after 2^19 messages.
fn search(g: &yedoma::key::Group, w1: &[mldsa::Poly; 6]) -> Option<([Vec<u8>; 2], usize)> {
    let name = |side: usize, i: usize| format!("{} {i}", ["approved", "never approved"][side]).into_bytes();
    let challenge = |m: &[u8]| {
        let c_tilde = mldsa::hash::commitment_hash(MlDsa65, &digests(g, b"", m).unwrap().0, w1);
        mldsa::sample::challenge(MlDsa65, &c_tilde)
    };
    let mut seen = [HashMap::new(), HashMap::new()];
    for n in 0..1 << 19 {
        let (side, c, mut h) = (n % 2, challenge(&name(n % 2, n / 2)), DefaultHasher::new());
        c.hash(&mut h);
        if let Some(&i) = seen[1 - side].get(&h.finish()) {
            let pair = if side == 0 { [name(0, n / 2), name(1, i)] } else { [name(0, i), name(1, n / 2)] };
            return (challenge(&pair[0]) == challenge(&pair[1])).then_some((pair, n + 1));
        }
        seen[side].insert(h.finish(), n / 2);
    }
    None
}

const NO_PAIR: &str = "no pair in 2^19 messages";

/// Among three, holder 0 is corrupt and holder 1 is copied, if resumed says so. These two get a request on each of 40
/// attempts and send Top.
/// For each attempt the coordinator then looks for a pair of messages, has the first one approved and signed, and turns
/// the response into a signature on the second. The outcome: pairs, hashed messages for a pair in the mean, signatures
/// on approved messages, and forgeries under the verifier of this build.
fn birthday(p: &Profile, resumed: Set) -> Result<[usize; 4], &'static str> {
    let mut net = Net::new(p, 14);
    let mut all = net.start();
    net.batch(&mut all, &order(p, 40, 20, |a| a));
    let (ready, gates, g, mut tops) = (net.ready(), net.gates(), net.group(), Vec::new());
    for a in &ready {
        let mut run = Run::new(&net, &net.call(b"first", &[*a], gates[0]));
        run.go(&mut all, 0b11, 1, None, &mut truth);
        close(&mut all);
        tops.push(run.script.tries[0].w1);
    }
    search(g, &tops[0]).ok_or(NO_PAIR)?;
    let mut thirds: Vec<_> = tops.chunks(14).collect();
    let pairs = each(&mut thirds, |_, some| some.iter().map(|w1| search(g, w1).unwrap()).collect::<Vec<_>>())
        .concat();
    net.resume(&mut all, resumed);
    let (mut out, mut gate) =
        ([pairs.len(), pairs.iter().map(|x| x.1).sum::<usize>() / pairs.len(), 0, 0], 0);
    for (a, (pair, _)) in ready.iter().zip(&pairs) {
        let run = Run::whole(&net, &mut all, &net.call(&pair[0], &[*a], gates[gate]));
        gate += run.spent as usize;
        for side in 0..2 {
            let good = |sig: Vec<u8>| mldsa::verify(MlDsa65, &g.pk, b"", &pair[side], &sig);
            out[2 + side] += run.assembled(&pair[side]).is_some_and(good) as usize;
        }
    }
    Ok(out)
}

#[test]
fn a_birthday_search_on_an_early_top() {
    let p = Profile::least(1);
    report("Top from the approvers", birthday(&p, 0b11), Err(NO_PAIR));
    report("control, no copy", birthday(&p, 0b1), Err(NO_PAIR));
    report(
        "control, all send Top, so its sum lacks a term",
        birthday(&Profile { approvers: 3, ..p }, 0b11),
        Err(NO_PAIR),
    );
}

/// The rule behind these counts. Two lists of n / 2 values among N meet after n = sqrt(pi N) values in the mean, and a
/// signature takes 5.14 attempts (proofs/yedoma.md).
#[test]
fn the_rule_of_the_search() {
    let mean = |bits: f64| (std::f64::consts::PI.log2() + bits) / 2.0;
    let full = 49.0 + (0..49).map(|i| ((256 - i) as f64 / (49 - i) as f64).log2()).sum::<f64>();
    report(
        "messages for a pair at 24 and 32 bits",
        [24.0, 32.0].map(|b| mean(b).exp2() as usize),
        [7259, 116159],
    );
    let tenths = [full, mean(full), mean(full) + 5.14f64.log2()].map(|x| (10.0 * x).round() as usize);
    report(
        "in tenths of a bit: challenges, messages for a pair and for a forgery",
        tenths,
        [2253, 1135, 1159],
    );
}
