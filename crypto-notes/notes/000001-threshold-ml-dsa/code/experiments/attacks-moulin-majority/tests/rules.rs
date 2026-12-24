//! Moves against rules of the crate. Most fail as the crate is built, and variants/ holds the change that drops the
//! rule. Four need no change: a record that its host writes again, a second opening, signing on few approvals, and a
//! finding from another committee.
#![allow(clippy::type_complexity)]
use attacks_moulin_majority::algebra::{add, minus, plus, put, solve, through, under_difference, values};
use attacks_moulin_majority::desk::{
    At, End, Ran, Round, Session, close, follow, keyed, open, phase, run, wrap,
};
use attacks_moulin_majority::world::{Process, Truth, World, forges, life};
use attacks_moulin_majority::{framed, play};
use harness::stock;
use mldsa::Set;
use mldsa::ring::from_signed;
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, P, Scalar};
use moulin_core::fips::{LEN_K, LEN_L, Matrix, PublicKey, SIGNATURE_BYTES, ball, ctilde, inverse_ntt, ntt};
use moulin_core::hash::g;
use moulin_core::pack::{Vector, len, write_values};
use moulin_core::pick::Pick;
use moulin_core::secret::Secret;
use moulin_core::shamir::symbols;
use moulin_majority::channel::{Channel, empty, entry, single};
use moulin_majority::committee::{Committee, KEM_KEY, KEY, SHARE, Shared, Task, counted};
use moulin_majority::coordinator::{Failure, Online, Turn};
use moulin_majority::deal::Deal;
use moulin_majority::extension::Ext;
use moulin_majority::group::{span, without};
use moulin_majority::key_file;
use moulin_majority::open::{gathered, list, spread, symbol_form};
use moulin_majority::sealed::MARK;
use moulin_majority::select::{Findings, Selector};
use moulin_majority::sign::{Attempt, challenge, image, response, statistic};
use moulin_majority::suite::{DEAL, FAILED_STREAM, POINT, RESHARE_D, RESHARE_DQ, VIEW_STREAM};
use moulin_majority::wire::{Cut, Field, Reply, TAG, reply};
use std::collections::HashMap;

const FORMS: [(bool, &str); 2] = [(false, "no layer"), (true, "sealed")];

fn gain(forged: bool) -> &'static str {
    if forged { "a forgery" } else { "no forgery" }
}

/// An entry with the tags of a corrupt party to the receivers of the field.
fn tagged(ch: &Channel, field: &Field, entry: &[u8]) -> Vec<u8> {
    let tags = field.to[ch.me].iter().flat_map(|&j| ch.tag(&field.name, ch.me, j, entry));
    entry.iter().copied().chain(tags).collect()
}

/// Moves the pieces of a long opening for place j onto a polynomial through the honest points and this value at 0. The
/// adversary tags the pieces of corrupt senders, and a piece from j itself, if the round has one, under a key of zeros.
fn steer<F: Scalar>(round: &Round, corrupt: &[Channel], j: usize, vector: &[F], own: &mut [u8]) {
    let (group, field) = (&round.group, &round.fields[0]);
    let (due, from) = (symbols(vector, &[group.point(j)], group.f), field.sources(j));
    let bytes = Vector::of::<F>(due.len()).len();
    let free = |i: usize| i == j || corrupt.iter().any(|ch| ch.me == i);
    let (mut points, mut rows) = (vec![0], vec![due.to_vec()]);
    for (s, &i) in from.iter().enumerate().filter(|&(_, &i)| !free(i)) {
        points.push(group.point(i));
        rows.push(values(own, (bytes + TAG) * s, due.len()));
    }
    let mut alone = Channel::new(group.clone(), j, Secret::new(vec![0; KEY * group.size()]));
    alone.view = round.view;
    for (s, &i) in from.iter().enumerate().filter(|&(_, &i)| free(i)) {
        let row = write_values(&through(&points, &rows, group.point(i).into()));
        let tag = corrupt.iter().find(|ch| ch.me == i).unwrap_or(&alone).tag(&field.name, i, j, &row);
        own[(bytes + TAG) * s..][..bytes + TAG].copy_from_slice(&[&row[..], &tag].concat());
    }
}

/// The seed of A from its ten opened values, as key generation forms it.
fn rho(values: &[Fp]) -> [u8; 32] {
    let mut bytes = [0u8; 32];
    for value in values.iter().rev() {
        let mut carry = value.value() as u128;
        for byte in &mut bytes {
            carry += *byte as u128 * P as u128;
            (*byte, carry) = (carry as u8, carry >> 8);
        }
    }
    bytes
}

/// A short vector that the adversary draws.
fn short(count: usize) -> Vec<Fq> {
    let mut stream = g("own key", &[]);
    (0..count).map(|_| Fq::from_i64(stream.draw::<1>(9, 4) as i64 - 4)).collect()
}

/// Key generation in which the coordinator and the last f parties open A s' for a key s' of their own.
fn planted_key(t: usize, n: usize, sealed: bool) -> String {
    let (w, f, own) = (World::new("own point", n, sealed), (t - 1) / 2, short(COORDINATES));
    (n - f..n).for_each(|c| w.corrupt(c));
    let session = Session::keygen(&w, &w.committee(t, 0..n), 0);
    let one = |draw| {
        let mut planted: Vec<Fp> = Vec::new();
        run(&w, &session, &vec![draw; n], &mut |record, at| {
            let (r, round) = (record.rounds.len(), record.rounds.last().unwrap());
            let corrupt = || Vec::from_iter((n - f..n).map(|c| record.channel(&w, c, draw)));
            match at {
                At::Reply(reply) if r == 26 => {
                    let listed =
                        Vec::from_iter((0..n).map(|i| values(&record.rounds[24].entry(0, i), 0, 10)));
                    let a = Matrix::expand(&rho(&through(&round.group.old, &listed, 0)));
                    let t = plus(&a.times(&own[..LEN_L]), &own[LEN_L..]);
                    planted = t.iter().map(|x| Fp::from_i64(x.value().into())).collect();
                    (0..n - f).for_each(|j| steer(round, &corrupt(), j, &planted, &mut reply.private[j]));
                }
                At::Sent(sent) if r == 27 => {
                    for ch in corrupt() {
                        let mut entry = round.entry(0, ch.me);
                        put(&mut entry, 0, &symbols(&planted, &[round.group.point(ch.me)], f));
                        sent[ch.me] = tagged(&ch, &round.fields[0], &entry);
                    }
                }
                At::Answers(answers, view) if r == 27 => {
                    for mut ch in corrupt() {
                        ch.view = *view;
                        let stored = tagged(&ch, &Field::echo(&ch.group, b"stored", &[]), &[]);
                        answers[ch.me] = Ok(close(&session.task, &ch, 28, &stored));
                    }
                }
                _ => {}
            }
        })
    };
    let ran = (0..8).map(life).map(one).find(|ran| !matches!(ran.end, End::Desk(..))).unwrap();
    let End::Key(_, by) = &ran.end else { return ran.end.told() };
    let fooled = by.iter().filter(|&&i| i < n - f && forges(w.holds(i).unwrap().key.bytes(), &own));
    format!("{} of {} honest parties report a key under which the adversary signs", fooled.count(), n - f)
}

#[test]
fn own_point() {
    for (sealed, form) in FORMS {
        for (t, n) in [(3, 3), (5, 5), (3, 4)] {
            let name = format!("a planted key, {t} of {n}, {form}");
            play(&name, planted_key(t, n, sealed), "place 0 stops at reply 26 (Inconsistent)");
        }
    }
}

/// What the channel's run key with a dealer shows of the second deal of a resharing: a sent point, or one from a stream.
fn dealt(ran: &Ran, ch: &Channel, dealer: usize) -> Vec<Fp> {
    let (round, field) = (&ran.record.rounds[1], &ran.record.rounds[1].fields[1]);
    let (count, sent) = (field.entry[0][0].count, field.to[dealer].iter().position(|&j| j == ch.me));
    let mut points = sent
        .map_or(vec![Fp::ZERO; count], |k| values(&round.entry(1, dealer), k * len(&field.entry[0]), count));
    let label = if sent.is_some() { DEAL } else { POINT };
    ch.draw(label, &Deal::name(true), &[[dealer, ch.me]], sent.is_none(), count, &mut points, &[0]);
    points
}

/// The sum of round 4 plus the mask, from the corrupt dealer 3 and two points of each dealing of the honest dealers.
fn unmasked(ran: &Ran, on: &Shared, old: &Channel, two: impl Fn(usize) -> [(u8, Vec<Fp>); 2]) -> String {
    let counts = [SHARE + RESHARE_D, LEN_L + RESHARE_DQ];
    let at_zero = |i| {
        let [(a, x), (b, y)] = two(i);
        through(&[a, b], &[x, y], 0)
    };
    let parts = [at_zero(0), at_zero(1), Deal { kept: true, counts }.send(old).0.0.to_vec()];
    let mut key = values::<Fp>(&ran.record.rounds[3].reply.common, 0, counts[0]);
    for (n, x) in key.iter_mut().enumerate() {
        let power = |i: usize| if n.is_multiple_of(2) { Fp::ONE } else { Fp::small(i as i64 + 1) };
        *x = (0..3).fold(*x, |x, i| x + power(i) * parts[i][n / 2]);
    }
    format!("{}, and {}", ran.end.told(), gain(forges(on.key.bytes(), &key)))
}

/// Resharing from 3 of 3 to 3 of 3 with party 3 corrupt on each side. The coordinator returns to old i and to new i the
/// ciphertext that each made for the other, and takes their pair key for zero.
fn reflected_ciphertexts(one_key: bool, sealed: bool) -> String {
    let mut w = World::new("numbers", 6, sealed);
    (0..2).filter(|_| one_key).for_each(|i| w.same_kem(i, 3 + i));
    let (on, _) = keyed(&w, 3, 3, 0);
    [2, 5].into_iter().for_each(|c| w.corrupt(c));
    let session = Session::reshare(&w, &on, 0, &[1, 2, 3], &w.committee(3, 3..6), 3);
    let ran = run(&w, &session, &[life(0); 6], &mut |record, at| {
        if let (At::Reply(reply), [round]) = (at, &record.rounds[..]) {
            for (i, at) in (0..2).map(|i| (i, KEM_KEY * i..KEM_KEY * (i + 1))) {
                reply.private[i][at.clone()].copy_from_slice(&round.entry(1, i)[at.clone()]);
                reply.private[3 + i][at.clone()].copy_from_slice(&round.entry(2, 3 + i)[at]);
            }
        }
    });
    if ran.record.rounds.len() < 4 {
        return ran.end.told();
    }
    let [old, new] = [2, 5].map(|c| ran.record.channel(&w, c, life(0)));
    unmasked(&ran, &on, &old, |i| {
        let mut zero = Channel::new(new.group.clone(), 3 + i, Secret::new(vec![0; KEY * 6]));
        zero.session = ran.record.rid();
        zero.derive_session_keys();
        [(i as u8 + 1, dealt(&ran, &zero, i)), (3, dealt(&ran, &new, i))]
    })
}

#[test]
fn numbers_of_new_parties() {
    let (stops, refused) = ("place 0 stops at reply 3 (FalseTag)", "place 0 stops at reply 0 (Task)");
    for (one_key, sealed, due) in [(true, false, stops), (false, false, stops), (true, true, refused)] {
        let keys = if one_key { "one KEM key for both roles" } else { "a KEM key for each role" };
        let name = format!("reflected ciphertexts, {keys}, {}", FORMS[sealed as usize].1);
        play(&name, reflected_ciphertexts(one_key, sealed), due);
    }
}

/// A resharing with no lie. Old party 3 and new party 1 pool what their run keys with the honest dealers show. As built
/// no dealer reads its stream with an old party for this deal. The two cheaters need two indices.
#[test]
fn masks_go_to_new_parties() {
    for (sealed, form) in FORMS {
        let w = World::new("dealing", 6, sealed);
        let (on, _) = keyed(&w, 3, 3, 0);
        [2, 3].into_iter().for_each(|c| w.corrupt(c));
        let session = Session::reshare(&w, &on, 0, &[1, 2, 3], &w.committee(3, 3..6), 3);
        let ran = run(&w, &session, &[life(0); 6], &mut |_, _| {});
        let [old, new] = [2, 3].map(|c| ran.record.channel(&w, c, life(0)));
        let outcome = unmasked(&ran, &on, &old, |i| [(3, dealt(&ran, &old, i)), (1, dealt(&ran, &new, i))]);
        play(&format!("an old and a new cheater, {form}"), outcome, "3 parties report, and no forgery");
    }
}

/// The tags that these sealed messages hold for place j, sent back in its name.
fn mirrored(wire: &[Vec<u8>], j: usize, tag: usize) -> Vec<u8> {
    let back = |k: usize| wire[k].iter().skip(tag * (j - usize::from(j > k))).take(tag).copied().collect();
    let one = |k: usize| if wire[k].is_empty() { vec![0; tag] } else { back(k) };
    without(&span(0, wire.len()), j).into_iter().flat_map(one).collect()
}

/// A batch up to the reply before the commit point. The places in ended get End in place of it, and the others get it.
/// For a missing tag the coordinator sends back the one that went the other way. It gives the run, the opened
/// disclosures, and the shares of the key less its mask from those who went on, or the point at which the move fails.
fn end_to_some(
    w: &World,
    on: &Shared,
    ended: &[usize],
) -> Result<(Ran, Vec<Vec<u8>>, Vec<(usize, Vec<Fp>)>), String> {
    let n = on.committee.n();
    let set = Vec::from_iter(1..=n as u8);
    let mut session = Session::batch(w, on, 0, Task::batch(on, &set, 4, 0, 0).unwrap());
    session.hold = Some(16);
    let mut ran = run(w, &session, &vec![life(0); n], &mut |_, _| {});
    let (End::Held(fields), task, all) = (&ran.end, &session.task, span(0, n)) else { panic!() };
    let (group, last, rid) = (&task.group, &ran.record.rounds[15], ran.record.rid());
    let (mut view, mut live, mut shown) = (last.view, Vec::new(), vec![Vec::new(); n]);
    let outer = wrap(task, group, 16, last.reply.clone(), &last.wire, &mut view);
    for (i, p) in std::mem::take(&mut ran.processes).into_iter().enumerate() {
        if p.is_corrupt() {
            shown[i] = p.copy().disclose().unwrap();
        }
        if ended.contains(&i) {
            shown[i] = p.disclose().unwrap();
        } else {
            live.push((i, p));
        }
    }
    let fill = |mut wire: Vec<Vec<u8>>, tag| {
        let missing = Vec::from_iter(
            all.iter().filter(|&&j| wire[j].is_empty()).map(|&j| (j, mirrored(&wire, j, tag))),
        );
        missing.into_iter().for_each(|(j, tags)| wire[j] = tags);
        wire
    };
    let read = |label: &str, on: &[u8; 64], wire: &[Vec<u8>], i: usize, last| match task.sealed {
        true => open(label, on, group, &all, &fill(wire.to_vec(), MARK), i, last).ok_or(if last {
            "a disclosure stays shut"
        } else {
            "a sealed message stays shut"
        }),
        false => Ok(wire[i].clone()),
    };
    let step = |live: &mut Vec<(usize, Process)>, r, outer: &Reply| {
        let mut wire = vec![Vec::new(); n];
        for (i, p) in live {
            wire[*i] = p.round(&outer.to(*i)).map_err(|abort| End::Party(r, *i, abort).told())?;
        }
        Ok::<_, String>(wire)
    };
    let wire = step(&mut live, 16, &outer)?;
    let mut sent = vec![Vec::new(); n];
    for (i, _) in &live {
        sent[*i] = read(VIEW_STREAM, &view, &wire, *i, false)?;
    }
    let sent =
        Vec::from_iter(fill(sent, TAG).into_iter().zip(&all).map(|(m, &i)| m[..fields[0].tags(i)].to_vec()));
    let cuts = Vec::from_iter(all.iter().map(|&i| Cut::message(fields, i, &sent[i]).unwrap()));
    let outer = wrap(task, group, 17, reply(fields, group, &cuts, &[], &[]), &fill(wire, MARK), &mut view);
    let wire = step(&mut live, 17, &outer)?;
    let (mut loaded, mut opened) = (Vec::new(), vec![Vec::new(); n]);
    for (i, _) in &live {
        loaded.push((*i, values(&read(VIEW_STREAM, &view, &wire, *i, false)?, 0, COORDINATES)));
    }
    for i in all.iter().copied().filter(|&i| !shown[i].is_empty()) {
        opened[i] = read(FAILED_STREAM, &rid, &shown, i, true)?;
    }
    Ok((ran, opened, loaded))
}

/// The mask point of a place, from dither seeds and run keys in the form of a disclosure.
fn mask(ran: &Ran, on: &Shared, place: usize, shown: &[u8]) -> Vec<Fp> {
    let (seeds, keys) =
        shown.split_at(shown.len() - KEY * ran.record.session.task.group.partners(place).len());
    ran.record.outputs(&on.key, place, seeds, keys).unwrap().mask.to_vec()
}

/// All honest parties but the first get End, and the first gets its own tags back.
fn reflected_tags(t: usize, sealed: bool) -> Result<String, String> {
    let (w, f) = (World::new("tags", t, sealed), (t - 1) / 2);
    let (on, _) = keyed(&w, t, t, 0);
    (t - f..t).for_each(|c| w.corrupt(c));
    let (ran, shown, loaded) = end_to_some(&w, &on, &span(1, t - f))?;
    // A disclosure holds eight dither seeds, which the mask does not read, and then the run key with party 1.
    let mut own = vec![0; KEY * 8];
    (1..t).for_each(|j| own.extend(&shown[j][KEY * 8..KEY * 9]));
    let share = plus(&loaded[0].1, &mask(&ran, &on, 0, &own));
    Ok(gain(w.forges_from(&on, &[(1, share)], &span(t - f, t))).into())
}

#[test]
fn tags_name_both_ends() {
    for (t, (sealed, form)) in [3, 5].into_iter().flat_map(|t| FORMS.map(|form| (t, form))) {
        let stops =
            if sealed { "a sealed message stays shut" } else { "place 0 stops at reply 17 (Complaint(2))" };
        play(
            &format!("reflected tags, {t} of {t}, {form}"),
            reflected_tags(t, sealed).unwrap_or_else(|e| e),
            stops,
        );
    }
}

/// One party more than the dealers. It gets End, and the dealers go on.
fn end_to_a_holder(t: usize, sealed: bool) -> Result<String, String> {
    let (w, f) = (World::new("quorum", t + 1, sealed), (t - 1) / 2);
    let (on, _) = keyed(&w, t, t + 1, 0);
    (t - f..t).for_each(|c| w.corrupt(c));
    let (ran, shown, loaded) = end_to_some(&w, &on, &[t])?;
    let (points, rows): (Vec<u8>, Vec<_>) = loaded.into_iter().map(|(i, x)| (i as u8 + 1, x)).unzip();
    let (known, masks): (Vec<u8>, Vec<_>) =
        (t - f..=t).map(|i| (i as u8 + 1, mask(&ran, &on, i, &shown[i]))).unzip();
    Ok(gain(forges(on.key.bytes(), &plus(&through(&points, &rows, 0), &through(&known, &masks, 0)))).into())
}

#[test]
fn commit_point_waits_for_all() {
    for (t, (sealed, form)) in [3, 5].into_iter().flat_map(|t| FORMS.map(|form| (t, form))) {
        let complaint = format!("place 0 stops at reply 17 (Complaint({}))", t + 1);
        let stops = if sealed { "a sealed message stays shut" } else { &complaint };
        let name = format!("End to one of {} signers, threshold {t}, {form}", t + 1);
        play(&name, end_to_a_holder(t, sealed).unwrap_or_else(|e| e), stops);
    }
}

/// The same committee at threshold 3.
fn lowered(committee: &Committee) -> Committee {
    Committee::read(&[&[3], &committee.bytes()[1..]].concat()).unwrap()
}

/// At 5 of 5 with parties 4 and 5 corrupt, a batch on parties 1, 4 and 5 at degree 1. The task names the true committee,
/// or the record of party 1 was written again at threshold 3.
fn lower_threshold(sealed: bool, rewritten: bool) -> String {
    let w = World::new("threshold", 5, sealed);
    let (on, _) = keyed(&w, 5, 5, 0);
    [3, 4].into_iter().for_each(|c| w.corrupt(c));
    let low = Shared { committee: lowered(&on.committee), ..on.clone() };
    let mut task = Task::batch(&low, &[1, 4, 5], 4, 0, 0).unwrap();
    if rewritten {
        let write = |i| w.change_disk(i, |share| share.public.committee = lowered(&share.public.committee));
        [0, 3, 4].into_iter().for_each(write);
    } else {
        task.parts[3] = on.committee.hash().to_vec();
    }
    let ran = run(&w, &Session::batch(&w, &low, 0, task), &[life(0); 3], &mut |_, _| {});
    if ran.record.rounds.len() < 18 {
        return ran.end.told();
    }
    let known = [1, 2].map(|c| ran.processes[c].early_inside()).map(|(seeds, keys)| [seeds, keys].concat());
    let masks = [mask(&ran, &on, 1, &known[0]), mask(&ran, &on, 2, &known[1])];
    let share = plus(&ran.record.loaded(0), &through(&[4, 5], &masks, 1));
    gain(w.forges_from(&on, &[(1, share)], &[3, 4])).into()
}

#[test]
fn threshold_from_the_share() {
    for (sealed, form) in FORMS {
        let name = format!("a task on three of five parties, {form}");
        play(&name, lower_threshold(sealed, false), "place 0 stops at reply 0 (Task)");
    }
}

#[test]
fn a_share_written_again_at_a_lower_threshold() {
    for (sealed, form) in FORMS {
        play(
            &format!("a record written again at threshold 3, {form}"),
            lower_threshold(sealed, true),
            "a forgery",
        );
    }
}

/// A key at 3 of 3, with party 3 corrupt and two approved messages.
fn signing(name: &str, sealed: bool) -> (World, Shared) {
    let w = World::new(name, 3, sealed);
    let (on, _) = keyed(&w, 3, 3, 0);
    w.corrupt(2);
    [b"one", b"two"].into_iter().for_each(|m| w.approve(&[0, 1], &framed(m)));
    (w, on)
}

/// A ready batch on all three parties.
fn ready(w: &World, on: &Shared, attempts: usize, draw: u64) -> Ran {
    let task = Task::batch(on, &[1, 2, 3], attempts, 0, 0).unwrap();
    run(w, &Session::batch(w, on, 0, task), &[life(draw); 3], &mut |_, _| {})
}

/// The bits that opened in round 5 of a phase.
fn bits(round: &Round) -> Vec<Fp> {
    let count = round.fields[0].entry[0][0].count;
    through(&[1, 2], &[0, 1].map(|i| values(&round.entry(0, i), 0, count)), 0)
}

/// Hosts hand each reply to the phase together with a later batch.
fn other_batch(sealed: bool) -> String {
    let (w, on) = signing("other batch", sealed);
    let (mut refused, mut left, mut all, mut valid, m) = (0, 0, 0, 0, framed(b"one"));
    let bare = Attempt::handed(vec![], Secret::default(), Secret::default(), Secret::default());
    for k in 0..2 {
        let [mut one, two] = [2 * k, 2 * k + 1].map(|k| ready(&w, &on, 32, k));
        let (End::Batch(batch), truth) = (&mut one.end, Truth::of(&one.processes)) else { panic!() };
        let numbers = batch.left();
        let images = numbers.iter().flat_map(|&k| batch.attempts[k as usize].as_ref().unwrap().image.clone());
        let (images, mut accepted, mut opened) = (Vec::from_iter(images), Vec::new(), Vec::new());
        let (mut desk, request) = Online::start(batch, &[1, 2, 3], &numbers, &m).unwrap();
        let mut sent = Vec::from_iter(one.processes.iter_mut().map(|p| p.sign(&request, &m).ok()));
        for r in 1.. {
            let honest = [0, 1].map(|i| sent[i].clone().unwrap());
            if r == 2 {
                let w = plus(&through(&[1, 2], &honest.map(|x| values(&x, 0, images.len())), 0), &images);
                let pick = |w| challenge(batch, &on.key.mu(&m), &bare, w).unwrap();
                accepted = w.chunks(LEN_K).zip(&numbers).map(|(w, &k)| truth.accepts(k, &pick(w))).collect();
            } else if r == 5 {
                opened = through(&[1, 2], &honest.map(|x| values::<Fp>(&x, 0, numbers.len())), 0);
            } else if r == 6 {
                let ones = Vec::from_iter((0..numbers.len()).filter(|&k| opened[k] == Fp::ONE));
                assert!(honest.iter().all(|x| x.len() == Vector::values_q(LEN_L * ones.len()).len()));
                refused += accepted.iter().filter(|&&b| !b).count();
                left += ones.iter().filter(|&&k| !accepted[k]).count();
                all += ones.len();
            }
            match desk.round(batch, &sent).ok().unwrap() {
                Turn::Done(signatures, _) => {
                    valid +=
                        signatures.iter().filter(|x| stock::verifies(on.key.bytes(), b"", b"one", x)).count();
                    break;
                }
                Turn::Reply(reply) => {
                    for i in 0..3 {
                        match one.processes[i].phase_on(0, &two.processes[i], &reply.to(i)) {
                            Ok(message) => sent[i] = Some(message),
                            Err(abort) => return End::Party(r, i, abort).told(),
                        }
                    }
                }
            }
        }
    }
    format!(
        "{left} of {refused} responses that the test refuses leave; {valid} of all {all} that leave verify"
    )
}

#[test]
fn a_phase_keeps_to_its_batch() {
    for (sealed, form) in FORMS {
        play(
            &format!("a phase on another batch, {form}"),
            other_batch(sealed),
            "place 0 stops at reply 1 (Task)",
        );
    }
}

/// The points of party 3 on the lines through the first count values of the two honest messages.
fn line<F: Scalar>(sent: &[Vec<u8>; 2], count: usize) -> Vec<F> {
    through(&[1, 2], &[0, 1].map(|i| values(&sent[i], 0, count)), 3)
}

/// The message of party 3 in round r of a phase on count attempts. Each point lies on the line through the honest ones.
fn fitting(ch: &mut Channel, r: usize, sent: &[Vec<u8>; 2], count: usize) -> Vec<u8> {
    let form = symbol_form::<Fq>(&ch.group, LEN_K * count);
    let message = match r {
        1 => single(Field::echo(&ch.group, b"sign", &[]), empty()),
        2 => spread(ch, b"w", &line::<Fq>(sent, LEN_K * count), LEN_K * count).0,
        3 => single(Field::echo(&ch.group, b"w listed", &[form]), entry(&line::<Fq>(sent, form.count))),
        4 => list(ch, b"gv", &line::<Fp>(sent, count), count),
        _ => list(ch, b"acc", &line::<Fp>(sent, count), count),
    };
    ch.send(message)
}

/// Round 4: each honest party gets a tag under the label that its own tag shows, with its challenges or without.
fn labelled(ch: &Channel, sent: &[Vec<u8>; 2], picks: [Vec<&Pick>; 2], mine: &mut [u8]) {
    for i in 0..2 {
        let trits = picks[i].iter().flat_map(|pick| pick.c.map(|c| (c + 3) as u8 % 3));
        let (long, at) = ([&b"gv"[..], &Vec::from_iter(trits)].concat(), mine.len() - TAG * (2 - i));
        let (entry, tags) = sent[i].split_at(sent[i].len() - 2 * TAG);
        let label = if ch.tag(&long, i, 2, entry) == tags[TAG..] { &long[..] } else { b"gv" };
        let tag = ch.tag(label, 2, i, &mine[..mine.len() - 2 * TAG]);
        mine[at..at + TAG].copy_from_slice(&tag);
    }
}

/// The answers of the two honest parties to reply r, or the first refusal.
fn answers(honest: &mut [Process], r: usize, reply: &Reply) -> Result<[Vec<u8>; 2], String> {
    let mut one = |i: usize| {
        let k = honest[i].phases() - 1;
        honest[i].phase(k, &reply.to(i)).map_err(|abort| End::Party(r, i, abort).told())
    };
    Ok([one(0)?, one(1)?])
}

/// The coordinator names one message to party 1 and another to party 2, on the same attempts.
fn two_messages(sealed: bool) -> String {
    let (w, on) = signing("two messages", sealed);
    let mut ran = ready(&w, &on, 8, 0);
    let truth = Truth::of(&ran.processes);
    let (honest, corrupt) = ran.processes.split_at_mut(2);
    let (own, m) = (corrupt[0].batch_inside(), [framed(b"one"), framed(b"two")]);
    let numbers = own.left();
    let mut ch = own.ch.branch(&counted(&numbers), &m[0], &[]);
    let mut sent = [0, 1].map(|i| honest[i].sign(&own.request(&numbers, &m[i], &[]), &m[i]).unwrap());
    let (mut picks, mut opened, mut first, count) = ([vec![], vec![]], 0, None, numbers.len());
    let mut alone = Vec::new();
    let attempts = Vec::from_iter(numbers.iter().map(|&k| own.attempts[k as usize].as_ref().unwrap()));
    for r in 1..6 {
        let mut mine = fitting(&mut ch, r, &sent, count);
        if r == 4 {
            // Each share of v, beside the corrupt share for its challenge, gives v.
            let v = |i: usize, k: usize| {
                let points = [values::<Fp>(&sent[i], 0, count)[k], statistic(own, &picks[i][k], attempts[k])];
                through(&[i as u8 + 1, 3], &points.map(|x| [x]), 0)[0]
            };
            let right = |i: usize, k: usize| truth.is_v(numbers[k], &picks[i][k], v(i, k));
            opened =
                (0..count).filter(|&k| picks[0][k].c != picks[1][k].c && right(0, k) && right(1, k)).count();
            labelled(&ch, &sent, [0, 1].map(|i| picks[i].iter().collect()), &mut mine);
        }
        let round = Round::on(&ch, vec![sent[0].clone(), sent[1].clone(), mine]);
        let landed = follow(&mut ch, &round.reply);
        if r == 2 {
            let points = attempts.iter().flat_map(|a| image(&on.key, &a.mask).to_vec());
            alone = through(&[1, 3], &[values(&sent[0], 0, LEN_K * count), points.collect()], 0);
        } else if r == 3 {
            let image = gathered::<Fq>(&ch, &landed, LEN_K * count).unwrap();
            assert!(alone == image, "one honest share opens w");
            let pick = |i: usize, k: usize| {
                challenge(own, &on.key.mu(&m[i]), attempts[k], &image[LEN_K * k..][..LEN_K])
            };
            picks = [0, 1].map(|i| (0..count).map(|k| pick(i, k).unwrap()).collect());
        } else if r == 5 {
            first = bits(&round).iter().position(|&b| b == Fp::ONE);
        }
        match answers(honest, r, &round.reply) {
            Ok(next) => sent = next,
            Err(stop) => {
                let w = if r < 3 { "" } else { "w opens from one honest share, " };
                return format!("{w}v opens on two challenges in {opened} of {count} attempts, and {stop}");
            }
        }
    }
    let k = first.unwrap();
    let z = |i: usize| {
        let points = [values(&sent[i], 0, LEN_L), response(own, &picks[i][k], attempts[k]).to_vec()];
        through(&[i as u8 + 1, 3], &points, 0)
    };
    let c = Vec::from_iter((0..256).map(|j| Fq::from_i64(picks[0][k].c[j] - picks[1][k].c[j])));
    let s1 = quotient(&minus(&z(0), &z(1)), c);
    format!("responses leave on two challenges: {}", gain(forges(on.key.bytes(), &s1)))
}

/// So many bits of a hash of a challenge. A forgery needs two equal challenges, and the play asks for equal cuts.
fn cut(c: &[i64; 256], bits: u32) -> u32 {
    u32::from_le_bytes(g("cut", &[&c.map(|c| c as u8)]).bytes()) >> (32 - bits)
}

/// The challenge of message number n, which nobody approved.
fn unsigned(key: &PublicKey, n: u32, w1: &[i64]) -> [i64; 256] {
    ball(&ctilde(&key.mu(&framed(&n.to_le_bytes())), w1))
}

/// One attempt. The coordinator reads the true w in round 2, lists the challenges of 2^16 messages that nobody approved
/// on its high bits, and tries false openings until the challenge of the approved message meets one of them on the cut.
/// It gives the count of tries, and whether the response serves the message of the list for a verifier that takes the
/// challenge from the signer, compares its cut with that of the hash, and tests length and hints as FIPS 204 does.
fn steered(ran: &mut Ran, key: &PublicKey, number: u8, bits_cut: u32) -> Result<(usize, bool), String> {
    let (End::Batch(desk), (honest, corrupt), m) = (&ran.end, ran.processes.split_at_mut(2), framed(b"one"))
    else {
        panic!()
    };
    let own = corrupt[0].batch_inside();
    let (mut ch, attempt) =
        (own.ch.branch(&counted(&[number]), &m, &[]), desk.attempts[number as usize].as_ref().unwrap());
    let mut sent = [0, 1].map(|i| honest[i].sign(&own.request(&[number], &m, &[]), &m).unwrap());
    let (mut truth, mut pick, mut tries, mut met) = (None, None, 0, None);
    for r in 1..6 {
        let mut mine = fitting(&mut ch, r, &sent, 1);
        if let (4, Some(pick)) = (r, &pick) {
            labelled(&ch, &sent, [vec![pick], vec![pick]], &mut mine);
        }
        let mut round = Round::on(&ch, vec![sent[0].clone(), sent[1].clone(), mine]);
        if r == 2 {
            let mut false_w = through(&[1, 2], &[0, 1].map(|i| values::<Fq>(&sent[i], 0, LEN_K)), 0);
            let seen = challenge(own, &key.mu(&m), attempt, &false_w).unwrap();
            let w1 = Vec::from_iter(seen.w1.iter().map(|&x| x as i64));
            let table = HashMap::<u32, u32>::from_iter(
                (0..1 << 16).map(|n| (cut(&unsigned(key, n, &w1), bits_cut), n)),
            );
            while met.is_none() {
                false_w[tries % LEN_K] = false_w[tries % LEN_K] + Fq::from_i64(1 << 19);
                (pick, tries) = (challenge(own, &key.mu(&m), attempt, &false_w), tries + 1);
                met = pick.as_ref().and_then(|p| table.get(&cut(&p.c, bits_cut)).copied());
            }
            let mut own_parts = round.reply.private.clone();
            (0..2).for_each(|j| steer(&round, std::slice::from_ref(&ch), j, &false_w, &mut own_parts[j]));
            (round.reply.private, truth) = (own_parts, Some(seen));
        }
        follow(&mut ch, &round.reply);
        sent = answers(honest, r, &round.reply)?;
        if r == 5 && bits(&round)[0] == Fp::ZERO {
            return Ok((tries, false));
        }
    }
    let (truth, pick) = (truth.unwrap(), pick.unwrap());
    let z = plus(&through(&[1, 2], &[0, 1].map(|i| values::<Fq>(&sent[i], 0, LEN_L)), 0), &attempt.public);
    let z = plus(&z, &Vec::from_iter(truth.offset().into_iter().map(Fq::from_i64)));
    let polys = |x: &[u32]| Vec::from_iter(x.chunks(256).map(|p| <[u32; 256]>::try_from(p).unwrap()));
    let (z, w1) =
        (Vec::from_iter(z.iter().map(|x| x.value())), Vec::from_iter(truth.w1.iter().map(|&x| x as u32)));
    let (stock, c) =
        (mldsa::PublicKey::expand(Set::MlDsa65, key.bytes()).unwrap(), pick.c.map(|c| from_signed(c as i32)));
    let hashed = unsigned(key, met.unwrap(), &Vec::from_iter(w1.iter().map(|&x| x as i64)));
    let short = stock.assemble_for(&c, &pick.ctilde, &polys(&z), &polys(&w1), &mut [0; SIGNATURE_BYTES]);
    Ok((tries, short && cut(&hashed, bits_cut) == cut(&pick.c, bits_cut)))
}

#[test]
fn own_point_of_w() {
    let (w, on) = signing("steered", true);
    for (draw, bits) in [20, 24].into_iter().enumerate() {
        let mut ran = ready(&w, &on, 16, draw as u64);
        let End::Batch(desk) = &ran.end else { panic!() };
        let all: Result<Vec<_>, _> =
            desk.left().into_iter().map(|k| steered(&mut ran, &on.key, k, bits)).collect();
        let told = |all: Vec<(usize, bool)>| {
            let pairs = 16.0 + (all.iter().map(|x| x.0).sum::<usize>() as f64 / all.len() as f64).log2();
            let passed = all.iter().filter(|x| x.1).count();
            format!(
                "{passed} of {} attempts serve a message of the list, after 2^{pairs:.1} pairs for each",
                all.len()
            )
        };
        let name = format!("a challenge steered on {bits} bits, sealed");
        play(&name, all.map_or_else(|stop| stop, told), "place 0 stops at reply 2 (Inconsistent)");
    }
    let whole = 49.0 + (0..49).map(|i| ((256 - i) as f64 / (49 - i) as f64).log2()).sum::<f64>();
    let rule = format!("2^b pairs for b bits, so two lists of 2^{:.1} for {whole:.1} bits", whole / 2.0);
    play(
        "the rule, at 49 signs in 256 places",
        rule,
        "2^b pairs for b bits, so two lists of 2^112.7 for 225.3 bits",
    );
}

/// x / d in R_q, polynomial by polynomial.
fn quotient(x: &[Fq], mut d: Vec<Fq>) -> Vec<Fq> {
    ntt(&mut d);
    let one = |poly: &[Fq]| {
        let mut poly = poly.to_vec();
        ntt(&mut poly);
        poly.iter_mut().zip(&d).for_each(|(x, d)| *x = *x * d.inv());
        inverse_ntt(&mut poly);
        poly
    };
    x.chunks(256).flat_map(one).collect()
}

#[test]
fn a_phase_names_its_message() {
    for (sealed, form) in FORMS {
        let stops =
            "v opens on two challenges in 0 of 8 attempts, and place 0 stops at reply 1 (Complaint(2))";
        play(&format!("two messages on one attempt, {form}"), two_messages(sealed), stops);
    }
}

/// Resharings that nobody cheats in and that end after round 6. The coordinator reads the list of the old parties as if
/// all coordinates but the first had no blind. That is 31 equations a run, so 42 runs pass the 1,280 unknowns.
#[test]
fn blinds_fill_their_field() {
    for (sealed, form) in FORMS {
        let w = World::new("blinds", 6, sealed);
        let (on, _) = keyed(&w, 3, 3, 0);
        let mut session = Session::reshare(&w, &on, 0, &[1, 2, 3], &w.committee(3, 3..6), 3);
        session.hold = Some(6);
        let mut rows = Vec::new();
        for k in 0..42 {
            let ran = run(&w, &session, &[life(k); 6], &mut |_, _| {});
            let at = |r: usize| {
                [0, 1].map(|i| {
                    values::<Fq>(&ran.record.rounds[r].entry(0, i), Vector::values(RESHARE_D).len(), 32)
                })
            };
            let (coin, sum) =
                (Ext::<Fq, 32>::at(&through(&[1, 2], &at(4), 0), 0), through(&[1, 2], &at(5), 0));
            let powers = Vec::from_iter((0..LEN_L).scan(Ext::<Fq, 32>::ONE, |power, _| {
                *power = *power * coin;
                Some(*power)
            }));
            rows.extend((1..32).map(|c| Vec::from_iter(powers.iter().map(|x| x.0[c]).chain([sum[c]]))));
        }
        let forged = solve(rows).1.is_some_and(|s1| forges(on.key.bytes(), &s1));
        play(
            &format!("42 approved resharings that the coordinator ends, no corrupt party, {form}"),
            gain(forged),
            "no forgery",
        );
    }
}

/// The sum mod P of round 24, read as s1 by one who only listens.
#[test]
fn wide_masks_hide_the_conversion() {
    let w = World::new("wide", 3, false);
    let (on, ran) = keyed(&w, 3, 3, 0);
    let sum = values::<Fp>(&ran.record.rounds[23].reply.common, 0, LEN_L);
    play("the sum of the conversion, no corrupt party", gain(forges(on.key.bytes(), &sum)), "no forgery");
}

/// The application approves a string of 64 bytes after the byte 254. It is the value mu of a key file for a committee of
/// outsiders.
#[test]
fn mu_is_formed_by_the_party() {
    let w = World::new("mu", 6, true);
    let (on, _) = keyed(&w, 3, 3, 0);
    let outsiders = Shared { name: [7; 64], committee: w.committee(3, 3..6), key: on.key.clone() };
    let file = key_file::message(&key_file::report(&outsiders, &on.name));
    let mu: [u8; 64] = mldsa::hash::mu_internal(&on.key.tr(), &file);
    let mut ran = ready(&w, &on, 8, 0);
    let End::Batch(batch) = &mut ran.end else { panic!() };
    let (left, mu) = (batch.left(), [&[254], &mu[..]].concat());
    [&file, &mu].into_iter().for_each(|m| w.approve(&[0, 1, 2], m));
    let direct = ran.processes[0].sign(&batch.request(&left, &file, &[]), &file);
    play(
        "the string of the key file as a message",
        if direct.is_err() { "refused" } else { "taken" },
        "refused",
    );
    let signed = phase(&mut ran.processes, batch, &left, &mu, &mut |_, _| {});
    let file = key_file::write(&outsiders, &on.name, &signed.signatures[0]);
    let retired = (0..3).filter(|&i| w.take_key_file(i, &file)).count();
    let outcome = format!("a signature, on which {retired} of 3 holders erase their shares");
    play(
        "its mu as a message, no corrupt party",
        outcome,
        "a signature, on which 0 of 3 holders erase their shares",
    );
}

/// The algebra alone: no step of the crate opens a key twice, so the event hands the play the second vector.
#[test]
fn a_key_opens_once() {
    let w = World::new("twice", 6, true);
    let ((on, _), (other, _)) = (keyed(&w, 3, 3, 0), keyed(&w, 3, 3, 3));
    let b = other.key.matrix();
    for (name, t, due) in [
        ("the same key under another matrix", w.opened_again(&[0, 1], b), "a forgery"),
        ("a new key under that matrix", other.key.t().to_vec(), "no forgery"),
    ] {
        let s1 = under_difference(on.key.matrix(), b, &minus(on.key.t(), &t));
        play(&format!("a second opening, {name}"), gain(forges(on.key.bytes(), &s1)), due);
    }
}

/// At 3 of 5 the coordinator signs on parties 1, 2 and 5, where party 5 is corrupt and these others approve. For a party
/// that refuses, it sends tags of zeros.
fn approvals(approving: &[usize]) -> String {
    let (w, m) = (World::new("approvals", 5, true), framed(b"one"));
    let (on, _) = keyed(&w, 3, 5, 0);
    w.corrupt(4);
    w.approve(approving, &m);
    let task = Task::batch(&on, &[1, 2, 5], 8, 0, 0).unwrap();
    let mut ran = run(&w, &Session::batch(&w, &on, 0, task), &[life(0); 3], &mut |_, _| {});
    let End::Batch(batch) = &mut ran.end else { panic!() };
    let left = batch.left();
    if approving.len() == 2 {
        let signed = phase(&mut ran.processes, batch, &left, &m, &mut |_, _| {}).signatures;
        return format!("a valid signature: {}", stock::verifies(on.key.bytes(), b"", b"one", &signed[0]));
    }
    let request = batch.request(&left, &m, &[]);
    let sent = ran.processes.iter_mut().map(|p| p.sign(&request, &m).unwrap_or(vec![0; 2 * TAG]));
    let mut ch = batch.ch.branch(&counted(&left), &m, &[]);
    ch.expect(vec![Field::echo(&ch.group, b"sign", &[])]);
    let reply = Round::on(&ch, sent.collect()).reply;
    End::Party(1, 0, ran.processes[0].phase(0, &reply.to(0)).unwrap_err()).told()
}

#[test]
fn two_approvals_sign() {
    play("two of four honest parties approve", approvals(&[0, 1]), "a valid signature: true");
    play("one of them approves", approvals(&[0]), "place 0 stops at reply 1 (Complaint(2))");
}

/// At 5 of 7 with no layer and an honest coordinator, cheaters 4 and 5 move their shares at the entry of the key by
/// (i - 1)(i - 2). Party 7 is honest here. The play writes its entry into the selector, as one kept from another
/// committee.
#[test]
fn findings_serve_one_committee() {
    let (w, set) = (World::new("stale", 7, false), [1, 2, 3, 4, 5]);
    let (on, _) = keyed(&w, 5, 7, 0);
    [3, 4].into_iter().for_each(|c| w.corrupt(c));
    let task = Task::batch(&on, &set, 4, 0, 0).unwrap();
    let ran = run(&w, &Session::batch(&w, &on, 0, task), &[life(0); 5], &mut |record, at| {
        if let (At::Answers(answers, _), 17) = (at, record.rounds.len()) {
            for i in [4, 5] {
                let by = Fp::small((i as i64 - 1) * (i as i64 - 2));
                add(answers[i - 1].as_mut().unwrap(), 0, COORDINATES, &[(0, by)]);
            }
        }
    });
    let End::Desk(18, Failure::Found(found)) = &ran.end else { panic!() };
    let (named, spared) = ("honest signers named [3], suspects []", "honest signers named [], suspects [3]");
    for (old, name, due) in [
        (
            Findings { cheaters: vec![7], ..Findings::default() },
            "party 7 is carried over as a cheater",
            named,
        ),
        (Findings { silent: vec![7], ..Findings::default() }, "party 7 is left out as silent", spared),
        (Findings::default(), "nothing is carried over", spared),
    ] {
        let mut selector = Selector::new(7, 5, 4);
        selector.note(&old);
        assert_eq!(selector.pick(&[1, 2, 3, 4, 5, 6, 7]).unwrap().parties, set);
        selector.note(found);
        let honest = |&&i: &&u8| set.contains(&i) && w.fallen(i as usize - 1..i as usize) == 0;
        let honest = Vec::from_iter(selector.named().iter().filter(honest));
        play(name, format!("honest signers named {honest:?}, suspects {:?}", selector.suspects()), due);
    }
}
