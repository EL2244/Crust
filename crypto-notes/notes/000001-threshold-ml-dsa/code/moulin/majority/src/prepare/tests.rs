//! Tests of how a batch uses its dealt values, from the deal to the signatures, for both engines.
//!
//! A batch runs three times on the same seeds. The first run goes on to an online phase on all attempts, and each value
//! that it keeps or opens must equal a program in the clear, which reads each dealt value in one role. In the second
//! run each mask moves by a number of its own. Then each masked value must move by the number of one mask, no mask may
//! serve twice, and no output may move. In the third run the blinds of the check and the covers move in the same way,
//! and one stream of each pad turns into another.
mod erasures;

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

use harness::Meter;
use harness::seed::Seeds;
use moulin_core::dist::{self, BLOCK, CELLS, COORDINATES, SIGNS};
use moulin_core::field::{Fp, Fq, P, Q, Scalar};
use moulin_core::fips::{Challenge, LEN_K, LEN_L};
use moulin_core::gauss::widths::square;
use moulin_core::hadamard::mix;
use moulin_core::hash::watch::{Call, calls};
use moulin_core::lift::round_to_q;
use moulin_core::{clear, ntt, statistic};

use crate::channel::Message;
use crate::coins::COIN_BITS;
use crate::committee::{KEY, Task};
use crate::coordinator::{Online, Preparing, Turn};
use crate::deal::tests::through;
use crate::plain::RUNS;
use crate::prepare::{Early, Prepare, Program};
use crate::rounding::candidates;
use crate::sealed::{Chain, Opened, Prepare as Party, Source, sealed_task};
use crate::sign::{self, Attempt, Batch};
use crate::wire::{Cut, Field};
use crate::{Step, run};

/// What moves in a run.
#[derive(Clone, Copy, Default, PartialEq)]
pub enum Moves {
    #[default]
    Nothing,
    Masks,
    Blinds,
}

/// Values by name and place.
pub type Log = BTreeMap<(String, usize), Vec<u64>>;

/// What a watched program reads and writes: the moves, a planted fault or 0, the sources whose signs turn, each with
/// its slot and value, and the log.
#[derive(Default)]
pub struct Run {
    pub moves: Moves,
    pub plant: usize,
    pub turned: Vec<(usize, usize, Fp)>,
    pub log: Log,
}

thread_local! {
    pub static RUN: RefCell<Run> = RefCell::default();
    static SEALED: Cell<bool> = const { Cell::new(false) };
}

/// Runs the work with the sealed layer on.
pub fn sealed<T>(work: impl FnOnce() -> T) -> T {
    SEALED.set(true);
    let out = work();
    SEALED.set(false);
    out
}

pub fn note<F: Scalar>(name: &str, place: usize, values: &[F]) {
    RUN.with_borrow_mut(|run| {
        run.log.insert((name.into(), place), values.iter().map(|x| x.value()).collect())
    });
}

/// Notes a fault unless the state of a party still holds what was noted under this name.
pub fn still<F: Scalar>(name: &str, place: usize, values: &[F]) {
    let same =
        |run: &Run| run.log[&(name.into(), place)].iter().copied().eq(values.iter().map(|x| x.value()));
    if !RUN.with_borrow(same) {
        note::<Fp>("changed", 0, &[]);
    }
}

/// Notes the live candidates, and those whose seeds leave in the message of round 4.
pub fn note_audit(e: &Early, message: &Message) {
    let shown = |c: &usize| message.1[1].chunks(KEY).any(|seed| *seed == e.seeds[KEY * c..KEY * (c + 1)]);
    let number = |c: usize| Fp::reduce(c as u64);
    note("live", 0, &Vec::from_iter(e.audit.live.iter().map(|&c| number(c))));
    note("audited", e.ch.me, &Vec::from_iter((0..e.seeds.len() / KEY).filter(shown).map(number)));
}

/// Notes vector v of field n in each message of a round as "round n v".
pub fn note_sent(round: usize, fields: &[Field], messages: &[Option<Vec<u8>>]) {
    for (j, message) in messages.iter().enumerate() {
        let Some(cut) = message.as_ref().and_then(|message| Cut::message(fields, j, message)) else {
            continue;
        };
        for (n, field) in fields.iter().enumerate() {
            let mut at = 0;
            for (v, vector) in field.sent(j).into_iter().enumerate() {
                let values = vector.read_words(&cut.at(2 * n)[at..at + vector.len()]);
                RUN.with_borrow_mut(|run| run.log.insert((format!("{round} {n} {v}"), j), values));
                at += vector.len();
            }
        }
    }
}

/// The rows under a name, with their places.
fn rows<F: Scalar>(log: &Log, name: &str) -> (Vec<usize>, Vec<Vec<F>>) {
    let own = log.range((name.into(), 0)..(name.into(), usize::MAX)).filter(|(_, row)| !row.is_empty());
    own.map(|((_, j), row)| (*j, row.iter().map(|&x| F::reduce(x)).collect())).unzip()
}

/// Their sum.
pub fn sum<F: Scalar>(log: &Log, name: &str) -> Vec<F> {
    let add = |sum: Vec<F>, row: Vec<F>| sum.into_iter().zip(row).map(|(a, b)| a + b).collect();
    rows(log, name).1.into_iter().reduce(add).unwrap_or_default()
}

/// The values at these points of the polynomials through the first count rows, point by point for each polynomial.
pub fn read<F: Scalar>(log: &Log, name: &str, points: &[u8], count: usize, at: &[F]) -> Vec<F> {
    let (places, rows) = rows::<F>(log, name);
    if rows.is_empty() {
        return Vec::new();
    }
    let points = Vec::from_iter(places[..count].iter().map(|&j| points[j]));
    let each = Vec::from_iter(at.iter().map(|&x| through(&points, &rows[..count], x)));
    (0..rows[0].len() * at.len()).map(|n| each[n % at.len()][n / at.len()]).collect()
}

/// The move of slot s of value n of a kind. The seventh power permutes both fields, so all moves mod P differ.
pub fn moved<F: Scalar>(kind: usize, n: usize, s: usize) -> F {
    let x = F::reduce(1 + ((kind as u64) << 40) + ((n as u64) << 8) + s as u64);
    x * x * x * x * x * x * x
}

pub fn less<F: Scalar>(a: &[F], b: &[F]) -> Vec<F> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&a, &b)| a - b).collect()
}

pub fn ensure(holds: bool, fault: &'static str) -> Result<(), &'static str> {
    if holds { Ok(()) } else { Err(fault) }
}

/// Whether no value is 0, and no more repeat than chance gives. Among n values, n^2/(2P) repeat in the mean.
pub fn distinct(values: &[Fp]) -> bool {
    let set = BTreeSet::from_iter(values.iter().map(|x| x.value()));
    values.len() - set.len() <= 2 + 4 * values.len().pow(2) / P as usize && !set.contains(&0)
}

pub fn deviation(x: &[f64]) -> f64 {
    (x.iter().map(|x| x * x).sum::<f64>() / x.len() as f64).sqrt()
}

/// The two places among the first count whose pad turns in the sum with this number.
fn pair(number: usize, count: usize) -> [usize; 2] {
    let (a, b) = (number % count, (number + 1 + number / count % (count - 1)) % count);
    [a.min(b), a.max(b)]
}

/// Runs the work while one stream of each pad gives other values. The parties have the indices from 1 on, and count
/// gives those that send in the sum of a round. A pad under pair keys has the number 0, and the rounding has two pads.
pub fn turning<T>(f: usize, count: impl Fn(usize) -> usize + 'static, work: impl FnOnce() -> T) -> T {
    let turned = move |call: &Call| {
        let at = |first: usize| [first, first + 1].map(|n| call.parts[n][0] as usize - 1);
        match &call.label["m/1/".len()..] {
            "show pad" => at(1) == pair(call.parts[3][0].into(), count(call.parts[3][0].into())),
            "pad" => at(2) == pair(0, count(0)),
            "round pad" => at(1) == [0, 1],
            "field pad" => at(1) == [2 * f - 1, 2 * f],
            _ => false,
        }
    };
    calls(turned, work).0
}

/// Whether the entries of these places move at all but a few values mod q, and no other entry moves.
fn moves_at([base, other]: [&Log; 2], name: &str, places: &[usize]) -> bool {
    let still = |(key, row): (&(String, usize), &Vec<u64>)| {
        let equal = row.iter().zip(&other[key]).filter(|(a, b)| a == b).count();
        if places.contains(&key.1) { equal <= 2.min(row.len() / 256) } else { equal == row.len() }
    };
    let sent = |&place: &usize| base.get(&(name.into(), place)).is_some_and(|row| !row.is_empty());
    places.iter().all(sent) && base.range((name.into(), 0)..(name.into(), usize::MAX)).all(still)
}

/// The same for the pair whose pad turns in a sum.
pub fn padded(logs: [&Log; 2], name: &str, number: usize, count: usize) -> Result<(), &'static str> {
    ensure(moves_at(logs, name, &pair(number, count)), "a pad does not cover its sum")
}

/// The pads of the rounding, and the audit, which must not move with the live candidates.
pub fn audited(logs: [&Log; 2], f: usize) -> Result<(), &'static str> {
    ensure(moves_at(logs, "3 2 0", &[0, 1, 2 * f - 1, 2 * f]), "a pad does not cover the rounding")?;
    ensure(moves_at(logs, "4 2 0", &[]) && moves_at(logs, "4 2 1", &[]), "the audit reads a live candidate")
}

/// A key on m machines, and the task of a batch on all of them.
pub fn keyed(t: usize, m: usize, attempts: usize, k: usize) -> (run::World, Task) {
    let mut world = run::World::unsealed(m, Seeds::Fixed("audit"));
    world.sealed = SEALED.get();
    let committee = world.committee(t, 0, m);
    let on = world.keygen(&mut Meter::new(m), &committee, 0).ok().unwrap();
    let task =
        Task::batch(&on, &Vec::from_iter(1..=m as u8), attempts, k, if k == 0 { 0 } else { t }).unwrap();
    (world, task)
}

/// One batch, which ends after round last or when it is ready. It gives the log, and the batches of the holders and
/// then of the coordinator if all are ready.
pub fn batch<W: Program>(world: &run::World, task: &Task, run: Run, last: usize) -> (Log, Vec<Batch>) {
    RUN.set(run);
    let share = |i: u8| world.nodes[i as usize - 1].share.as_ref().unwrap();
    let (on, mut chain) = (SEALED.get(), Chain::new(SEALED.get()));
    let told = if on { sealed_task(task.clone()) } else { task.clone() };
    let mut desk = Preparing::<W>::start_on(&share(1).public, told, [[1; 64], [2; 64]]).0;
    let start = |&i: &u8| {
        if on {
            return Party::start_on(share(i), task.clone(), &Source::new(&[i; 64], &[9; 64], 0)).unwrap();
        }
        let (party, message) = Prepare::<W>::start_on(share(i), task.clone(), &[i; 64]).unwrap();
        (Party::unsealed(party), message)
    };
    let (mut parties, first): (Vec<_>, Vec<_>) = task.group.old.iter().map(start).unzip();
    let (mut messages, mut ready) = (Vec::from_iter(first.into_iter().map(Some)), Vec::new());
    for round in 1..last + 1 {
        let (mut opened, group) = (Opened::default(), desk.group());
        if chain.encrypts() {
            let leaves = |i: &usize| !desk.follower.is_early() && !group.holders.contains(i);
            let last = Vec::from_iter((0..group.size()).filter(leaves));
            let Ok(inner) = chain.open(group, &task.group.old, &last, &messages) else { break };
            assert!(inner.messages != messages, "the layer is on");
            (messages, opened) = (inner.messages.clone(), inner);
        }
        note_sent(round, desk.channel().fields(), &messages);
        let (reply, mut done) = match desk.round(&messages) {
            Ok(Turn::Reply(reply)) => (reply, None),
            Ok(Turn::Done(batch, reply)) => (reply, Some(batch)),
            Err(_) => break,
        };
        let reply = chain.wrap(&desk.channel().session, &opened, reply);
        done.iter_mut().filter(|_| on).for_each(|batch| batch.ch.view = chain.view);
        // The holders come first, and the others end at the commit point.
        parties.truncate(reply.private.len().min(messages.len()));
        let answer = |(j, party): (usize, &mut Party<W>)| match party.round(&reply.to(j)) {
            Ok(Step::Send(message)) => Some(message),
            Ok(Step::Done(batch, message)) => {
                ready.extend(batch);
                Some(message)
            }
            Err(_) => None,
        };
        messages = parties.iter_mut().enumerate().map(answer).collect();
        ready.extend(done);
    }
    (RUN.take().log, ready)
}

/// The bit of a source.
pub fn bit(a: Fp) -> u8 {
    (a.value() <= P / 2) as u8
}

/// The bits of coins that force the second candidate in attempt 0, a void attempt 1 and the first candidate in attempt
/// 2, each with its attempt and place.
pub fn forced() -> impl Iterator<Item = (usize, usize, u8)> {
    let out = |i, c: usize| (40..44).map(move |j| (i, 676 + 44 * c + j, 1));
    out(0, 0).chain(out(1, 0)).chain(out(1, 1)).chain([(0, 763, 0), (2, 719, 0)])
}

/// An attempt in the clear: the nonce, the noise and the mask.
pub type Clear = Option<(Vec<i64>, u64, u64)>;

/// The program in the clear, on sign e of coordinate g of block b and on bit j of coin i. The bits [r < P] must be the
/// shown ones.
pub fn program(
    attempts: usize,
    sign: impl Fn(usize, usize, usize) -> u8,
    coin: impl Fn(usize, usize) -> u8,
    shown: impl Fn(usize, usize) -> Fp,
) -> Result<Vec<Clear>, &'static str> {
    let number = |bits: &[u8]| bits.iter().rev().fold(0, |x, &b| 2 * x + b as u64);
    let (mut nonces, mut all) = (Vec::new(), Vec::new());
    for b in 0..attempts / 4 {
        let sign = |e, g| sign(b, e, g);
        let entry = |g| {
            dist::entry(&core::array::from_fn(|e| sign(e, g)), &core::array::from_fn(|e| sign(SIGNS + e, g)))
        };
        let mut x = Vec::from_iter((0..BLOCK).map(entry));
        mix(&mut x);
        nonces.extend((0..BLOCK).map(|g| x[g] * (2 * sign(RUNS - 1, g) as i64 - 1)));
    }
    for (i, x) in nonces.chunks(COORDINATES).enumerate() {
        let own = Vec::from_iter((0..COIN_BITS).map(|j| coin(i, j)));
        let r = [number(&own[676..720]), number(&own[720..])];
        ensure((0..2).all(|c| shown(i, c).value() == (r[c] < P) as u64), "an opened bit is false")?;
        let numbers = core::array::from_fn(|u| number(&own[46 * u..46 * (u + 1)]));
        let noise = dist::noise(&numbers, own[552..676].try_into().unwrap());
        all.push(r.into_iter().find(|&r| r < P).map(|r| (x.to_vec(), noise, r)));
    }
    ensure(
        all[0].is_some() && all[1].is_none() && shown(0, 0) == Fp::ZERO,
        "the forced paths are not taken",
    )?;
    Ok(all)
}

/// The dealt values that outlast the check: the candidates in both fields, and the mask of the key.
pub struct Kept {
    pub candidates: Vec<Fp>,
    pub candidates_q: Vec<Fq>,
    pub mask: Vec<Fp>,
}

fn centred(x: Fq) -> f64 {
    x.value() as f64 - if x.value() > Q / 2 { Q as f64 } else { 0.0 }
}

/// The rounding: each candidate gives its scaled value plus a dither of its own, under its own mask mod q. It gives the
/// rounded candidates.
fn rounding(task: &Task, log: &Log, kept: &Kept) -> Result<Vec<Fq>, &'static str> {
    let (params, f, count) = (&task.params, task.group.f as f64, candidates(task));
    let y = less(&sum(log, "3 2 0"), &Vec::from_iter(kept.candidates_q.iter().map(|&x| -x)));
    let lifted = |n: usize| round_to_q(kept.candidates[n] * Fp::reduce(params.lift(n % COORDINATES)), 0);
    let due = |part: usize| 13.2 * (square(params.dithers[part]) as f64 * (2.0 * f + 1.0) / (f + 1.0)).sqrt();
    let dither = |n: usize| centred(y[n] - lifted(n)) * P as f64 / due((n % COORDINATES >= LEN_L) as usize);
    let dithers = Vec::from_iter((0..y.len()).map(dither));
    let of = |c: usize| COORDINATES * c..COORDINATES * (c + 1);
    for c in 0..count {
        let (first, second) = dithers[of(c)].split_at(LEN_L);
        ensure(
            [first, second].iter().all(|x| (deviation(x) - 1.0).abs() < 0.1),
            "a dither has another width",
        )?;
        for other in 0..c {
            let product = of(c).zip(of(other)).map(|(a, b)| dithers[a] * dithers[b]).sum::<f64>();
            ensure(product.abs() < 0.1 * COORDINATES as f64, "two dithers are alike")?;
            let equal = of(c).zip(of(other)).filter(|&(a, b)| kept.candidates_q[a] == kept.candidates_q[b]);
            ensure(equal.count() < 3, "two masks mod q are alike")?;
        }
    }
    let mut roles = [&log[&("live".into(), 0)][..], &log[&("audited".into(), 0)]].concat();
    roles.sort_unstable();
    ensure(roles.into_iter().eq(0..count as u64), "a candidate has no role or two")?;
    Ok(y)
}

/// The ready batch against the attempts in the clear, and an online phase on all attempts at once.
pub fn signs(
    world: &run::World,
    task: &Task,
    (log, mut ready): (&Log, Vec<Batch>),
    kept: &Kept,
    clear: &[Clear],
) -> Result<(), &'static str> {
    ensure(!log.contains_key(&("changed".into(), 0)), "a dealt value changes")?;
    ensure(ready.len() == task.group.holders.len() + 1, "the batch is not ready")?;
    let (params, base, mut desk) = (&task.params, &task.group.old[..task.group.f + 1], ready.pop().unwrap());
    let shares = Vec::from_iter(base.iter().map(|&i| world.nodes[i as usize - 1].share.as_ref().unwrap()));
    let s = through(base, &Vec::from_iter(shares.iter().map(|share| &share.mod_p[..COORDINATES])), Fp::ZERO);
    let mut loaded = less(&s, &kept.mask);
    ntt::forward_each(&mut loaded);
    ensure(ready.iter().all(|batch| batch.difference == loaded), "the key opens under another mask")?;
    let (s, y) = (Vec::from_iter(s.iter().map(|x| x.centred())), rounding(task, log, kept)?);
    let (gram, message) = (clear::gram(&s, params), run::framed(b"", b"m"));
    let s1 = Vec::from_iter(s[..LEN_L].iter().map(|&x| Fq::from_i64(x)));
    let numbers = Vec::from_iter((0..clear.len() as u8).filter(|&i| clear[i as usize].is_some()));
    ensure(ready.iter().all(|batch| batch.left() == numbers), "another attempt is void")?;
    let (mut w, mut v, mut b, mut z) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for (i, (x, noise, r)) in clear.iter().enumerate().filter_map(|(i, own)| Some((i, own.as_ref()?))) {
        let held =
            Vec::from_iter(ready[..base.len()].iter().map(|batch| batch.attempts[i].as_ref().unwrap()));
        let open = |part: fn(&Attempt) -> &[Fp]| {
            through(base, &Vec::from_iter(held.iter().map(|a| part(a))), Fp::ZERO)
        };
        let cells = (0..CELLS).map(|j| Fp::from_i64((j == statistic::cell(*r)) as i64));
        ensure(open(|a| &a.statistic[..COORDINATES]) == clear::slots(x), "a nonce differs from the clear")?;
        ensure([Fp::reduce(noise + r)].into_iter().chain(cells).eq(open(|a| &a.coin)), "a coin differs")?;
        let at = COORDINATES * log[&("live".into(), 0)][i] as usize;
        let mask = &kept.candidates_q[at..at + COORDINATES];
        ensure(
            through(base, &Vec::from_iter(held.iter().map(|a| &a.mask[..])), Fq::ZERO) == mask,
            "another mask",
        )?;
        let told = |g: usize| (Fp::from_i64(x[g]) - kept.candidates[at + g]) * Fp::reduce(params.lift(g));
        let public = Vec::from_iter((0..COORDINATES).map(|g| y[at + g] - mask[g] + round_to_q(told(g), 0)));
        let own = desk.attempts[i].as_ref().unwrap();
        let fits = own.public == public[..LEN_L] && own.image == sign::image(&desk.key, &public)[..];
        ensure(fits, "the public part of a nonce differs")?;
        w.extend_from_slice(&sign::image(&desk.key, mask));
        let Some(pick) = sign::challenge(&desk, &desk.key.mu(&message), own, &w[w.len() - LEN_K..]) else {
            continue;
        };
        v.push(statistic::plain(&pick.c, &pick.cc, &clear::cross(params, x, &s), &gram, *noise, *r));
        b.push(Fp::from_i64(clear::accepts(params, v[v.len() - 1], *r) as i64));
        if b[b.len() - 1] == Fp::ONE {
            z.extend(Challenge::of(&pick.c).times(&s1).into_iter().zip(mask).map(|(a, &b)| a + b));
        }
    }
    let (mut online, request) = Online::start(&mut desk, &task.group.old, &numbers, &message).unwrap();
    let start = |batch: &mut Batch| batch.sign(&request, &message).map(|(a, b)| (a, Some(b))).unwrap();
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = ready.iter_mut().map(start).unzip();
    let signatures = loop {
        note_sent(online.channel().round, online.channel().fields(), &messages);
        let reply = match online.round(&desk, &messages) {
            Ok(Turn::Reply(reply)) => reply,
            Ok(Turn::Done(signatures, _)) => break signatures,
            Err(_) => return Err("the online phase fails"),
        };
        let answer = |(j, party): (usize, &mut sign::Signing)| match party.round(&ready[j], &reply.to(j)) {
            Ok(Step::Send(message) | Step::Done(_, message)) => Some(message),
            Err(_) => None,
        };
        messages = parties.iter_mut().enumerate().map(answer).collect();
    };
    let log = RUN.take().log;
    let [p, q] = [[4, 5], [2, 6]].map(|rounds| rounds.map(|n| format!("{n} 0 0")));
    ensure(
        p.map(|n| read(&log, &n, base, base.len(), &[Fp::ZERO])) == [v, b],
        "v or b differs from the clear",
    )?;
    ensure(
        q.map(|n| read(&log, &n, base, base.len(), &[Fq::ZERO])) == [w, z],
        "w or z differs from the clear",
    )?;
    signatures.iter().for_each(|one| harness::stock::assert_verifies(desk.key.bytes(), b"", b"m", one));
    ensure(!signatures.is_empty() || numbers.len() < 7, "no attempt signs")
}
