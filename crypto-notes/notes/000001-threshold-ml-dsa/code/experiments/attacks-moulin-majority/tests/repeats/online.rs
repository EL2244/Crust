//! Copies of ready batches, and replays that reach an online phase.
use crate::routes::{audit, in_powers, move_entry, sender};
use attacks_moulin_majority::algebra::{add, minus, plus, put, through, values};
use attacks_moulin_majority::desk::{Branch, Phase, Ran, Record, Round, wrap};
use attacks_moulin_majority::world::{Draw, Process, World, forges};
use attacks_moulin_majority::{each, framed};
use harness::stock;
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::hash::spans;
use moulin_core::pack::{Vector, len, read_values, write_values};
use moulin_core::shamir::{Fit, symbols};
use moulin_majority::channel::{Channel, chained};
use moulin_majority::committee::{Shared, counted};
use moulin_majority::coordinator::{Preparing, Turn};
use moulin_majority::extension::Kq;
use moulin_majority::prepare::Either;
use moulin_majority::sign::{Batch, challenge, signature};
use moulin_majority::suite::{D, DQ};
use moulin_majority::wire::{Field, Reply, Route, TAG};

/// The coordinator's batch, formed again from its record.
pub fn desk(on: &Shared, record: &Record) -> Batch {
    let (task, mut view) = (&record.session.task, [0; 64]);
    let mut desk = Preparing::<Either>::start_on(on, task.clone(), record.session.salts).0;
    for (r, round) in record.rounds.iter().enumerate() {
        wrap(task, &round.group, r + 1, round.reply.clone(), &round.wire, &mut view);
        if let Ok(Turn::Done(mut batch, _)) =
            desk.round(&Vec::from_iter(round.sent.iter().cloned().map(Some)))
        {
            batch.ch.view = view;
            return batch;
        }
    }
    panic!("no batch")
}

/// Copies of the processes at these places, as they were after the 19 replies that make a batch ready.
pub fn ready_copies(ran: &Ran, places: &[usize]) -> Vec<Process> {
    each(places, |&i| ran.processes[i].copy_at(19))
}

/// Places 0 and 1 of three are asked for a second message on the attempts of a recorded phase. The third place has spent
/// these attempts, so only its recorded tags can be handed on. It tells how the two answer.
pub fn beside_good(held: &mut [Process], batch: &Batch, truth: &Phase) -> String {
    let (numbers, m) =
        (spans(&truth.request, 3).unwrap()[1].of(&truth.request)[1..].to_vec(), framed(b"two"));
    let mut sent =
        Vec::from_iter(held.iter_mut().map(|p| p.sign(&batch.request(&numbers, &m, &[]), &m).unwrap()));
    sent.push(truth.rounds[0].sent[2].clone());
    let reply = truth.rounds[0].relay(&sent, false).unwrap();
    let told = |(i, p): (usize, &mut Process)| match p.phase(0, &reply.to(i)) {
        Ok(_) => format!("place {i} goes on"),
        Err(abort) => format!("place {i} stops ({abort:?})"),
    };
    Vec::from_iter(held.iter_mut().enumerate().map(told)).join(", ")
}

/// Whether two signatures, with nothing else, give a forgery.
pub fn from_two(on: &Shared, a: &[u8], b: &[u8]) -> bool {
    let s1 = resets::algebra::from_signatures(a, b);
    s1.is_some_and(|s1| {
        forges(on.key.bytes(), &Vec::from_iter(s1.as_flattened().iter().map(|&x| Fq::from_i64(x.into()))))
    })
}

/// How many signatures on the message of a phase on all attempts follow from these points of its responses.
pub fn assembled(on: &Shared, record: &Record, cut: &Phase, points: &[Vec<Fq>]) -> usize {
    let (batch, mu, all) = (desk(on, record), on.key.mu(&framed(b"one")), [1, 2, 3, 4, 5]);
    let symbols = (0..5).flat_map(|i| read_values::<Fq>(&cut.rounds[2].entry(0, i)));
    let w = Fit::coefficients(&all, 1).open(&Vec::from_iter(symbols)).unwrap();
    let bits = through(&all[..2], &[0, 1].map(|i| read_values::<Fp>(&cut.rounds[4].entry(0, i))), 0);
    let picked = batch.attempts.iter().flatten().zip(w.chunks(LEN_K));
    let picked = picked.filter_map(|(attempt, w)| Some((attempt, challenge(&batch, &mu, attempt, w)?)));
    let accepted = picked.zip(bits).filter(|(_, b)| *b == Fp::ONE).map(|x| x.0);
    let z = through(&all[..points.len()], points, 0);
    let made = accepted.zip(z.chunks(LEN_L)).filter_map(|((a, pick), z)| signature(&batch, &mu, &pick, a, z));
    made.filter(|sig| stock::verifies(on.key.bytes(), b"", b"one", sig)).count()
}

/// The message of a corrupt party with this entry, under new tags.
fn tagged(ch: &Channel, field: &Field, entry: &[u8]) -> Vec<u8> {
    let rows = if field.route == Route::Spread { field.spread(&ch.group, entry).to_vec() } else { vec![] };
    let x = |j: usize| if rows.is_empty() { entry } else { &rows[rows.len() / 5 * j..][..rows.len() / 5] };
    [entry.to_vec(), field.to[ch.me].iter().flat_map(|&j| ch.tag(&field.name, ch.me, j, x(j))).collect()]
        .concat()
}

fn bump(form: Vector, entry: &mut [u8], by: i64) {
    if form.modulus == Fq::MODULUS {
        add(entry, 0, form.count, &[(0, Fq::from_i64(by))]);
    } else {
        add(entry, 0, form.count, &[(0, Fp::from_i64(by))]);
    }
}

/// At 5 of 5, copies of places 0 and 1 run the recorded phase again beside the corrupt places 2 and 3, and place 4 is
/// good. In round at one lie is told: a corrupt entry moves, or the entry of the good party, or all entries but those of
/// places 0 and 4 on one polynomial. In round 0 the request names another message or other attempts. It gives the reply
/// at which both copies have stopped, or 6, and the count of their messages that differ from the recorded ones.
pub fn one_lie(ran: &Ran, on: &Shared, truth: &Phase, (at, lie): (usize, usize)) -> (usize, usize) {
    let (mut copies, batch, task) =
        (ready_copies(ran, &[0, 1]), desk(on, &ran.record), &ran.record.session.task);
    let left = batch.left().split_off(usize::from((at, lie) == (0, 1)));
    let m = framed(if (at, lie) == (0, 0) { b"two" } else { b"one" });
    let (mut keys, mut view) = (
        [2, 3].map(|c| ran.processes[c].channel_inside(task)),
        batch.ch.branch(&counted(&left), &m, &[]).view,
    );
    let mut steps = Vec::from_iter(copies.iter_mut().map(|p| p.sign(&batch.request(&left, &m, &[]), &m)));
    let mut new = 0;
    for (r, round) in (1..6).zip(&truth.rounds) {
        let (field, mut sent) = (&round.fields[0], round.sent.clone());
        let (size, by) = (len(&field.entry[0]), [[0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, -3, -4, -3, 0]][lie]);
        for i in 0..5 {
            if let Some(Ok(own)) = steps.get(i) {
                sent[i] = own.clone();
            }
            if r == at && size > 0 {
                bump(field.entry[0][0], &mut sent[i][..size], by[i]);
            }
        }
        for ch in &mut keys {
            ch.view = view;
            sent[ch.me] = tagged(ch, field, &sent[ch.me][..size]);
        }
        let reply = round.relay(&sent, false).unwrap();
        view = chained(&view, &reply.common, &[]);
        steps = Vec::from_iter(
            copies.iter_mut().enumerate().map(|(i, p)| p.phase(p.phases().max(1) - 1, &reply.to(i))),
        );
        let next = &truth.rounds[r];
        let size = len(&next.fields[0].entry[0]);
        new += (0..2).filter(|&i| steps[i].as_ref().is_ok_and(|m| m[..size] != next.sent[i][..size])).count();
        if steps.iter().all(|step| step.is_err()) {
            return (r, new);
        }
    }
    (6, new)
}

/// The moves of an entry that cancel in the test of fit mod q on the recorded coin, from dealing first on.
fn unseen(record: &Record, first: usize) -> Vec<(usize, Fq)> {
    let round: &Round = &record.rounds[10];
    let rows = Vec::from_iter((0..3).map(|i| values::<Fq>(&round.entry(0, i), Vector::values(D).len(), DQ)));
    let coin = Kq::at(&through(&[1, 2, 3], &rows, 0), 0);
    (first..).zip(in_powers(coin.pow(3), Kq::ZERO)).collect()
}

/// At 5 of 5, place 0 repeats beside the corrupt places 2 and 3. Its points of one mask mod q move, and the replay goes on
/// to the recorded phase on attempt a, where the corrupt parties fit their points to the moved ones.
pub fn moved_points(w: &World, on: &Shared, ran: &Ran, truth: &Phase, a: u8, draw: Draw) -> String {
    let (record, m, batch) = (&ran.record, framed(b"one"), desk(on, &ran.record));
    let by = unseen(record, (COORDINATES * audit(record).live[a as usize]).div_ceil(3));
    assert!(sender(record, 0).is_some());
    let lie = |r, reply: &mut Reply| {
        if r == 2 {
            move_entry(record, 0, reply, &by)
        }
    };
    let mut branch = Branch::starts(w, record, &[(0, draw)]).unwrap();
    if let Err((_, abort)) = branch.until(record, 20, lie) {
        return format!("the batch stops at reply {} ({abort:?})", branch.round - 1);
    }
    let (party, task, mut view) = (&mut branch.running[0].1, &record.session.task, truth.rounds[0].view);
    let mut keys = [2, 3].map(|c| ran.processes[c].channel_inside(task));
    let (mut own, mut w_new) = (party.sign(&truth.request, &m).unwrap(), Vec::new());
    for (r, round) in (1..6).zip(&truth.rounds) {
        let (field, mut sent, size) = (&round.fields[0], round.sent.clone(), len(&round.fields[0].entry[0]));
        let moved = minus(&read_values::<Fq>(&own[..size]), &read_values(&sent[0][..size]));
        sent[0] = own;
        let mut reply = round.relay(&sent, false).unwrap();
        let zero = vec![Fq::ZERO; LEN_K / 3];
        for ch in keys.iter_mut().filter(|_| r == 2 || r == 3) {
            let (c, piece) = (ch.me, reply.private[0].len() / 4);
            let own = if r == 2 { symbols(&moved, &[1], 2).to_vec() } else { moved.clone() };
            let by = through(&[1, 2, 5], &[&own, &zero, &zero], c as i64 + 1);
            let (part, at) =
                if r == 2 { (&mut reply.private[0], piece * (c - 1)) } else { (&mut reply.common, size * c) };
            let fitted = plus(&values(part, at, zero.len()), &by);
            put(part, at, &fitted);
            ch.view = view;
            let tag = ch.tag(&field.name, c, 0, &write_values(&fitted));
            reply.private[0][piece * c - TAG..piece * c].copy_from_slice(&tag);
        }
        if r == 3 {
            let rows = (0..5).flat_map(|i| values::<Fq>(&reply.common, size * i, zero.len()));
            w_new = Fit::coefficients(&[1, 2, 3, 4, 5], 2).open(&Vec::from_iter(rows)).unwrap();
        }
        view = chained(&view, &reply.common, &[]);
        match party.phase(0, &reply.to(0)) {
            Ok(next) => own = next,
            Err(abort) => {
                let rows = (0..5).flat_map(|i| read_values::<Fq>(&truth.rounds[2].entry(0, i)));
                let w_old = Fit::coefficients(&[1, 2, 3, 4, 5], 2).open(&Vec::from_iter(rows)).unwrap();
                let attempt = batch.attempts[a as usize].as_ref().unwrap();
                let c = |w: &[Fq]| challenge(&batch, &on.key.mu(&m), attempt, w).unwrap().c;
                let (other, new) = (c(&w_old) != c(&w_new), sent[0][..size] != round.sent[0][..size]);
                return format!(
                    "second challenge {other}, new value of v {new}, stops at reply {r} ({abort:?})"
                );
            }
        }
    }
    "a response leaves".into()
}
