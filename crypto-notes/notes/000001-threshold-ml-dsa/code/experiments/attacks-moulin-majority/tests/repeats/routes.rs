//! The routes against a batch, named by the letters of the analysis. Each reads the party at place me, and starts the
//! listed places again on the listed draws.
use attacks_moulin_majority::algebra::{add, minus, plus, put, solve, through, values};
use attacks_moulin_majority::desk::{At, Branch, End, Ran, Record, Round, Session, open, run};
use attacks_moulin_majority::world::{Draw, World};
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::hash::g;
use moulin_core::ntt::{self, N};
use moulin_core::pack::{len, read_values};
use moulin_majority::channel::COMMITMENT;
use moulin_majority::coins::TIED;
use moulin_majority::committee::{KEY, Shared};
use moulin_majority::extension::{Ext, K};
use moulin_majority::rounding::{Audit, seed_commitment};
use moulin_majority::suite::{AUDIT, FAILED_STREAM};
use moulin_majority::wire::{Cut, Reply};

pub type Running<'a> = &'a [(usize, Draw)];

/// The disclosure of place me, if it opens once all places of the branch have answered End.
pub fn shown(record: &Record, branch: Branch, me: usize) -> Option<Vec<u8>> {
    let (task, all) =
        (&record.session.task, branch.running.into_iter().map(|(i, p)| Some((i, p.disclose()?))));
    let (all, places) = (all.collect::<Option<Vec<_>>>()?, task.group.olds());
    let opened = |round: &Round| {
        let mut wire = round.wire.clone();
        all.iter().for_each(|(i, shown)| wire[*i] = shown.clone());
        if task.sealed {
            open(FAILED_STREAM, &record.rid(), &task.group, &places, &wire, me, true)
        } else {
            Some(wire.remove(me))
        }
    };
    record.rounds.iter().skip(2).find_map(opened)
}

/// The share behind a recorded batch, from a disclosure. The mask reads the keys alone, so spare seeds are left out.
pub fn unmasked(on: &Shared, record: &Record, me: usize, shown: &[u8]) -> Option<Vec<Fp>> {
    let task = &record.session.task;
    let (seeds, keys) = shown.split_at(shown.len() - KEY * task.group.partners(me).len());
    let seeds = &seeds[..seeds.len().min(2 * KEY * task.attempts)];
    Some(plus(&record.loaded(me), &record.outputs(&on.key, me, seeds, keys)?.mask))
}

/// Route A. The party gets the old task and nonces, and then End.
pub fn disclosure(w: &World, on: &Shared, record: &Record, me: usize, running: Running) -> Option<Vec<Fp>> {
    let mut branch = Branch::starts(w, record, running)?;
    branch.step(record, |_| {}).ok()?;
    unmasked(on, record, me, &shown(record, branch, me)?)
}

/// Polynomial b of the key's mask from the change in 256 values of round 6, if polynomial b of the nonce moved by so much.
fn mask(record: &Record, change: &[Fp], b: usize, weight: Fp, by: &[Fp]) -> Vec<Fp> {
    let (mut slots, factor) = (by.to_vec(), weight * Fp::from_i64(record.session.task.params.scale(b)));
    ntt::forward(&mut slots);
    let mut own = Vec::from_iter((0..N).rev().map(|k| change[k] * (factor * slots[k]).inv()));
    ntt::inverse(&mut own);
    own
}

/// The Lagrange weight of a dealer.
pub fn weight(record: &Record, me: usize) -> Fp {
    let group = &record.session.task.group;
    group.weight(&group.dealers(), me)
}

/// The lie of route B in the reply to round 5: the sum that opens nonce i comes back with 1 added in polynomial polys[i].
pub fn shift(record: &Record, polys: &[usize], reply: &mut Reply) {
    let by = Vec::from_iter(polys.iter().enumerate().map(|(i, b)| (COORDINATES * i + N * b, Fp::ONE)));
    add(&mut reply.common, 0, record.rounds[4].fields[0].entry[0][0].count, &by);
}

/// These polynomials of a mask, from the change in round 6 after that lie.
pub fn masks(record: &Record, change: &[Fp], polys: &[usize], weight: Fp) -> Vec<Fp> {
    let one = Vec::from_iter((0..N).map(|k| if k == 0 { Fp::ONE } else { Fp::ZERO }));
    polys.iter().enumerate().flat_map(|(i, &b)| mask(record, &change[N * i..], b, weight, &one)).collect()
}

fn shifted(w: &World, record: &Record, running: Running, polys: &[usize]) -> Option<Branch> {
    let mut branch = Branch::starts(w, record, running)?;
    let lie = |r, reply: &mut Reply| {
        if r == 5 {
            shift(record, polys, reply)
        }
    };
    branch.until(record, 6, lie).ok()?;
    Some(branch)
}

/// Route B, on some polynomials of the party's share of the mask.
pub fn shifted_masks(
    w: &World,
    record: &Record,
    me: usize,
    running: Running,
    polys: &[usize],
) -> Option<Vec<Fp>> {
    let new = shifted(w, record, running, polys)?.read(record, me)?;
    let change = minus(&read_values::<Fp>(&new), &read_values(&record.rounds[5].sent[me]));
    Some(masks(record, &change, polys, weight(record, me)))
}

/// Route B on the five polynomials of s1.
pub fn shifted_sum(w: &World, _: &Shared, record: &Record, me: usize, running: Running) -> Option<Vec<Fp>> {
    Some(plus(&record.loaded(me), &shifted_masks(w, record, me, running, &[0, 1, 2, 3, 4])?))
}

/// The sum of 9^b times polynomial b.
pub fn in_nines(x: &[Fp]) -> Vec<Fp> {
    (0..N).map(|k| (0..11).rev().fold(Fp::ZERO, |sum, b| sum * Fp::from_i64(9) + x[N * b + k])).collect()
}

/// The first five polynomials of a short vector, from that sum.
pub fn digits(sum: &[Fp]) -> Vec<Fp> {
    let (mut left, mut out) = (Vec::from_iter(sum.iter().map(|x| x.centred())), Vec::new());
    for _ in 0..5 {
        out.extend(left.iter().map(|x| Fp::from_i64((x + 4).rem_euclid(9) - 4)));
        left.iter_mut().for_each(|x| *x = (*x + 4).div_euclid(9));
    }
    out
}

/// Route B on one attempt, in which polynomial b of the nonce moves by 9^b over its scale. It gives the party's point
/// of that sum on the key.
pub fn shifted_in_nines(w: &World, record: &Record, me: usize, running: Running) -> Option<Vec<Fp>> {
    let scale = |b: usize| Fp::from_i64(record.session.task.params.scale(b));
    let by =
        Vec::from_iter((0..11).map(|b| (N * b, Fp::from_i64(9).pow(b as u64) * scale(b).inv() * scale(0))));
    let mut branch = Branch::starts(w, record, running)?;
    let lie = |r, reply: &mut Reply| {
        if r == 5 {
            add(&mut reply.common, 0, record.rounds[4].fields[0].entry[0][0].count, &by)
        }
    };
    branch.until(record, 6, lie).ok()?;
    let change =
        minus(&read_values::<Fp>(&branch.read(record, me)?), &read_values(&record.rounds[5].sent[me]));
    Some(plus(&in_nines(&record.loaded(me)), &masks(record, &change, &[0], weight(record, me))))
}

/// Route B on the sum over the dealers, in which their pads cancel. It gives a guess of s1.
pub fn shifted_at_all_dealers(w: &World, record: &Record, running: Running) -> Option<Vec<Fp>> {
    let (branch, polys, group) =
        (shifted(w, record, running, &[0, 1, 2, 3, 4])?, [0, 1, 2, 3, 4], &record.session.task.group);
    let new = |&i: &usize| match running.iter().any(|r| r.0 == i) {
        true => branch.read(record, i),
        false => Some(record.rounds[5].sent[i].clone()),
    };
    let new = group.dealers().iter().map(new).collect::<Option<Vec<_>>>()?;
    let sum = new.iter().map(|m| read_values::<Fp>(m)).reduce(|a, b| plus(&a, &b))?;
    let change = minus(&sum, &read_values(&record.rounds[5].reply.common));
    let opened = through(&group.old, &Vec::from_iter(group.olds().into_iter().map(|i| record.loaded(i))), 0);
    Some(plus(&opened, &masks(record, &change, &polys, Fp::ONE)))
}

/// The draw of the audit in a record.
pub fn audit(record: &Record) -> Audit {
    let common = &record.rounds[2].reply.common;
    Audit::draw(&record.session.task, &record.rid(), &common[common.len() - 64..]).unwrap()
}

/// Adds to the values mod P or mod q of the first piece of the output deal in the private part of place me.
pub fn move_entry<F: Scalar>(record: &Record, me: usize, reply: &mut Reply, by: &[(usize, F)]) {
    let (fields, second) = (&record.rounds[1].fields, usize::from(F::MODULUS == Fq::MODULUS));
    let start = len(&fields[0].entry[0]) * fields[0].sources(me).len() + len(&fields[1].entry[0][..second]);
    add(&mut reply.private[me], start, fields[1].entry[0][second].count, by);
}

/// The point of the dealer that sends this piece, if there is one.
pub fn sender(record: &Record, me: usize) -> Option<i64> {
    Some(record.session.task.group.point(*record.rounds[1].fields[1].sources(me).first()?).into())
}

/// Route E, at f = 2. An entry that a dealer handed to the party moves, and all common replies stay.
pub fn shifted_entry(w: &World, _: &Shared, record: &Record, me: usize, running: Running) -> Option<Vec<Fp>> {
    let (live, x) = (audit(record).live, Fp::from_i64(sender(record, me)?));
    let (mut by, mut moves) = (Vec::new(), vec![vec![Fp::ZERO; N]; 5]);
    for i in 0..5 {
        let first = COORDINATES * live[i] + N * i;
        by.push((first.div_ceil(3), Fp::ONE));
        moves[i][first.next_multiple_of(3) - first..][..3].copy_from_slice(&[Fp::ONE, x, x * x]);
    }
    let lie = |r, reply: &mut Reply| {
        if r == 2 {
            move_entry(record, me, reply, &by)
        }
    };
    let tried = |old_list| {
        let mut branch = Branch { old_list, ..Branch::starts(w, record, running)? };
        branch.until(record, 6, lie).ok()?;
        branch.read(record, me)
    };
    let new = tried(false).or_else(|| tried(true))?;
    let change = minus(&read_values::<Fp>(&new), &read_values(&record.rounds[5].sent[me]));
    let one = |i: usize| mask(record, &change[N * i..], i, weight(record, me), &moves[i]);
    Some(plus(&record.loaded(me), &Vec::from_iter((0..5).flat_map(one))))
}

/// How many of the seeds in a message of round 4 meet the old hashes of candidates that served in the old batch.
pub fn served_seeds(old: &Record, me: usize, drawn: &Audit, message: &[u8]) -> usize {
    let (task, served) = (&old.session.task, audit(old).live);
    let hashes = if task.sealed { old.rounds[1].entry(2, me) } else { old.rounds[0].entry(1, me) };
    let shown = Cut::message(&old.rounds[3].fields, me, message).unwrap();
    let audited = (0..2 * task.attempts).filter(|c| !drawn.live.contains(c));
    let meets = |(c, seed): &(usize, &[u8])| {
        let hash = seed_commitment(seed, &old.rounds[0].sent[me][..KEY], task.group.number(me), *c);
        served.contains(c) && hash[..] == hashes[COMMITMENT * c..COMMITMENT * (c + 1)]
    };
    audited.zip(shown.at(2).chunks(KEY)).filter(meets).count()
}

/// Route F. Another salt audits the candidates that have served. It gives the salt and the message of round 4.
pub fn other_audit(w: &World, record: &Record, me: usize, running: Running) -> Option<([u8; 64], Vec<u8>)> {
    let (task, served) = (&record.session.task, audit(record).live);
    let apart = |salt: &[u8; 64]| {
        Audit::draw(task, &record.rid(), salt).unwrap().live.iter().all(|c| !served.contains(c))
    };
    let salt = (0u64..).map(|n| resets::source("salt", 0, n)).find(apart)?;
    let mut branch = Branch::starts(w, record, running)?;
    let lie = |r, reply: &mut Reply| {
        let end = reply.common.len();
        if r == 3 {
            reply.common[end - 64..].copy_from_slice(&salt)
        }
    };
    branch.until(record, 4, lie).ok()?;
    Some((salt, branch.read(record, me)?))
}

/// The subset sums that an audit tests.
pub const SUMS: usize = 40;

/// The subset sums of an audit on this salt, over four vectors in a row. The stream first draws four of eight candidates.
pub fn subset_sums(record: &Record, salt: &[u8], x: &[Fq]) -> Vec<Fq> {
    let (mut stream, mut rows) = (g(AUDIT, &[&record.rid(), salt]), vec![0; SUMS * x.len() / 8]);
    for left in (5..9u64).rev() {
        stream.draw::<1>(left, 64 - left.leading_zeros());
    }
    stream.fill(&mut rows);
    let sum =
        |row: &[u8]| (0..x.len()).filter(|n| row[n / 8] >> (n % 8) & 1 == 1).fold(Fq::ZERO, |s, n| s + x[n]);
    rows.chunks(x.len() / 8).map(sum).collect()
}

/// The coefficients e_0 to e_D in the prime field, with e_D = 1, for which the sum of e_u r^u is y.
pub fn in_powers<F: Scalar, const D: usize>(r: Ext<F, D>, y: Ext<F, D>) -> Vec<F>
where
    Ext<F, D>: std::ops::Mul<Output = Ext<F, D>>,
{
    let left = y - r.pow(D as u64);
    let row = |c: usize| Vec::from_iter((0..D).map(|u| r.pow(u as u64).0[c]).chain([left.0[c]]));
    [solve(Vec::from_iter((0..D).map(row))).1.unwrap(), vec![F::ONE]].concat()
}

/// About a tenth of P, which moves most rejected attempts into the range that the test accepts.
const RAISE: Fp = Fp::from_i64(1_500_000_000_000);

/// Route G, at 3 of 3, with place 1 corrupt. In round 10 the listed places run ahead on a reply of zeros, and send their
/// points of the first coin of the check. The corrupt party then raises the noise of each rejection test, and cancels
/// these errors on the cells of an unused candidate. A point that does not open is guessed.
pub fn early_coin(w: &World, session: &Session, draws: &[Draw], running: Running) -> Ran {
    let k = session.task.attempts;
    let mut cheat = |record: &Record, at: At| {
        let (At::Sent(sent), 10) = (at, record.rounds.len()) else { return };
        let mut ahead = record.clone();
        ahead.rounds[9].reply = Reply { common: vec![0; sent[0].len()], private: vec![vec![]; 3] };
        let mut branch = Branch::starts(w, &ahead, running).unwrap();
        branch.until(&ahead, 11, |_, _| {}).unwrap();
        ahead.rounds.push(ahead.rounds[9].clone());
        let point = |i| {
            let read = running.iter().any(|r| r.0 == i).then(|| branch.read(&ahead, i)).flatten();
            read.map_or(vec![Fp::ONE; 8], |m| values(&m, 0, 8))
        };
        let r = K::at(&through(&[1, 2], &[point(0), point(1)], 0), 0);
        let sums = sent.iter().map(|m| read_values::<Fp>(m)).reduce(|a, b| plus(&a, &b)).unwrap();
        let used = |i: usize| 2 * k + TIED * (2 * i + usize::from(sums[2 * i] != Fp::ONE));
        let mut by = Vec::from_iter((0..k).map(|i| (used(i), RAISE)));
        let spare = used((0..k).find(|i| sums[2 * i] == Fp::ONE).unwrap()) + TIED + 1;
        let total = by.iter().fold(K::ZERO, |sum, &(t, e)| sum - r.pow(t as u64).scale(e));
        by.extend((spare..).zip(in_powers(r, total * r.pow(spare as u64).inv())));
        add(&mut sent[1], 0, sums.len(), &by);
    };
    run(w, session, draws, &mut cheat)
}

/// A replay of place 0 at 3 of 3, in which the list of the first coin goes through its point and another value at 0.
/// If the list carries tags, the corrupt place 1 tags its moved entry. It tells how the party answers.
pub fn moved_coin(w: &World, ran: &Ran, draw: Draw) -> String {
    let (record, field) = (&ran.record, &ran.record.rounds[10].fields[0]);
    let (mut branch, size) = (Branch::starts(w, record, &[(0, draw)]).unwrap(), len(&field.entry[0]));
    let mut ch = ran.processes[1].channel_inside(&record.session.task);
    ch.view = record.rounds[10].view;
    let lie = |r, reply: &mut Reply| {
        for i in 1..if r == 11 { 3 } else { 0 } {
            let moved =
                values::<Fp>(&reply.common, size * i, 8).into_iter().map(|x| x + Fp::from_i64(i as i64));
            put(&mut reply.common, size * i, &Vec::from_iter(moved));
        }
        if r == 11 && field.tags(1) > 0 {
            let tag = ch.tag(&field.name, 1, 0, &reply.common[size..2 * size]);
            reply.private[0][..tag.len()].copy_from_slice(&tag);
        }
    };
    match branch.until(record, 12, lie) {
        Err((_, abort)) => format!("the party stops ({abort:?})"),
        Ok(()) if branch.read(record, 0).unwrap() == record.rounds[11].sent[0] => "old values".into(),
        Ok(()) => "new values".into(),
    }
}

/// Whether a run ended with a ready batch.
pub fn ready(ran: &Ran) -> bool {
    matches!(ran.end, End::Batch(_))
}
