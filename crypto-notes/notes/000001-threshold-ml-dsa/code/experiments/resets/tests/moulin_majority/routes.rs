//! The routes of the analysis against a batch, named by its letters. Each reads the party at place me, and runs anew
//! the listed parties on the listed draws.
use crate::world::{Made, Party, Record, Round, World, add, each, message, open};
use moulin_core::dist::COORDINATES;
use moulin_core::field::Fp;
use moulin_core::ntt::{self, N};
use moulin_core::pack::{Vector, len, read_values};
use moulin_core::shamir::Fit;
use moulin_majority::Abort;
use moulin_majority::committee::{KEY, Task};
use moulin_majority::extension::K;
use moulin_majority::prepare::{Early, Either, Outputs, Prepare, Program};
use moulin_majority::rounding::Audit;
use moulin_majority::sealed::{MARK, ZEROS};
use moulin_majority::suite::FAILED_STREAM;
use moulin_majority::wire::{Cut, Landed, Reply};
use std::cell::RefCell;

pub type Running<'a> = &'a [(usize, u64)];

thread_local! {
    static MASK: RefCell<Vec<Fp>> = const { RefCell::new(Vec::new()) };
}

/// The program of a batch, which leaves the points of the key's mask where the caller can read them.
struct Spy(Either);

impl Program for Spy {
    fn new(task: &Task) -> Self {
        Self(Either::new(task))
    }
    fn step(
        &mut self,
        e: &Early,
        landed: &Landed,
    ) -> Result<Option<moulin_majority::channel::Message>, Abort> {
        self.0.step(e, landed)
    }
    fn outputs(self) -> Outputs {
        let outputs = self.0.outputs();
        MASK.set(outputs.mask.to_vec());
        outputs
    }
}

fn plus(a: &[Fp], b: &[Fp]) -> Vec<Fp> {
    a.iter().zip(b).map(|(&a, &b)| a + b).collect()
}

/// Route A. The party gets the old task and nonces, and then a report of failure. On the keys that it discloses the
/// coordinator replays the batch, and so finds the mask on its share.
pub fn disclosure<P: Party>(w: &World, record: &Record, me: usize, running: Running) -> Option<Vec<Fp>> {
    let all = w.branch::<P>(record, running, 1, |_, _| {})?.all;
    let all = Vec::from_iter(all.into_iter().map(|(i, p)| (i, p.disclose().unwrap())));
    let opened = |round: &Round| {
        let (mut wire, session) = (round.wire.clone(), record.task.session(&record.rounds[0].reply.common));
        all.iter().for_each(|(i, shown)| wire[*i] = shown.clone());
        if w.sealed {
            open(FAILED_STREAM, &session, &record.task.group, &wire, me, true)
        } else {
            Some(wire.remove(me))
        }
    };
    let shown = record.sealed(w.shares.len()).find_map(opened)?;
    let (seeds, keys) = shown.split_at(shown.len() - KEY * record.task.group.partners(me).len());
    let nonce = &record.rounds[0].sent[me][..KEY];
    let mut spy = Prepare::<Spy>::replay(&record.task, &w.on.key, me, nonce, seeds, keys);
    for round in &record.rounds {
        if spy.is_early() {
            spy.round(&round.reply.to(me)).ok()?;
        }
    }
    Some(plus(&record.loaded(me), &MASK.take()))
}

/// The share of s1 from the message of round 6 in a replay, in which the party's point of polynomial i of nonce i moved
/// by moves[i]. The pad and all other terms are as in the record.
fn from_round_6(record: &Record, me: usize, moved: &[u8], moves: &[Vec<Fp>]) -> Vec<Fp> {
    let (group, mut mask) = (&record.task.group, Vec::new());
    let (old, new) = (read_values::<Fp>(&record.rounds[5].sent[me]), read_values::<Fp>(moved));
    for (i, by) in moves.iter().enumerate() {
        let (mut slots, factor) = (by.clone(), group.weight::<Fp>(&group.dealers(), me));
        ntt::forward(&mut slots);
        let factor = factor * Fp::from_i64(record.task.params.scale(i));
        let at = |k: usize| (new[N * i + k] - old[N * i + k]) * (factor * slots[k]).inv();
        let mut own = Vec::from_iter((0..N).rev().map(at));
        ntt::inverse(&mut own);
        mask.extend(own);
    }
    plus(&record.loaded(me), &mask)
}

/// Route B. The sum that opens each of five nonces less its mask comes back with 1 added.
pub fn shifted_sum<P: Party>(w: &World, record: &Record, me: usize, running: Running) -> Option<Vec<Fp>> {
    let by = Vec::from_iter((0..5).map(|i| ((COORDINATES + N) * i, Fp::ONE)));
    let count = record.rounds[4].fields[0].entry[0][0].count;
    let lie = |r: usize, reply: &mut Reply| {
        if r == 5 {
            add(&mut reply.common, 0, count, &by)
        }
    };
    let moved = w.read(record, &w.branch::<P>(record, running, 5, lie)?, me)?;
    let one = Vec::from_iter((0..N).map(|k| if k == 0 { Fp::ONE } else { Fp::ZERO }));
    Some(from_round_6(record, me, &moved, &vec![one; 5]))
}

/// Route E, at f = 2. An entry that a dealer handed to the party moves, and all common replies stay.
pub fn shifted_entry<P: Party>(w: &World, record: &Record, me: usize, running: Running) -> Option<Vec<Fp>> {
    let (task, fields) = (&record.task, &record.rounds[1].fields);
    let nonces = &record.rounds[0].reply.common;
    let common = &record.rounds[2].reply.common;
    let live = Audit::draw(task, &task.session(nonces), &common[common.len() - 64..])?.live;
    let x = Fp::from_i64(task.group.point(fields[1].sources(me)[0]).into());
    let (mut by, mut moves) = (Vec::new(), vec![vec![Fp::ZERO; N]; 5]);
    for i in 0..5 {
        let first = COORDINATES * live[i] + N * i;
        by.push((first.div_ceil(3), Fp::ONE));
        moves[i][first.next_multiple_of(3) - first..][..3].copy_from_slice(&[Fp::ONE, x, x * x]);
    }
    let (start, count) = (len(&fields[0].entry[0]), fields[1].entry[0][0].count);
    let lie = |r: usize, reply: &mut Reply| {
        if r == 2 {
            add(&mut reply.private[me], start, count, &by)
        }
    };
    let moved = w.read(record, &w.branch::<P>(record, running, 5, lie)?, me)?;
    Some(from_round_6(record, me, &moved, &moves))
}

/// The x with the sum of x_u r^u equal to y.
fn in_powers(r: K, y: K) -> Vec<Fp> {
    let row = |c: usize| Vec::from_iter((0..8).map(|u| r.pow(u).0[c]).chain([y.0[c]]));
    let mut rows = Vec::from_iter((0..8).map(row));
    for k in 0..8 {
        let pivot = (k..8).find(|&i| rows[i][k] != Fp::ZERO).unwrap();
        rows.swap(k, pivot);
        let scaled = Vec::from_iter(rows[k].iter().map(|&x| x * rows[k][k].inv()));
        for row in &mut rows {
            let factor = row[k];
            row.iter_mut().zip(&scaled).for_each(|(x, &y)| *x = *x - factor * y);
        }
        rows[k] = scaled;
    }
    rows.iter().map(|row| row[8]).collect()
}

/// Route G, at f = 1, with place 1 corrupt. In round 10 copies run ahead on a reply of zeros, and place 0 sends its
/// point of the check's first coin. The corrupt party then raises the noise of each rejection test, and cancels these
/// errors on the values of an unused candidate. If the point does not come, the corrupt party can only guess it.
pub fn early_coin<P: Party>(w: &World, task: &Task, running: Running) -> Option<Made<P>> {
    let (k, corrupt) = (task.attempts, 1);
    let mut cheat = |record: &Record, sent: &mut [Vec<u8>]| {
        if record.rounds.len() != 10 {
            return;
        }
        let zeros = Reply { common: vec![0; sent[0].len()], private: vec![vec![]; 3] };
        let lie = |r: usize, reply: &mut Reply| {
            if r == 10 {
                *reply = zeros.clone()
            }
        };
        let point = |i: usize, running: Running| {
            let read = w.read(record, &w.branch::<P>(record, running, 10, lie).unwrap(), i);
            Some(read_values::<Fp>(&read?[..Vector::values(8).len()]))
        };
        let hit = running.contains(&(0, 0)).then(|| point(0, running)).flatten().unwrap_or(vec![Fp::ONE; 8]);
        // The corrupt party knows its own point. It is read here from a run of all parties.
        let points = [hit, point(corrupt, &[(0, 0), (1, 0), (2, 0)]).unwrap()].concat();
        let r = K::at(&Fit::at_zero(&[1, 2], 1).open(&points).unwrap(), 0);
        let sums = sent.iter().map(|m| read_values::<Fp>(m)).reduce(|a, b| plus(&a, &b)).unwrap();
        let raise = Fp::from_i64(1_500_000_000_000);
        let used = |i: usize| 2 * k + 121 * (2 * i + usize::from(sums[2 * i] != Fp::ONE));
        let mut by = Vec::from_iter((0..k).map(|i| (used(i), raise)));
        let spare = used((0..k).find(|i| sums[2 * i] == Fp::ONE).unwrap()) + 122;
        let total = by.iter().fold(K::ZERO, |sum, &(t, e)| sum - r.pow(t as u64).scale(e));
        by.extend((spare..).zip(in_powers(r, total * r.pow(spare as u64).inv())));
        add(&mut sent[corrupt], 0, sums.len(), &by);
    };
    w.batch(task, &vec![0; task.group.size()], &mut cheat)
}

/// Single lies in each reply of a batch but the last: a changed byte at four places of the common part and of the
/// private part of place 0, and under the layer another hash of the last place's part. It gives the count of lies, of
/// those that a running party refused, and of those after which the next message of place 0 holds new bytes that the
/// coordinator can read, or lies under an old stream. Round 2 is not sealed. There a new session must renew each field,
/// and a new list the hashes of dither seeds alone.
pub fn sweep<P: Party>(w: &World, record: &Record, running: Running) -> [usize; 3] {
    let one = |&(at, k): &(usize, usize)| {
        let lie = |r: usize, reply: &mut Reply| {
            let part = if k < 4 { &mut reply.common } else { &mut reply.private[0] };
            let place = (2 * (k % 4) + 1) * part.len() / 88 * 11;
            if r == at && k < 8 {
                part[place] ^= 1;
            } else if r == at {
                reply.private.last_mut().unwrap().push(0);
            }
        };
        let Some(branch) = w.branch::<P>(record, running, at, lie) else { return [1, 1, 0] };
        let (new, next) = (message(&branch.steps[0]), &record.rounds[at]);
        let (head, cut) = (MARK * (next.wire.len() - 1), |m| Cut::message(&next.fields, 0, m).unwrap());
        let odd = |n: usize| {
            let (new, old, renews) = (cut(&new), cut(&next.wire[0]), k < 8 || n + 3 == next.fields.len());
            !old.at(2 * n).is_empty() && (new.at(2 * n) == old.at(2 * n)) == renews
        };
        let shown = match (at, w.sealed) {
            (1, _) => (0..next.fields.len()).any(odd),
            (_, true) if new[head..head + ZEROS] == next.wire[0][head..head + ZEROS] => true,
            _ => w
                .read(record, &branch, 0)
                .is_some_and(|read| read.len() != next.sent[0].len() || read != next.sent[0]),
        };
        [1, 0, usize::from(shown)]
    };
    let parts =
        |r: &Round, k: usize| [r.reply.common.len(), r.reply.private[0].len(), usize::from(w.sealed)][k / 4];
    let lies = (1..record.rounds.len()).flat_map(|at| (0..9).map(move |k| (at, k)));
    let lies = Vec::from_iter(
        lies.filter(|&(at, k)| parts(&record.rounds[at - 1], k) > 0 && (k / 4 == 1 || !w.old_list)),
    );
    let sum = |a: [usize; 3], b: [usize; 3]| [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
    lies.chunks(12).flat_map(|some| each(some, one)).fold([0; 3], sum)
}
