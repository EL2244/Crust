//! Keys and plain batches on five holders, two of them corrupt. The coordinator and the cheaters steer the deal of the
//! MAC keys, follow an honest slip in the key's entry, and keep to the protocol in all else.
use crate::{committee, run};
use attacks_moulin_helped::linear::System;
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::hash::Digest;
use moulin_core::pack::{Vector, len, read_values, write_values};
use moulin_core::shamir::{lagrange, powers};
use moulin_majority::channel::{Channel, Message};
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::{Preparing, Turn};
use moulin_majority::deal::Deal;
use moulin_majority::engine::{coin, coin_q};
use moulin_majority::extension::Ext;
use moulin_majority::prepare::{self, Early, Either, Outputs, Program, placed};
use moulin_majority::sealed::{Chain, Opened, Prepare, Source, sealed_task};
use moulin_majority::sign::Batch;
use moulin_majority::suite::{D, DQ};
use moulin_majority::wire::{Field, Landed, Reply};
use moulin_majority::{Abort, Step};
use std::ops::Range;
use std::sync::Mutex;

/// A key at T of 5 with f = 2. Party i stands at place i - 1.
pub struct World {
    pub on: Shared,
    pub shares: Vec<Share>,
    pub signers: Vec<u8>,
    pub corrupt: [usize; 2],
    pub honest: [usize; 3],
    /// The second honest party takes its point of the key's first value this much higher in the key's entry.
    pub slip: Fp,
}

/// A batch after the key's entry and before the deposit.
pub struct Made {
    pub desk: Batch,
    pub held: Vec<Batch>,
    pub parties: Vec<Party>,
    pub chain: Chain,
}

type Moves = (Vec<(usize, Fp)>, Vec<(usize, Fq)>);

/// For a session and a corrupt place: what it adds to its points of kept values.
static MOVES: Mutex<Vec<(Digest, usize, Moves)>> = Mutex::new(Vec::new());

/// The places of the two MAC keys among the kept values mod P and mod q.
fn mac_keys(task: &Task) -> [usize; 2] {
    [6_130 * task.attempts + COORDINATES, 2 * COORDINATES * task.attempts]
}

/// Adds to the count values that start at a byte.
fn add<F: Scalar>(bytes: &mut [u8], start: usize, count: usize, by: &[(usize, F)]) {
    let range = start..start + Vector::of::<F>(count).len();
    let mut x = read_values::<F>(&bytes[range.clone()]);
    by.iter().for_each(|&(i, e)| x[i] = x[i] + e);
    bytes[range].copy_from_slice(&write_values(&x));
}

/// What moves add to the sum for the test of degrees.
fn weighed<F: Scalar, const N: usize>(r: Ext<F, N>, moves: &[(usize, F)]) -> Vec<(usize, F)> {
    let sum = moves.iter().fold(Ext::ZERO, |sum, &(n, by)| sum + r.pow(n as u64 + 1).scale(by));
    sum.0.into_iter().enumerate().collect()
}

/// The program of a cheater. It moves its points of MAC values, which only the test of degrees and the outputs read.
pub struct Liar {
    inner: Either,
    first: [usize; 2],
    moves: Moves,
    sums: Moves,
}

impl Program for Liar {
    fn new(task: &Task) -> Self {
        let (moves, sums) = Default::default();
        Self { inner: Either::new(task), first: mac_keys(task), moves, sums }
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        if e.ch.round == 12 {
            let all = MOVES.lock().unwrap();
            let own = all.iter().find(|x| (x.0, x.1) == (e.ch.session, e.ch.me));
            self.moves = own.map_or(Moves::default(), |x| x.2.clone());
            let (r, r_q) = (coin(&e.ch, landed, 0)?, coin_q(&e.ch, landed, 1)?);
            self.sums = (weighed(r, &self.moves.0), weighed(r_q, &self.moves.1));
        }
        let mut message = self.inner.step(e, landed)?;
        if let (16, Some((_, entries))) = (e.ch.round, &mut message) {
            add(&mut entries[0], 0, D, &self.sums.0);
            add(&mut entries[0], Vector::values(D).len(), DQ, &self.sums.1);
        }
        Ok(message)
    }

    fn outputs(self) -> Outputs {
        let (mut outputs, [x, y]) = (self.inner.outputs(), self.first);
        let (p, q) = &mut outputs.extra;
        self.moves.0.iter().for_each(|&(n, by)| p[n - x] = p[n - x] + by);
        self.moves.1.iter().for_each(|&(n, by)| q[n - y] = q[n - y] + by);
        outputs
    }
}

pub enum Party {
    Honest(Prepare),
    Corrupt(Prepare<Liar>),
}

fn start<P: Program>(share: &Share, task: &Task, seed: &[u8; 64], sealed: bool) -> (Prepare<P>, Vec<u8>) {
    if sealed {
        return Prepare::start_on(share, task.clone(), &Source::new(seed, &[share.index; 64], 0)).unwrap();
    }
    let (party, message) = prepare::Prepare::start_on(share, task.clone(), seed).unwrap();
    (Prepare::unsealed(party), message)
}

impl Party {
    fn round(&mut self, reply: &[u8]) -> Step<Option<Batch>> {
        match self {
            Self::Honest(party) => party.round(reply).unwrap(),
            Self::Corrupt(party) => party.round(reply).unwrap(),
        }
    }

    /// The message of the deposit as it leaves.
    pub fn last(&mut self, ch: &Channel, message: Vec<u8>) -> Vec<u8> {
        match self {
            Self::Honest(party) => party.last(ch, message),
            Self::Corrupt(party) => party.last(ch, message),
        }
    }
}

fn point<F: Scalar>(place: usize) -> F {
    F::small(place as i64 + 1)
}

impl World {
    pub fn new(signers: &[u8], corrupt: [usize; 2]) -> World {
        let mut run = run::World::new(5, Seeds::Fixed("builds"));
        let on = run.keygen(&mut Meter::new(5), &run.committee(signers.len(), 2, 0, 5), 0).ok().unwrap();
        let shares = run.nodes.into_iter().map(|node| node.share.unwrap()).collect();
        let honest = Vec::from_iter((0..5).filter(|i| !corrupt.contains(i))).try_into().unwrap();
        World { on, shares, signers: signers.to_vec(), corrupt, honest, slip: Fp::ZERO }
    }

    /// The Lagrange weight at 0 of a place among these places, and 0 outside them.
    pub fn weight<F: Scalar>(&self, among: &[usize], place: usize) -> F {
        let points = Vec::from_iter(among.iter().map(|&i| point::<F>(i)));
        among.iter().position(|&i| i == place).map_or(F::ZERO, |k| lagrange(&points, F::ZERO)[k])
    }

    /// The places of the signers.
    pub fn places(&self) -> Vec<usize> {
        self.signers.iter().map(|&i| i as usize - 1).collect()
    }

    /// A point of a shared value is the first weight times the value, plus the others times the corrupt points.
    pub fn split<F: Scalar>(&self, place: usize) -> Vec<F> {
        lagrange(&[F::ZERO, point(self.corrupt[0]), point(self.corrupt[1])], point(place))
    }

    /// The part of the points at a place that the corrupt points fix.
    pub fn known<F: Scalar>(&self, place: usize, corrupt: [&[F]; 2]) -> Vec<F> {
        let by = self.split::<F>(place);
        corrupt[0].iter().zip(corrupt[1]).map(|(&x, &y)| by[1] * x + by[2] * y).collect()
    }

    /// Moves entries of the deal, so that the target's points of these kept values are multiples of the values. A dealing
    /// gives three values, and each party takes one entry for it. The entries of the honest parties are solved for. A
    /// cheater's entry puts its first point on the moved polynomial, and the call gives its moves for the other two.
    fn solve<F: Scalar>(
        &self,
        deal: &Field,
        (start, reply): (usize, &mut Reply),
        points: [&[F]; 2],
        values: Range<usize>,
        target: usize,
    ) -> [Vec<(usize, F)>; 2] {
        let (known, share) = (self.known(target, points), self.split::<F>(target)[0]);
        let power = |j: usize, n: usize| powers(point::<F>(deal.sources(j)[0]), 3)[n % 3];
        let unit = |j: usize, i: usize| F::small(i64::from(i == j));
        let factor = |j, n| (share * self.weight::<F>(&self.honest, j) - unit(j, target)) * power(j, n);
        let (mut entries, mut moves) = (vec![vec![]; 5], [vec![], vec![]]);
        for g in values.start / 3..values.end.div_ceil(3) {
            let (mut system, due) = (System::new(3), (3 * g..3 * g + 3).filter(|n| values.contains(n)));
            system.add(due.map(|n| [&self.honest.map(|j| factor(j, n))[..], &[known[n]]].concat()).collect());
            for j in [target].into_iter().chain(self.honest.into_iter().filter(|&j| j != target)) {
                if system.rank() < 3 {
                    system.add(vec![[&self.honest.map(|i| unit(i, j))[..], &[F::ZERO]].concat()]);
                }
            }
            let by = system.solve_from(0).unwrap();
            (0..3).for_each(|k| entries[self.honest[k]].push((g, by[k])));
            for (c, moves) in self.corrupt.into_iter().zip(&mut moves) {
                let at = lagrange(&self.honest.map(point::<F>), point(c));
                let moved = |n| (0..3).fold(F::ZERO, |x, k| x + at[k] * power(self.honest[k], n) * by[k]);
                entries[c].push((g, moved(3 * g)));
                moves.extend((3 * g + 1..3 * g + 3).map(|n| (n, moved(n) - power(c, n) * moved(3 * g))));
            }
        }
        let count = points[0].len().div_ceil(3);
        entries.iter().zip(&mut reply.private).for_each(|(by, own)| add(own, start, count, by));
        moves
    }

    /// Steers the MAC key of v at the target, and if all signers are honest also the part of the MAC key of w that meets
    /// its second ring element. With 8, 20 or 32 attempts the four coefficients of the first key lie in two
    /// dealings, two in each, after one mask. The plays take these sizes, since the steering fails at some others.
    fn steer(&self, task: &Task, session: Digest, fields: &[Field], reply: &mut Reply, target: usize) {
        let ([p, q], start) = (mac_keys(task), len(&fields[0].entry[0]));
        let deal = Deal { kept: true, counts: [p + task.extra[0] + D, q + task.extra[1] + DQ] };
        let [x, y] = self.corrupt.map(|c| {
            let mut ch = Channel::new(task.group.clone(), c, placed(&self.shares[c], &task.group));
            ch.session = session;
            ch.derive_session_keys();
            let landed = Landed::cut(fields.to_vec(), &task.group, c, &reply.to(c)).unwrap();
            deal.take(&ch, &deal.send(&ch).0, &landed, 1)
        });
        let (next, more) = (start + fields[1].entry[0][0].len(), usize::from(self.places() == self.honest));
        let [a, b] = self.solve(&fields[1], (start, reply), [&x.0, &y.0], p..p + 4, target);
        let [c, d] =
            self.solve(&fields[1], (next, reply), [&x.1, &y.1], q + 256..q + 256 + 256 * more, target);
        MOVES
            .lock()
            .unwrap()
            .extend([(session, self.corrupt[0], (a, c)), (session, self.corrupt[1], (b, d))]);
    }

    /// A batch on the draws with this number.
    pub fn batch(&self, attempts: usize, draw: u64, sealed: bool, target: Option<usize>) -> Made {
        let inner = committee::batch(&self.on, &[1, 2, 3, 4, 5], &self.signers, attempts, 0, 0).unwrap();
        let seed = |purpose, i| Seeds::Fixed("builds").get(purpose, i, 6 * draw + target.unwrap_or(5) as u64);
        let party = |i: usize| {
            // After a slip the cheaters put their points on the polynomial through the honest entries, which the
            // coordinator reads first. This shift gives the same messages.
            let mut share = committee::read_share(&self.shares[i].write()).unwrap();
            share.mod_p[0] =
                share.mod_p[0] + lagrange(&self.honest.map(point::<Fp>), point(i))[1] * self.slip;
            if self.corrupt.contains(&i) {
                let (party, message) = start(&share, &inner, &seed("batch", i), sealed);
                return (Party::Corrupt(party), Some(message));
            }
            let (party, message) = start(&share, &inner, &seed("batch", i), sealed);
            (Party::Honest(party), Some(message))
        };
        let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..5).map(party).unzip();
        let task = if sealed { sealed_task(inner) } else { inner };
        let mut desk: Preparing =
            Preparing::start_on(&self.on, task.clone(), [0, 1].map(|i| seed("salt", i))).0;
        let mut chain = Chain::new(sealed);
        loop {
            let (fields, round, mut opened) =
                (desk.channel().fields().to_vec(), desk.channel().round, Opened::default());
            if chain.encrypts() {
                opened = chain.open(&task.group, &task.group.old, &[], &messages).ok().unwrap();
                messages = opened.messages.clone();
            }
            let (mut reply, done) = match desk.round(&messages).ok().unwrap() {
                Turn::Reply(reply) => (reply, None),
                Turn::Done(batch, reply) => (reply, Some(batch)),
            };
            let session = desk.channel().session;
            if let (2, Some(target)) = (round, target) {
                self.steer(&task, session, &fields, &mut reply, target);
            }
            let reply = &chain.wrap(&session, &opened, reply);
            let steps = std::thread::scope(|s| {
                let all = parties.iter_mut().enumerate().map(|(i, p)| s.spawn(move || p.round(&reply.to(i))));
                Vec::from_iter(Vec::from_iter(all).into_iter().map(|step| step.join().unwrap()))
            });
            let (held, sent): (Vec<_>, _) = steps
                .into_iter()
                .map(|step| match step {
                    Step::Send(message) => (None, Some(message)),
                    Step::Done(batch, message) => (batch, Some(message)),
                })
                .unzip();
            messages = sent;
            if let Some(mut desk) = done {
                desk.ch.view = if sealed { chain.view } else { desk.ch.view };
                return Made { desk, held: held.into_iter().flatten().collect(), parties, chain };
            }
        }
    }
}
