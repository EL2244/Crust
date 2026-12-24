//! Recorded batches of majority and helped Moulin, with or without the sealed layer, and replays on changed replies.
use mldsa::ring::from_signed;
use moulin_core::field::Fp;
use moulin_core::hash::{Digest, g, g_under};
use moulin_core::pack::{Vector, len, read_values, write_values};
use moulin_core::shamir::Fit;
use moulin_helped::deposit::Ready;
use moulin_majority::channel::chained;
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::{Preparing, Turn};
use moulin_majority::group::Group;
use moulin_majority::sealed::{HASH, MARK, Prepare, Source, ZEROS, sealed_task};
use moulin_majority::sign::Batch;
use moulin_majority::suite::{PRIVATE, VIEW_STREAM};
use moulin_majority::wire::{Cut, Field, Reply, Route, reply};
use moulin_majority::{Abort, Step, prepare};
use resets::algebra::forge;
use resets::{Forgery, source};

pub type Helped = moulin_helped::sealed::Prepare;

/// A key, with the shares of the parties 1 to N at the places 0 to N - 1.
pub struct World {
    pub on: Shared,
    pub shares: Vec<Share>,
    pub sealed: bool,
    /// Whether a changed private part leaves under the old list of hashes.
    pub old_list: bool,
}

/// A party's side of a batch in either crate.
pub trait Party: Sized {
    type Ready;
    fn start(share: &Share, task: &[u8], source: &Source) -> (Self, Vec<u8>);
    fn unsealed(share: &Share, task: &[u8], seed: &[u8; 64]) -> (Self, Vec<u8>);
    fn round(&mut self, reply: &[u8]) -> Result<Step<Option<Self::Ready>>, Abort>;
    fn disclose(self) -> Option<Vec<u8>>;
}

macro_rules! party {
    ($party:ty, $ready:ty, $sealed:expr, $unsealed:expr) => {
        impl Party for $party {
            type Ready = $ready;
            fn start(share: &Share, task: &[u8], source: &Source) -> (Self, Vec<u8>) {
                $sealed(share, task, source).unwrap()
            }
            fn unsealed(share: &Share, task: &[u8], seed: &[u8; 64]) -> (Self, Vec<u8>) {
                $unsealed(share, task, seed).unwrap()
            }
            fn round(&mut self, reply: &[u8]) -> Result<Step<Option<$ready>>, Abort> {
                <$party>::round(self, reply)
            }
            fn disclose(self) -> Option<Vec<u8>> {
                <$party>::disclose(self)
            }
        }
    };
}
party!(Prepare, Batch, Prepare::start, |s, t, x| {
    prepare::Prepare::start(s, t, x).map(|(p, m)| (Prepare::unsealed(p), m))
});
party!(Helped, Ready, Helped::start, Helped::unsealed);

/// A round with its fields, the message of each place as it came and as it opened, and the reply inside the layer.
#[derive(Clone, Default)]
pub struct Round {
    pub fields: Vec<Field>,
    pub wire: Vec<Vec<u8>>,
    pub sent: Vec<Vec<u8>>,
    pub reply: Reply,
}

/// What the coordinator holds of a batch. Round r of the specification is at place r - 1.
#[derive(Clone)]
pub struct Record {
    pub task: Task,
    pub rounds: Vec<Round>,
}

/// A ready batch at the coordinator and at each holder, with the holders' last messages.
pub struct Made<P: Party> {
    pub record: Record,
    pub desk: Batch,
    pub held: Vec<P::Ready>,
    pub last: Vec<Option<Vec<u8>>>,
}

/// Processes that ran on changed replies, with their last steps and their transcript hash.
pub struct Branch<P: Party> {
    pub all: Vec<(usize, P)>,
    pub steps: Vec<Step<Option<P::Ready>>>,
    pub view: Digest,
}

/// Changes the opened messages of the last round of a record, which has no reply yet.
pub type Cheat<'a> = dyn FnMut(&Record, &mut [Vec<u8>]) + 'a;

/// The sum of the tags for place i in sealed messages.
fn tags_for(wire: &[Vec<u8>], i: usize) -> Vec<u8> {
    let mut sum = vec![0; MARK];
    for (j, message) in wire.iter().enumerate().filter(|&(j, _)| j != i) {
        let tag = &message[MARK * (i - usize::from(i > j))..][..MARK];
        sum.iter_mut().zip(tag).for_each(|(x, y)| *x ^= y);
    }
    sum
}

/// The sealed message of place i, if the tags in these messages open it. A last message also holds hashes of the tags
/// that it expects, and their sum is tried too.
pub fn open(
    label: &str,
    on: &Digest,
    group: &Group,
    wire: &[Vec<u8>],
    i: usize,
    last: bool,
) -> Option<Vec<u8>> {
    let (head, others, mut hashes) =
        (MARK * (wire.len() - 1), if last { wire.len() - 1 } else { 0 }, vec![0; MARK]);
    let sealed = wire[i].get(head + HASH * others..)?;
    (0..MARK * others).for_each(|k| hashes[k % MARK] ^= wire[i][head + HASH * (k / MARK) + k % MARK]);
    [tags_for(wire, i), hashes].iter().find_map(|key| {
        let mut body = vec![0; sealed.len()];
        g_under(key, label, &[on, &group.number(i)]).fill(&mut body);
        body.iter_mut().zip(sealed).for_each(|(x, y)| *x ^= y);
        body.starts_with(&[0; ZEROS]).then(|| body.split_off(ZEROS))
    })
}

impl World {
    fn start<P: Party>(&self, task: &Task, place: usize, draw: u64) -> (P, Vec<u8>) {
        let (share, task, seed) = (&self.shares[place], task.write(), source("moulin-majority", place, draw));
        let hedged = Source::new(&seed, &source("hedge", place, 0), 0);
        if self.sealed { P::start(share, &task, &hedged) } else { P::unsealed(share, &task, &seed) }
    }

    /// The reply of round r as it leaves, on the tags in these messages. The transcript hash moves on.
    fn wrap(&self, task: &Task, r: usize, mut reply: Reply, wire: &[Vec<u8>], view: &mut Digest) -> Reply {
        let mut list = Vec::new();
        for j in 0..if self.sealed { reply.private.len() } else { 0 } {
            reply.private[j].extend(if r >= 3 { tags_for(wire, j) } else { Vec::new() });
            list.extend(g(PRIVATE, &[&reply.private[j]]).bytes::<HASH>());
        }
        reply.private.iter_mut().for_each(|own| own.extend(&list));
        *view = chained(&if r == 1 { task.session(&reply.common) } else { *view }, &reply.common, &list);
        reply
    }

    /// A batch under the coordinator's own code, on these draws. None if a test fails.
    pub fn batch<P: Party>(&self, task: &Task, draws: &[u64], cheat: &mut Cheat) -> Option<Made<P>> {
        let task = if self.sealed { sealed_task(task.clone()) } else { task.clone() };
        let mut desk: Preparing = Preparing::start_on(&self.on, task.clone(), [[1; 64], [2; 64]]).0;
        let (mut all, mut wire): (Vec<P>, Vec<_>) =
            (0..draws.len()).map(|i| self.start(&task, i, draws[i])).unzip();
        let (mut record, mut view) = (Record { task, rounds: Vec::new() }, [0; 64]);
        loop {
            let (fields, group, r) =
                (desk.channel().fields().to_vec(), desk.group(), record.rounds.len() + 1);
            let leaves = |i| fields[0].name == b"locked" && !group.holders.contains(&i);
            let opened = |i| open(VIEW_STREAM, &view, group, &wire, i, leaves(i)).unwrap();
            let mut sent =
                if self.sealed && r >= 3 { (0..wire.len()).map(opened).collect() } else { wire.clone() };
            record.rounds.push(Round {
                fields,
                wire: wire.clone(),
                sent: sent.clone(),
                reply: Reply::default(),
            });
            cheat(&record, &mut sent);
            let (reply, done) = match desk.round(&Vec::from_iter(sent.into_iter().map(Some))).ok()? {
                Turn::Reply(reply) => (reply, None),
                Turn::Done(batch, reply) => (reply, Some(batch)),
            };
            record.rounds[r - 1].reply = reply.clone();
            let reply = self.wrap(&record.task, r, reply, &wire, &mut view);
            all.truncate(desk.group().size());
            let steps = all.iter_mut().enumerate().map(|(i, p)| p.round(&reply.to(i)));
            let (steps, mut held) = (steps.collect::<Result<Vec<_>, _>>().ok()?, Vec::new());
            wire = Vec::from_iter(steps.iter().map(message));
            if let Some(mut batch) = done {
                held.extend(steps.into_iter().filter_map(ready));
                let opened = |i| open(VIEW_STREAM, &view, &batch.ch.group, &wire, i, true);
                let sealed = self.sealed && !wire[0].is_empty();
                let last =
                    (0..wire.len()).map(|i| if sealed { opened(i) } else { Some(wire[i].clone()) }).collect();
                batch.ch.view = view;
                return Some(Made { record, desk: batch, held, last });
            }
        }
    }

    /// A batch with no lie. The listed places draw anew, and all others repeat their first draw.
    pub fn honest<P: Party>(&self, task: &Task, fresh: &[usize]) -> Made<P> {
        let draws = Vec::from_iter((0..task.group.size()).map(|i| u64::from(fresh.contains(&i))));
        self.batch(task, &draws, &mut |_, _| {}).unwrap()
    }

    /// Starts the parties at these places anew on these draws, and hands them the first recorded replies, each through
    /// change. The messages of all other parties can only be replayed. None if a party refuses.
    pub fn branch<P: Party>(
        &self,
        record: &Record,
        running: &[(usize, u64)],
        replies: usize,
        change: impl Fn(usize, &mut Reply),
    ) -> Option<Branch<P>> {
        let start = |&(i, draw): &(usize, u64)| self.start::<P>(&record.task, i, draw);
        let (all, steps): (Vec<_>, Vec<_>) =
            running.iter().map(start).map(|(p, m)| (p, Step::Send(m))).unzip();
        let mut b = Branch { all: running.iter().map(|r| r.0).zip(all).collect(), steps, view: [0; 64] };
        for r in 1..=replies {
            let (round, group) = (&record.rounds[r - 1], &record.task.group);
            let (wire, mut inner) = (b.wire(round), round.reply.clone());
            if self.sealed && wire != round.wire && round.fields.iter().any(|f| f.route == Route::Echo) {
                let cut =
                    |i| Cut::message(&round.fields, i, &open(VIEW_STREAM, &b.view, group, &wire, i, false)?);
                let cuts = (0..wire.len()).map(cut).collect::<Option<Vec<_>>>()?;
                inner.private = reply(&round.fields, group, &cuts, &[vec![]], &[]).private;
            }
            let before = inner.private.clone();
            change(r, &mut inner);
            let after =
                if self.old_list { std::mem::replace(&mut inner.private, before) } else { Vec::new() };
            let mut outer = self.wrap(&record.task, r, inner, &wire, &mut b.view);
            outer.private.iter_mut().zip(after).for_each(|(x, y)| x[..y.len()].copy_from_slice(&y));
            b.steps = b.all.iter_mut().map(|(i, p)| p.round(&outer.to(*i)).ok()).collect::<Option<_>>()?;
        }
        Some(b)
    }

    /// What the coordinator reads of the last message of place me. Under the layer it tries the tags of the branch with
    /// those that the other parties sent in any recorded round.
    pub fn read<P: Party>(&self, record: &Record, b: &Branch<P>, me: usize) -> Option<Vec<u8>> {
        let opened = |round| open(VIEW_STREAM, &b.view, &record.task.group, &b.wire(round), me, false);
        let least = b.all.last().unwrap().0 + 1;
        if self.sealed {
            record.sealed(least).find_map(opened)
        } else {
            Some(b.wire(&record.rounds[0]).remove(me))
        }
    }

    /// A forgery, if these points of s1 and the shares of the corrupt places fix a short key.
    pub fn forge(&self, read: &[(usize, Vec<Fp>)], corrupt: &[usize]) -> Option<Forgery> {
        let own = corrupt.iter().map(|&c| (c, self.shares[c].mod_p.to_vec()));
        let (places, rows): (Vec<u8>, Vec<Vec<Fp>>) =
            own.chain(read.iter().cloned()).map(|(i, x)| (i as u8 + 1, x[..1_280].to_vec())).unzip();
        let s = Fit::at_zero(&places, places.len() - 1).open(&rows.concat())?;
        let short = s.iter().all(|x| x.centred().abs() <= 4);
        let s1 = |k: usize| std::array::from_fn(|i| from_signed(s[256 * k + i].centred() as i32));
        short.then(|| forge(self.on.key.bytes(), &std::array::from_fn(s1)))?
    }
}

impl<P: Party> Branch<P> {
    /// The last messages of the branch, beside the recorded ones of the others.
    fn wire(&self, round: &Round) -> Vec<Vec<u8>> {
        let mut wire = round.wire.clone();
        self.all.iter().zip(&self.steps).for_each(|((i, _), step)| wire[*i] = message(step));
        wire
    }
}

impl Record {
    /// The rounds from the third on in which so many parties or more sent.
    pub fn sealed(&self, least: usize) -> impl Iterator<Item = &Round> {
        self.rounds[2..].iter().filter(move |round| round.wire.len() >= least)
    }

    /// The share of the key less the mask, which a holder sends in the clear after the commit point.
    pub fn loaded(&self, place: usize) -> Vec<Fp> {
        let round = self.rounds.iter().find(|r| r.fields[0].name == b"load").unwrap();
        read_values(&round.sent[place][..len(&round.fields[0].entry[0])])
    }
}

/// The message of a step.
pub fn message<T>(step: &Step<T>) -> Vec<u8> {
    let (Step::Send(message) | Step::Done(_, message)) = step;
    message.clone()
}

/// The result of a step.
pub fn ready<T>(step: Step<Option<T>>) -> Option<T> {
    if let Step::Done(ready, _) = step { ready } else { None }
}

/// Adds to the values mod P that start at a byte.
pub fn add(bytes: &mut [u8], start: usize, count: usize, by: &[(usize, Fp)]) {
    let range = start..start + Vector::values(count).len();
    let mut x = read_values::<Fp>(&bytes[range.clone()]);
    by.iter().for_each(|&(i, e)| x[i] = x[i] + e);
    bytes[range].copy_from_slice(&write_values(&x));
}

/// A call on each item, side by side.
pub fn each<A: Sync, B: Send>(items: &[A], call: impl Fn(&A) -> B + Sync) -> Vec<B> {
    std::thread::scope(|s| {
        let running = Vec::from_iter(items.iter().map(|x| s.spawn(|| call(x))));
        running.into_iter().map(|t| t.join().unwrap()).collect()
    })
}
