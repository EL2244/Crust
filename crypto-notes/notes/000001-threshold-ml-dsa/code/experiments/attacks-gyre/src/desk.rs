//! A coordinator in the adversary's hand. It reads and writes messages, and holds no secret of an honest party.
use super::check::{CHECK_VALUES, END_VALUES, LAST_VALUES};
use super::circuit::{Attempt, Ready, SLOTS, attempt_values};
use super::deal::Shape;
use super::field::{Shares, is_non_residue, pow, roots};
use super::finish::{self, Challenge, DIGIT_VALUES, MASK_VALUES, RESPONSE_VALUES};
use super::hash::{self, Digest, Seed};
use super::member::shape_of;
use super::message::*;
use super::online::{mu_of, request};
use super::poly::{combine, weights};
use super::task::{ID_SIG_BYTES, Kind, Task};
use super::wire::{numbers, packed, packed_len, place, put_parties, unpack};
use super::work::{Work, rounds};
use super::world::{Process, World};
use crate::algebra::{key_by_test, signs};
use mldsa::Poly;
use mldsa::ring::{add, mul, sub};

/// Replies by party.
pub type Replies = Vec<(u32, Vec<u8>)>;

/// The values at a point of the polynomials through these vectors.
pub fn at(point: u32, vectors: &[(u32, Vec<u32>)]) -> Vec<u32> {
    let points: Vec<_> = vectors.iter().map(|v| v.0).collect();
    let shares: Vec<_> = vectors.iter().map(|v| Shares(v.1.clone())).collect();
    combine(&weights(&points, point), &shares, vectors[0].1.len()).0.clone()
}

/// A request for all blocks of m members from one group of 2f + 1.
pub fn ask(group: &[u32], m: usize) -> Vec<u8> {
    let mut out = Vec::new();
    put_parties(&mut out, group);
    put_parties(&mut out, &numbers(m));
    out
}

/// All values that fill the bytes from place at.
pub fn values(bytes: &[u8], at: usize) -> Vec<u32> {
    unpack(bytes, at, (bytes.len() - at) * 8 / 23).unwrap()
}

/// The list and the dealings of a batch.
#[derive(Clone)]
pub struct Batch {
    /// The task.
    pub task: Task,
    /// The shape, with the batch's name.
    pub shape: Shape,
    /// The body of the first message.
    pub start: Vec<u8>,
    /// The answers to it.
    pub deals: Replies,
    /// The seal set, which sealed rounds of the variant add to a request.
    pub seal: Vec<u32>,
    /// How a member's parts are read from its reply.
    pub read: fn(&Side, u32, &[u8]) -> Vec<u32>,
}

/// The body of a first message that lists these hellos, with no objection.
pub fn list(hellos: &[(u32, &[u8])]) -> Vec<u8> {
    let mut out = Vec::new();
    put_parties(&mut out, &hellos.iter().map(|h| h.0).collect::<Vec<_>>());
    hellos.iter().for_each(|h| out.extend_from_slice(h.1));
    out
}

impl Batch {
    /// Lists these processes, which rise by party, and takes their dealings. None if one refuses the list.
    pub fn start(world: &mut World, task: &Task, processes: &mut [Process]) -> Option<Batch> {
        let start = list(&processes.iter().map(|p| (p.party, &p.hello[..])).collect::<Vec<_>>());
        Batch::start_on(world, task, start, processes)
    }

    /// The same on a first message that the play has formed.
    pub fn start_on(
        world: &mut World,
        task: &Task,
        start: Vec<u8>,
        processes: &mut [Process],
    ) -> Option<Batch> {
        let deal = |p: &mut Process| Some((p.party, world.send(p, START, &start)?));
        let deals = processes.iter_mut().map(deal).collect::<Option<_>>()?;
        let (shape, seal) = (shape_of(task, &start)?, Vec::new());
        Some(Batch { task: task.clone(), shape, start, deals, seal, read: |_, _, reply| values(reply, 1) })
    }

    fn deal(&self, dealer: u32) -> &[u8] {
        &self.deals.iter().find(|deal| deal.0 == dealer).unwrap().1
    }

    /// A dealer's header with its signature.
    pub fn header(&self, dealer: u32) -> &[u8] {
        &self.deal(dealer)[1..1 + self.shape.header_len() + ID_SIG_BYTES]
    }

    /// A dealer's parcel for a member.
    pub fn parcel(&self, dealer: u32, to: u32) -> &[u8] {
        let before = self.shape.listed.iter().take_while(|&&party| party < to);
        let from =
            1 + self.header(dealer).len() + before.map(|&p| self.shape.parcel_len(dealer, p)).sum::<usize>();
        &self.deal(dealer)[from..from + self.shape.parcel_len(dealer, to)]
    }

    /// The body of the test for a member, without its request.
    pub fn test(&self, dealers: &[u32], to: u32) -> Vec<u8> {
        let mut out = Vec::new();
        put_parties(&mut out, dealers);
        dealers.iter().for_each(|&dealer| out.extend_from_slice(self.header(dealer)));
        dealers.iter().for_each(|&dealer| out.extend_from_slice(self.parcel(dealer, to)));
        out
    }

    /// The rows and the mask that a dealer with this seed dealt, at a point.
    pub fn dealt(&self, dealer: u32, seed: &Seed, point: u32) -> Vec<u32> {
        let (shape, session) = (&self.shape, &self.shape.session);
        let stream =
            |to| hash::points(&hash::dealt_key(seed, session, dealer, to), session, dealer, to, shape.len);
        at(
            point,
            &shape
                .seeded_parties(dealer)
                .into_iter()
                .map(|to| (to, stream(to).0.clone()))
                .collect::<Vec<_>>(),
        )
    }
}

/// What the circuit of one attempt keeps, if it runs in the clear on this tape and takes these opened values. A tape
/// with the true values for bits gives the true xi, whatever its other values are.
pub fn in_clear(task: &Task, tape: &[u32], sums: &[Vec<u32>]) -> Ready {
    let mut tape = tape.to_vec();
    tape.resize(attempt_values(task.form), 0);
    let mut attempt = Attempt::new(task.form, Shares(tape));
    for round in &sums[..10] {
        assert!(attempt.take(&task.sharing.as_ref().unwrap().key.stock.a, round));
    }
    attempt.ready()
}

/// What one set of attempts showed.
pub struct Shown {
    /// The challenges.
    pub challenges: Vec<Challenge>,
    /// psi and psi' of each attempt.
    pub responses: Vec<u32>,
    /// The shares of these that left.
    pub shares: Vec<(u32, Vec<u32>)>,
    /// The packed mask of the first accepted attempt, if f + 1 shares of it left.
    pub mask: Option<Vec<u32>>,
}

/// Processes that the coordinator keeps on one sequence of messages, at most one for each party.
pub struct Side {
    /// The batch.
    pub batch: Batch,
    /// The dealers, who are the members.
    pub members: Vec<u32>,
    /// The processes, rising by party.
    pub processes: Vec<Process>,
    /// The group that is asked for parts.
    pub group: Vec<u32>,
    /// The transcript hash as the specification forms it from these messages.
    pub view: Digest,
    /// The sums that were sent, round by round.
    pub sums: Vec<Vec<u32>>,
    /// The replies to the last message.
    pub replies: Replies,
    /// The opened value D of each ready attempt.
    pub d: Vec<Vec<u32>>,
    /// The first attempt that is not spent.
    pub first: usize,
    /// mu of the last message.
    pub mu: [u8; 64],
    shadow: Option<Work>,
}

impl Side {
    /// Sends the test with these dealers, and asks the group for the parts of the first round.
    pub fn test(
        world: &mut World,
        batch: &Batch,
        dealers: &[u32],
        group: &[u32],
        processes: Vec<Process>,
    ) -> Side {
        let task = &batch.task;
        let attempts = task.attempts_with(batch.shape.listed.len(), dealers.len());
        let shadow =
            (task.kind != Kind::Reshare).then(|| Work::new(task, attempts, &vec![0; task.work_values()], 0));
        let view =
            task.first_view(&batch.shape.session, &batch.test(dealers, dealers[0]), batch.shape.header_len());
        let mut side = Side {
            batch: batch.clone(),
            members: dealers.to_vec(),
            processes,
            group: group.to_vec(),
            view,
            sums: Vec::new(),
            replies: Vec::new(),
            d: Vec::new(),
            first: 0,
            mu: [0; 64],
            shadow,
        };
        side.send(world, TEST, |side, to| [side.batch.test(dealers, to), side.request(true)].concat());
        side
    }

    /// The request for parts to the group.
    fn request(&self, sealed: bool) -> Vec<u8> {
        let mut out = ask(&self.group, self.members.len());
        if sealed && !self.batch.seal.is_empty() {
            put_parties(&mut out, &self.batch.seal);
        }
        out
    }

    /// A batch that lists all these processes, takes them as dealers and asks the first 2f + 1 for parts.
    pub fn open(world: &mut World, task: &Task, mut processes: Vec<Process>) -> Option<Side> {
        let batch = Batch::start(world, task, &mut processes)?;
        let all = batch.shape.listed.clone();
        Some(Side::test(world, &batch, &all, &all[..2 * batch.shape.f + 1], processes))
    }

    /// A second side at the same place, with these processes and the replies of their parties.
    pub fn fork(&self, processes: Vec<Process>, group: &[u32]) -> Side {
        let task = &self.batch.task;
        let shadow = self.shadow.as_ref().map(|_| {
            let attempts = task.attempts_with(self.batch.shape.listed.len(), self.members.len());
            let mut work = Work::new(task, attempts, &vec![0; task.work_values()], 0);
            for round in &self.sums {
                work.ask();
                work.take(task, round);
            }
            work
        });
        let here = |reply: &&(u32, Vec<u8>)| processes.iter().any(|p| p.party == reply.0);
        Side {
            batch: self.batch.clone(),
            members: self.members.clone(),
            group: group.to_vec(),
            sums: self.sums.clone(),
            replies: self.replies.iter().filter(here).cloned().collect(),
            d: self.d.clone(),
            processes,
            shadow,
            ..*self
        }
    }

    /// Takes the processes of these parties off the side.
    pub fn part(&mut self, parties: &[u32]) -> Vec<Process> {
        self.processes.extract_if(.., |p| parties.contains(&p.party)).collect()
    }

    /// The process of a party.
    pub fn process(&mut self, party: u32) -> &mut Process {
        self.processes.iter_mut().find(|p| p.party == party).unwrap()
    }

    /// Sends one message to each process, and keeps the replies of those that take it. It gives their count.
    pub fn send(&mut self, world: &mut World, kind: u8, body: impl Fn(&Side, u32) -> Vec<u8>) -> usize {
        let bodies: Vec<_> = self.processes.iter().map(|p| body(self, p.party)).collect();
        let reply = |(p, body): (&mut Process, Vec<u8>)| Some((p.party, world.send(p, kind, &body)?));
        self.replies = self.processes.iter_mut().zip(bodies).filter_map(reply).collect();
        self.replies.len()
    }

    /// The last replies of this kind.
    pub fn replies_of(&self, kind: u8) -> Replies {
        self.replies.iter().filter(|reply| reply.1[0] == kind).cloned().collect()
    }

    /// The parts in the last replies.
    pub fn parts(&self) -> Vec<(u32, Vec<u32>)> {
        let sent = self.replies_of(PARTS).into_iter().filter(|reply| self.group.contains(&reply.0));
        sent.map(|reply| (reply.0, (self.batch.read)(self, reply.0, &reply.1))).collect()
    }

    /// The sum of the parts, if the whole group has sent them.
    pub fn total(&self) -> Option<Vec<u32>> {
        let parts = self.parts();
        (parts.len() == self.group.len()).then_some(())?;
        Some((0..parts[0].1.len()).map(|v| parts.iter().fold(0, |sum, part| add(sum, part.1[v]))).collect())
    }

    /// Asks another group for the parts of the same round.
    pub fn again(&mut self, world: &mut World, group: &[u32]) {
        self.group = group.to_vec();
        self.send(world, AGAIN, |side, _| side.request(true));
    }

    /// Sends the sums of a round, and asks the group for the parts of the next.
    pub fn sums(&mut self, world: &mut World, sums: &[u32]) {
        let (body, task) = (packed(sums), &self.batch.task);
        self.view = hash::view(&self.view, SUMS, &body);
        if let Some(work) = &mut self.shadow {
            work.ask();
            work.take(task, sums);
            if work.taken() == rounds(task.kind) || work.live() == 0 {
                self.d = work.ready().iter().map(|ready| ready.d.clone()).collect();
                self.shadow = None;
            }
        }
        if self.shadow.is_none() {
            self.view = hash::view(&self.view, CHALLENGE, &packed(&hash::challenge(&self.view)));
        }
        self.sums.push(sums.to_vec());
        self.send(world, SUMS, |side, _| [&body[..], &side.request(sums.len() != LAST_VALUES)].concat());
    }

    /// Rounds of products and folds up to the echo. The call may change the sums of the round with this number, from 0.
    pub fn multiply(&mut self, world: &mut World, mut lie: impl FnMut(usize, &mut Vec<u32>)) {
        while let Some(mut sums) = self.total() {
            lie(self.sums.len(), &mut sums);
            self.sums(world, &sums);
        }
    }

    /// The tags for a member that end these replies, as a list.
    pub fn tags(&self, replies: &Replies, to: u32) -> Vec<u8> {
        let from: Vec<_> = replies.iter().filter(|reply| reply.0 != to).collect();
        let mut out = Vec::new();
        put_parties(&mut out, &from.iter().map(|reply| reply.0).collect::<Vec<_>>());
        for (sender, bytes) in from {
            let slot = place(&self.members, to) - (to > *sender) as usize;
            out.extend_from_slice(&bytes[bytes.len() - 32 * (self.members.len() - 1 - slot)..][..32]);
        }
        out
    }

    /// Relays the tags of an echo. It gives the count of processes that go on.
    pub fn echo(&mut self, world: &mut World) -> usize {
        let tags = self.replies_of(TAGS);
        self.view = hash::view(&self.view, ECHOED, &[]);
        self.send(world, ECHOED, |side, to| side.tags(&tags, to))
    }

    /// The vectors of n shares in the last replies of this kind.
    pub fn shares(&self, kind: u8, n: usize) -> Vec<(u32, Vec<u32>)> {
        self.replies_of(kind).iter().map(|reply| (reply.0, unpack(&reply.1, 1, n).unwrap())).collect()
    }

    /// The body of an opening: the vectors of the base, and then the tags that end these replies.
    pub fn opening(&self, base: &[(u32, Vec<u32>)], replies: &Replies, to: u32) -> Vec<u8> {
        let mut out = Vec::new();
        put_parties(&mut out, &base.iter().map(|v| v.0).collect::<Vec<_>>());
        base.iter().for_each(|v| out.extend(packed(&v.1)));
        out.extend(self.tags(replies, to));
        out
    }

    /// A true opening of the n values of which shares left last. None if f or fewer vectors left.
    pub fn relay(&mut self, world: &mut World, n: usize) -> Option<Vec<u32>> {
        let (f, shares, replies) = (self.batch.shape.f, self.shares(SHARES, n), self.replies_of(SHARES));
        let opened = at(0, shares.get(..f + 1)?);
        self.view = hash::view(&self.view, OPENED, &packed(&opened));
        self.send(world, OPENED, |side, to| {
            let base: Vec<_> = shares.iter().filter(|v| v.0 != to).take(f).cloned().collect();
            side.opening(&base, &replies, to)
        });
        Some(opened)
    }

    /// True sums from here on, the echo and the ends. It gives the count of processes that lock.
    pub fn lock(&mut self, world: &mut World) -> usize {
        self.multiply(world, |_, _| {});
        let count = self.echo(world);
        if self.batch.task.kind == Kind::Reshare {
            return count;
        }
        self.relay(world, END_VALUES).map_or(0, |_| self.replies.len() - self.replies_of(COMPLAINT).len())
    }

    /// The callers approve a message, and the processes echo it. It gives the count of echoes.
    pub fn ask_to_sign(&mut self, world: &mut World, context: &[u8], message: &[u8]) -> usize {
        self.processes.iter_mut().for_each(|p| _ = world.approve(p, context, message));
        let body = request(context, message).unwrap();
        self.mu = mu_of(&self.batch.task.sharing.as_ref().unwrap().key, &body);
        self.view = hash::view(&self.view, SIGN, &body);
        self.send(world, SIGN, |_, _| body.clone())
    }

    /// The count of attempts in the next set.
    pub fn set_size(&self) -> usize {
        self.batch.task.at_once.min(self.d.len() - self.first)
    }

    /// Opens the digits of the next set, of which shares have left, and gives the challenges.
    pub fn challenges(&mut self, world: &mut World) -> Option<Vec<Challenge>> {
        let digits = self.relay(world, self.set_size() * DIGIT_VALUES)?;
        let each = digits.chunks(DIGIT_VALUES).enumerate();
        Some(each.map(|(k, digits)| finish::challenge(&self.mu, &self.d[self.first + k], digits)).collect())
    }

    /// One set of attempts with short masks, from the shares of its digits on.
    pub fn finish(&mut self, world: &mut World) -> Option<Shown> {
        let (size, challenges) = (self.set_size(), self.challenges(world)?);
        let shares = self.shares(SHARES, size * RESPONSE_VALUES);
        let responses = self.relay(world, size * RESPONSE_VALUES)?;
        self.first += size;
        let masks = self.shares(MASK, MASK_VALUES);
        if !masks.is_empty() {
            self.view = hash::view(&self.view, SIGNED, &[]);
        }
        let mask = masks.get(..self.batch.shape.f + 1).map(|shares| at(0, shares));
        Some(Shown { challenges, responses, shares, mask })
    }

    /// An approved message, up to the verdict on the first set of attempts.
    pub fn sign(&mut self, world: &mut World, context: &[u8], message: &[u8]) -> Option<Shown> {
        self.ask_to_sign(world, context, message);
        self.echo(world);
        self.finish(world)
    }

    /// Calls for votes.
    pub fn vote(&mut self, world: &mut World) -> Replies {
        self.send(world, VOTE, |_, _| Vec::new());
        self.replies_of(TAGS)
    }

    /// Relays these votes, and gives the seeds that are shown.
    pub fn disclose(&mut self, world: &mut World, votes: &Replies) -> Vec<(u32, Seed)> {
        self.send(world, VOTED, |side, to| side.tags(votes, to));
        self.replies_of(SEED).iter().map(|reply| (reply.0, reply.1[1..].try_into().unwrap())).collect()
    }
}

/// The key from the response of the first attempt, if the values at 0 of f + 1 dealers are known. Each row then has
/// one known relation among values that are known up to their signs.
pub fn key_from_dealings(side: &Side, dealt: &[(u32, Vec<u32>)], psi: &[u32], c: &Poly) -> Option<Vec<u32>> {
    let width = side.members.len() - side.batch.shape.f;
    let mut relation = vec![1];
    for &hidden in side.members.iter().filter(|&&party| dealt.iter().all(|x| x.0 != party)) {
        let raised = [&[0][..], &relation].concat();
        relation =
            (0..raised.len()).map(|g| sub(raised[g], mul(hidden, *relation.get(g).unwrap_or(&0)))).collect();
    }
    assert_eq!(relation.len(), width);
    let at_point = |k: u32| (0..width).fold(0, |sum, g| add(sum, mul(relation[g], pow(k, g as u32))));
    let (root, mut bits) = (roots(&side.sums[0], 24 * SLOTS), vec![None; 24 * SLOTS]);
    assert!(root[..23 * SLOTS].iter().all(|&s| s != 0));
    for row in CHECK_VALUES.div_ceil(width)..(CHECK_VALUES + 23 * SLOTS).div_ceil(width) {
        let (from, right) = (row * width - CHECK_VALUES, dealt.iter().map(|x| mul(at_point(x.0), x.1[row])));
        let known = [&relation[..], &[right.fold(0, add)]].concat();
        if let [choice] = signs(&root[from..from + width], &[known])[..] {
            (0..width).for_each(|g| bits[from + g] = Some(choice >> g & 1));
        }
    }
    let kept: Vec<_> = (0..SLOTS).filter(|&s| is_non_residue(side.sums[2][s])).collect();
    key_by_test(psi, c, |j, xi| (0..23).all(|i| bits[23 * kept[j] + i].is_none_or(|bit| bit == xi >> i & 1)))
}

/// The place in a reply at which the tags start, after n shares.
pub fn tags_at(n: usize) -> usize {
    1 + packed_len(n)
}
