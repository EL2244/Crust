//! A coordinator's side: it makes its keys in its shifts, announces each request ahead of finality, and
//! repairs attempts that silent or lying members hold up.

use super::kind::*;
use super::pipe::{self, Head};
use super::{ENTRY, Wire, enrolled, group, half, nonces, shape, shift, terms};
use crate::card::{self, Card, Terms, coordinator, on_header, statement};
use crate::ext::Work;
use crate::lead::Made;
use crate::signer::{Coins, Voter};
use crate::view::{Budget, Io, View};
use chain_core::committee::{faults, quorum};
use chain_core::{Digest, KEY, list};
use range_keys::coordinator::{
    Attempt, Checking, Counted, Fault, Key, Opened, Outcome, Planned, Stopped, lives, relay,
};
use range_keys::keygen::COMPLAINT;
use range_keys::shape::{SEED, TAG_LEN};
use range_keys::wire::get_values;
use range_keys::{Group, Shape, decode, label};
use std::collections::BTreeSet;
use std::sync::Arc;

/// Attempts in a row that end with no signature before a key is replaced.
const FAILED: u32 = 4;
/// Values in a share of a response.
const RESPONSE_LEN: usize = 1280;

enum Stage {
    Started,
    Greeted(Vec<u8>),
    Opened(Opened),
    Checking(Checking),
    Counted(Counted),
    Planned(Box<Planned>),
    Made(Box<Key>),
}

/// What the coordinator sends after a step.
enum Next {
    All(Vec<u8>),
    Each(Vec<Vec<u8>>),
}

/// The result of a step, with the members that it found false.
pub struct Turned {
    serial: u64,
    result: Option<(Stage, Next, Vec<u8>)>,
    named: Vec<u8>,
}

/// A session that makes a key.
struct Forming {
    serial: u64,
    born: u64,
    terms: Terms,
    shape: Shape,
    group: Option<Arc<Group>>,
    /// The state, which is away while a step runs, and the request whose replies are due.
    stage: Option<Stage>,
    kind: u64,
    replies: Vec<Option<Vec<u8>>>,
    /// The members who can still end the session with a share, and those whose replies are waited for.
    inside: Vec<bool>,
    expected: Vec<bool>,
    sent: u64,
    /// When the round closes without the missing replies. It is set once a quorum has replied.
    closes: Option<u64>,
    slack: u64,
    /// The last time at which members were given cause to begin their step.
    held: u64,
    read: Vec<bool>,
    /// Until when missing parcels are reported.
    reports: u64,
    relayed: u64,
    /// Parcels that receivers lack, by dealer and receiver, and when their dealers are left out.
    lacks: Vec<(usize, usize)>,
    /// The members who joined and have not yet reported missing parcels.
    may_lack: Vec<bool>,
    /// The parcels that have been read, by sender, dealer and receiver.
    supplied: BTreeSet<(usize, usize, usize)>,
    leaves: Option<u64>,
    left_out: Vec<u8>,
}

/// One attempt on one nonce.
struct Job {
    height: u64,
    index: usize,
    first: Vec<usize>,
    ready: Vec<u8>,
    /// What is known once the header is final.
    attempt: Option<(Digest, Attempt)>,
    echoes: Vec<Vec<u8>>,
    shares: Vec<Vec<u8>>,
    responses: Vec<Vec<u8>>,
    openings: Option<Vec<u8>>,
    heard: Vec<bool>,
    deadline: u64,
    repairs: u32,
    relayed: bool,
}

struct Live {
    serial: u64,
    born: u64,
    terms: Terms,
    group: Arc<Group>,
    key: Box<Key>,
    card: Digest,
    holders: Vec<bool>,
    next: usize,
    job: Option<Job>,
    /// The members who took part to the end, and how long a new session waits for their vouches.
    expected: Vec<bool>,
    read: Vec<bool>,
    rest: u64,
    /// Attempts in a row that were given up, and those that ended with no signature.
    missed: u32,
    failed: u32,
    /// The responses of the last repaired attempt, until they show who lied.
    audit: Option<(usize, Vec<Vec<u8>>)>,
    /// Whether a member that answers has no share.
    back: bool,
    /// Whether the key should be replaced, and whether it has been.
    worn: bool,
    replaced: bool,
}

pub struct Desk {
    me: usize,
    deployment: [u8; 32],
    forming: Option<Forming>,
    keys: Vec<Live>,
    strikes: Vec<u32>,
    barred: Vec<bool>,
    due: Option<(u64, Digest)>,
    tried: u32,
    stalls: u32,
    shifts: Budget,
    made: [Budget; 2],
    renewed: [Budget; 2],
    /// The first final height of this node and its time, which give the pace of the chain.
    began: Option<(u64, u64)>,
}

impl Desk {
    pub fn new(me: usize, n: usize, deployment: [u8; 32]) -> Self {
        let (strikes, barred, shifts, made) =
            (vec![0; n], vec![false; n], Budget::default(), Default::default());
        Self {
            me,
            deployment,
            forming: None,
            keys: Vec::new(),
            strikes,
            barred,
            due: None,
            tried: 0,
            stalls: 0,
            renewed: Default::default(),
            began: None,
            shifts,
            made,
        }
    }

    pub fn leads(&self, card: &Digest) -> bool {
        self.keys.iter().any(|live| live.card == *card)
    }

    pub fn barred(&self) -> Vec<usize> {
        (0..self.barred.len()).filter(|i| self.barred[*i]).collect()
    }

    pub fn deadline(&self) -> Option<u64> {
        let forming = self.forming.iter().filter(|f| f.stage.is_some()).map(|f| f.leaves.or(f.closes));
        let jobs = self.keys.iter().filter_map(|live| live.job.as_ref().filter(|job| job.attempt.is_some()));
        forming.flatten().chain(jobs.map(|job| job.deadline)).min()
    }

    pub fn finalized(&mut self, view: &View, height: u64, header: Digest, now: u64) {
        self.began.get_or_insert((height, now));
        if coordinator(view.n, height) == self.me {
            (self.due, self.tried) = (Some((height, header)), 0);
        }
        self.keys.retain(|live| live.terms.generation >= view.oldest() && (!live.replaced || live.busy()));
    }

    fn head(&self, serial: u64, kind: u64, about: u64) -> Head {
        Head { coordinator: self.me, serial, kind, about }
    }

    fn bar(&mut self, parties: &[u8]) {
        bar(&mut self.barred, self.me, parties);
    }

    /// A member has echoed a request.
    pub fn echoed(&mut self, from: usize, head: Head) {
        let live = self.keys.iter_mut().find(|live| live.serial == head.serial);
        if let Some(job) =
            live.and_then(|live| live.job.as_mut()).filter(|job| job.index as u64 == head.about)
        {
            job.heard[from] = true;
        }
    }

    pub fn take(
        &mut self,
        view: &View,
        voter: &impl Voter,
        from: usize,
        head: Head,
        body: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        if head.coordinator != self.me {
            return None;
        }
        if let Some(at) = self.keys.iter().position(|live| live.serial == head.serial) {
            return self.signing(view, voter, at, from, head, body, wire, io);
        }
        let forming = self.forming.as_mut().filter(|forming| forming.serial == head.serial)?;
        match (head.kind, &mut forming.stage, &forming.group) {
            (LACK, Some(Stage::Checking(_)), Some(group))
                if io.now <= forming.reports && std::mem::take(&mut forming.may_lack[from]) =>
            {
                // An honest receiver lacks the parcels of f dealers at most.
                for dealer in body.iter().take(group.f()).map(|i| usize::from(*i)).filter(|i| *i < view.n) {
                    if forming.lacks.contains(&(dealer, from)) {
                        continue;
                    }
                    forming.lacks.push((dealer, from));
                    wire.send([dealer], head.with(FETCH, from as u64), Vec::new(), io);
                }
                let parcel = 3 * forming.shape.values(group);
                let asked = |dealer| forming.lacks.iter().filter(|lack| lack.0 == dealer).count();
                let one = pipe::duration(parcel * (0..view.n).map(asked).max().unwrap_or(0));
                let all = (parcel * forming.lacks.len().min(group.f() * group.f())) as u64
                    / view.config.ranges.pace.max(1);
                forming.leaves = forming.leaves.max(Some(io.now + view.config.root_wait + one.max(all)));
            }
            (SUPPLY, Some(Stage::Checking(checking)), Some(group)) => {
                let (dealer, receiver) = ((head.about >> 8) as usize, (head.about & 0xff) as usize);
                // A dealer answers a report, and a receiver backs up to f complaints, once each.
                let asked = from == dealer && forming.lacks.contains(&(dealer, receiver));
                let own = forming.supplied.iter().filter(|(by, _, to)| (*by, *to) == (from, from));
                if (asked || from == receiver && own.count() < group.f())
                    && forming.supplied.insert((from, dealer, receiver))
                    && checking.supply(group, dealer + 1, receiver + 1, &body)
                    && asked
                {
                    forming.lacks.retain(|lack| *lack != (dealer, receiver));
                    forming.leaves = forming.leaves.filter(|_| !forming.lacks.is_empty());
                    forming.relayed += body.len() as u64;
                    let all = forming.relayed / view.config.ranges.pace.max(1);
                    forming.hold(io.now + all.max(pipe::duration(group.f() * body.len())));
                    wire.send([receiver], head.with(RELAY, dealer as u64), body, io);
                }
            }
            // One reply of each member is read in a round.
            (kind, Some(_), _)
                if kind == REPLY + forming.kind && !std::mem::replace(&mut forming.read[from], true) =>
            {
                let good = match forming.kind {
                    ENROL => enrolled(voter, &forming.terms, head.serial, from, &body),
                    VOUCH => voter.verify(
                        from,
                        &statement(card::VOUCH, &card::digest(&forming.card(view)?)),
                        &body,
                    ),
                    _ => true,
                };
                forming.replies[from] = (good && forming.inside[from]).then_some(body);
                if forming.kind == VOUCH {
                    return self.certify(view);
                }
            }
            (kind, ..) if kind > REPLY => forming.expected[from] = forming.inside[from],
            _ => {}
        }
        None
    }

    /// Ends a session once this node and f others have vouched. Later vouches add holders.
    fn certify(&mut self, view: &View) -> Option<Made> {
        let forming = self.forming.as_ref()?;
        let holders: Vec<bool> = forming.replies.iter().map(Option::is_some).collect();
        let who: Vec<usize> = (0..view.n).filter(|i| holders[*i]).take(faults(view.n) + 1).collect();
        if who.len() <= faults(view.n) || !holders[self.me] {
            return None;
        }
        let card = forming.card(view)?;
        let vouches = who.iter().filter_map(|i| forming.replies[*i].clone());
        let vouches = vouches.fold(list::encode_head(view.n, &who)?, |all, one| [all, one].concat());
        let Forming {
            serial, born, expected, read, sent, terms, group, stage: Some(Stage::Made(key)), ..
        } = self.forming.take()?
        else {
            return None;
        };
        self.keys.retain(|live| live.terms.generation != terms.generation || (!live.replaced && live.busy()));
        for live in self.keys.iter_mut().filter(|live| live.terms.generation == terms.generation) {
            live.job.take_if(|job| job.attempt.is_none());
            (live.worn, live.replaced) = (true, true);
        }
        let (digest, group) = (card::digest(&card), group?);
        self.keys.push(Live {
            serial,
            born,
            expected,
            read,
            rest: sent + 2 * view.config.root_wait,
            terms,
            group,
            key,
            card: digest,
            holders,
            next: 0,
            job: None,
            missed: 0,
            failed: 0,
            audit: None,
            back: false,
            worn: false,
            replaced: false,
        });
        Some(Made::Card { card, vouches })
    }

    fn signing(
        &mut self,
        view: &View,
        voter: &impl Voter,
        at: usize,
        from: usize,
        head: Head,
        body: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        let live = &mut self.keys[at];
        if head.kind == REPLY + VOUCH && !std::mem::replace(&mut live.read[from], true) {
            live.holders[from] = voter.verify(from, &statement(card::VOUCH, &live.card), &body);
        }
        if head.kind == GONE {
            (live.holders[from], live.back) = (false, true);
        }
        if let (RESPONSE, Some((index, responses))) = (head.kind, &mut live.audit)
            && *index as u64 == head.about
        {
            if responses[from].is_empty() && !body.is_empty() {
                if get_values(&body, RESPONSE_LEN).is_err() {
                    self.bar(&[from as u8 + 1]);
                    return None;
                }
                responses[from] = body;
                self.audit(at, io);
            }
            return None;
        }
        let job = live.job.as_mut().filter(|job| job.index as u64 == head.about)?;
        if head.kind == RESPONSE && from == self.me && body.is_empty() {
            return self.drive(view, at, wire, io);
        }
        // Each member's first echo, share and response stand. One that does not decode bars its sender.
        let (shares, repairing) = (SEED * (live.group.f() + 1), job.repairs > 0);
        let mut news = false;
        let (place, count, values) = match head.kind {
            SHARE if repairing || job.first.contains(&from) => (&mut job.shares[from], shares, &body[..]),
            RESPONSE if repairing || job.first.contains(&from) || from == self.me => {
                (&mut job.responses[from], RESPONSE_LEN, &body[..])
            }
            STATE if repairing => {
                let (echo, share) = body.split_at_checked(TAG_LEN * view.n)?;
                if job.echoes[from].is_empty() {
                    (job.echoes[from], job.heard[from], news) = (echo.to_vec(), true, true);
                }
                (&mut job.shares[from], shares, share)
            }
            _ => return None,
        };
        if place.is_empty() && !values.is_empty() {
            if get_values(values, count).is_err() {
                self.bar(&[from as u8 + 1]);
                return None;
            }
            (*place, news) = (values.to_vec(), true);
        }
        if news { self.drive(view, at, wire, io) } else { None }
    }

    /// Bars the senders of false responses, once 2f + 1 responses agree.
    fn audit(&mut self, at: usize, io: &mut Io<impl Coins>) {
        let live = &mut self.keys[at];
        let liars = live.audit.as_ref().and_then(|(_, rows)| liars(&live.group, rows, RESPONSE_LEN, io));
        if let Some(liars) = liars {
            live.audit = None;
            self.bar(&liars);
        }
    }

    /// Decodes what has come, and sends what follows from it.
    fn drive(&mut self, view: &View, at: usize, wire: &mut Wire, io: &mut Io<impl Coins>) -> Option<Made> {
        let live = &mut self.keys[at];
        let (group, job) = (&live.group, live.job.as_mut()?);
        let (header, attempt) = job.attempt.as_mut()?;
        let head = Head { coordinator: self.me, serial: live.serial, kind: OPENED, about: job.index as u64 };
        let count = |replies: &[Vec<u8>]| replies.iter().filter(|reply| !reply.is_empty()).count();
        if job.openings.is_none() {
            let opened = live.key.open(group, attempt, &job.shares, &io.seed());
            bar(&mut self.barred, self.me, &attempt.named);
            match opened {
                Ok(openings) => {
                    let holders = (0..view.n).filter(|i| live.holders[*i]);
                    if job.repairs == 0 {
                        wire.send(holders, head, [&[0], &openings[..]].concat(), io);
                    } else {
                        ask(
                            group,
                            &live.holders,
                            Some(&openings),
                            &job.echoes,
                            &job.responses,
                            head,
                            wire,
                            io,
                        );
                        job.relayed = count(&job.echoes) >= group.quorum();
                    }
                    (job.openings, job.deadline) = (Some(openings), io.now + view.config.wait);
                }
                Err(Fault::BadLot(dealer)) => {
                    live.fails();
                    self.bar(&[dealer]);
                    return None;
                }
                Err(_) if job.repairs == 0 && count(&job.shares) > group.f() => job.deadline = io.now,
                Err(_) => {}
            }
        }
        if !job.relayed && count(&job.echoes) >= group.quorum() {
            job.relayed = true;
            let due = if job.openings.is_some() { &job.responses } else { &job.shares };
            ask(group, &live.holders, job.openings.as_deref(), &job.echoes, due, head, wire, io);
        }
        if job.openings.is_none() || count(&job.responses) <= group.f() {
            return None;
        }
        match live.key.combine(group, attempt, &job.responses, &io.seed()) {
            Ok(Outcome::Signed(signature, named)) => {
                let made = Made::Signed { height: job.height, header: *header, card: live.card, signature };
                // With no margin left, one new key in a generation brings back the members that lost their shares.
                let heard = (0..view.n).filter(|i| job.heard[*i] || *i == self.me).count();
                let (generation, tight) = (live.terms.generation, heard <= group.quorum() && live.back);
                live.worn |=
                    tight && !live.worn && self.renewed[(generation % 2) as usize].take(generation, 1);
                let mut named = named;
                if job.repairs > 0 {
                    named.extend(liars(group, &job.shares, SEED * (group.f() + 1), io).unwrap_or_default());
                    live.audit = Some((job.index, std::mem::take(&mut job.responses)));
                }
                self.due = self.due.filter(|(due, _)| *due > job.height);
                (live.job, live.missed, live.failed) = (None, 0, 0);
                self.bar(&named);
                self.audit(at, io);
                return Some(made);
            }
            Ok(Outcome::Missed) => {
                let named = liars(group, &job.responses, RESPONSE_LEN, io).unwrap_or_default();
                live.fails();
                self.bar(&named);
            }
            Err(_) if job.repairs == 0 => job.deadline = io.now,
            Err(_) => {}
        }
        None
    }

    pub fn plan(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        self.due = self.due.filter(|(height, header)| view.holds(*height, header));
        for at in 0..self.keys.len() {
            self.announce(view, at, wire, io);
            self.repair(view, at, wire, io);
        }
        self.close(view, wire, io);
        self.start(view, wire, io);
    }

    /// Sends the request for the next height of this node, before that height is final.
    fn announce(&mut self, view: &View, at: usize, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let due = self.due.filter(|_| self.tried < view.config.attempts);
        let height = due.map_or(view.next_slot(self.me), |(height, _)| height);
        let live = &mut self.keys[at];
        // The last allowed attempt runs to its end.
        let runs = |job: &Job| job.attempt.is_some() && self.due.is_some_and(|(due, _)| due == job.height);
        // An attempt stays until the wait after its second repair has passed, so that the replies are read.
        let waited = |job: &Job| job.repairs > 1 && io.now >= job.deadline;
        let over =
            |job: &mut Job| job.height < height && !runs(job) && (job.attempt.is_none() || waited(job));
        if live.job.take_if(over).is_some_and(|job| job.attempt.is_some()) {
            self.stalls += u32::from(live.stalls());
        }
        if live.job.is_none() && live.terms.generation == view.generation(height) && !live.replaced {
            let (n, index) = (view.n, live.next);
            let Ok((_, request)) = live.key.request(&live.group, index, &[], &[]) else {
                live.worn = true;
                return;
            };
            // Those who send shares take turns among the holders with the fewest strikes.
            let mut first: Vec<usize> = (0..n).map(|k| (k + index * (live.group.f() + 1)) % n).collect();
            first.sort_by_key(|i| (!live.holders[*i] || self.barred[*i], self.strikes[*i]));
            first.truncate(live.group.f() + 1);
            first.sort_unstable();
            let body: Vec<u8> = first.iter().map(|i| *i as u8).chain(request).collect();
            wire.send(
                0..n,
                Head { coordinator: self.me, serial: live.serial, kind: READY, about: height },
                body.clone(),
                io,
            );
            live.next += 1;
            live.worn |= live.next + 2 > live.key.nonces();
            live.job = Some(Job {
                height,
                index,
                first,
                ready: body,
                attempt: None,
                echoes: vec![Vec::new(); n],
                shares: vec![Vec::new(); n],
                responses: vec![Vec::new(); n],
                openings: None,
                heard: vec![false; n],
                deadline: 0,
                repairs: 0,
                relayed: false,
            });
        }
        if let (Some(job), Some((height, header))) = (&mut live.job, due)
            && job.height == height
            && job.attempt.is_none()
            && let Ok((attempt, _)) = live.key.request(&live.group, job.index, &[], &on_header(&header))
        {
            (job.attempt, job.deadline) = (Some((header, attempt)), io.now + view.config.wait);
            self.tried += 1;
            // Shares that came before the header was final here are read now.
            let own =
                Head { coordinator: self.me, serial: live.serial, kind: RESPONSE, about: job.index as u64 };
            wire.send([self.me], own, Vec::new(), io);
        }
    }

    /// A late attempt: strikes for those whose part is missing, and all holders are asked.
    fn repair(&mut self, view: &View, at: usize, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let live = &mut self.keys[at];
        let Some(job) = live.job.as_mut().filter(|job| job.attempt.is_some() && io.now >= job.deadline)
        else {
            return;
        };
        if job.repairs == 3 {
            live.job = None;
            self.stalls += u32::from(live.stalls());
            return;
        }
        let head = Head { coordinator: self.me, serial: live.serial, kind: ASK, about: job.index as u64 };
        let due = if job.openings.is_some() { &job.responses } else { &job.shares };
        if job.repairs == 0 {
            job.first.iter().filter(|i| due[**i].is_empty()).for_each(|i| self.strikes[*i] += 1);
        }
        let unheard = (0..view.n).filter(|i| live.holders[*i] && !job.heard[*i]);
        wire.send(unheard, head.with(READY, job.height), job.ready.clone(), io);
        // Echoes are gathered also after the openings, since a holder may still lack tags.
        let asked = |i: usize| job.openings.is_none() && due[i].is_empty();
        let mute = (0..view.n).filter(|i| live.holders[*i] && job.echoes[*i].is_empty() && !asked(*i));
        wire.send(mute, head, Vec::new(), io);
        ask(&live.group, &live.holders, job.openings.as_deref(), &job.echoes, due, head, wire, io);
        (job.repairs, job.deadline) = (job.repairs + 1, io.now + view.config.wait);
    }

    /// The generations that need a key now. A key is replaced in the last shift before it is too old. Keys of
    /// the next generation fall due in turn, at a known pace at most max(life / 4, 2(N + 1) shifts) ahead.
    fn wanted(&self, view: &View, time: u64) -> Vec<u64> {
        let (n, gap, life) = (view.n as u64, view.config.ranges.shift, view.config.life);
        let (heights, span) = self.began.map_or((0, 0), |(height, at)| (view.top - height, time - at));
        let cycle = (n + 1) * gap;
        let now = view.generation(view.top + gap);
        let (from, to) = ((now * n * view.config.slots).max(view.opened), (now + 1) * n * view.config.slots);
        let lacks = |g: u64| {
            let ahead = if g == now { cycle.min(to - view.top) } else { cycle };
            let fresh = |live: &Live| time + ahead * span / heights.max(1) < live.born + life / 10 * 9;
            self.keys.iter().all(|live| live.terms.generation != g || live.worn || !fresh(live))
        };
        let early = (life / 4 * heights).checked_div(span).map_or(u64::MAX, |early| early.max(2 * cycle));
        let from = from.max(to.saturating_sub(early));
        let point = from + to.saturating_sub(from + cycle) / n * self.me as u64;
        let next = view.top >= point && now <= view.generation(view.top + 1);
        [(now, true), (now + 1, next)]
            .into_iter()
            .filter(|(g, due)| *due && lacks(*g))
            .map(|(g, _)| g)
            .collect()
    }

    fn start(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let shift = shift(view);
        // A new session ends the one before at each member, so it waits for those who still finish it.
        let late =
            |live: &Live| io.now < live.rest && (0..view.n).any(|i| live.expected[i] && !live.holders[i]);
        if self.forming.is_some() || coordinator(view.n, shift) != self.me || self.keys.iter().any(late) {
            return;
        }
        let (wanted, keys) = (self.wanted(view, io.now), view.config.ranges.keys);
        let Some(generation) = wanted.into_iter().find(|g| self.made[(g % 2) as usize].has(*g, keys)) else {
            return;
        };
        if !self.shifts.take(shift, 2) {
            return;
        }
        self.made[(generation % 2) as usize].take(generation, keys);
        let (serial, body) = (io.serial(), generation.to_be_bytes().to_vec());
        let expected: Vec<bool> = self.barred.iter().map(|barred| !barred).collect();
        wire.send((0..view.n).filter(|i| expected[*i]), self.head(serial, ENROL, shift), body, io);
        self.forming = Some(Forming {
            serial,
            born: io.now,
            terms: Terms { domain: view.domain, coordinator: self.me, generation },
            shape: shape(view, 1),
            group: None,
            stage: Some(Stage::Started),
            kind: ENROL,
            replies: vec![None; view.n],
            inside: expected.clone(),
            expected,
            sent: io.now,
            closes: None,
            slack: 0,
            held: io.now,
            read: vec![false; view.n],
            reports: 0,
            relayed: 0,
            lacks: Vec::new(),
            may_lack: vec![false; view.n],
            supplied: BTreeSet::new(),
            leaves: None,
            left_out: Vec::new(),
        });
    }

    /// Closes a round once all who are expected have replied, or a quorum has and the others have had
    /// three times its time. Each of the first three stalled keys doubles the patience.
    fn close(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let Some(forming) = self.forming.as_mut().filter(|forming| forming.stage.is_some()) else {
            return;
        };
        let head = Head { coordinator: self.me, serial: forming.serial, kind: forming.kind + 1, about: 0 };
        if let Some(Stage::Checking(checking)) = &mut forming.stage
            && forming.leaves.take_if(|at| io.now >= *at).is_some()
        {
            forming.lacks.iter().for_each(|(dealer, _)| checking.leave_out(dealer + 1));
            forming.left_out.extend(forming.lacks.drain(..).map(|(dealer, _)| dealer as u8));
            forming.left_out.sort_unstable();
            forming.left_out.dedup();
            wire.send(0..view.n, head.with(LEAVE, 0), forming.left_out.clone(), io);
            forming.hold(io.now);
        }
        let whole = |from: usize| match (&forming.replies[from], &forming.stage) {
            // A complaint counts once its parcel is here.
            (Some(verdict), Some(Stage::Checking(checking))) if forming.kind == FRONTS => {
                let shown = |i: usize| verdict.get(i) != Some(&COMPLAINT) || checking.shows(i + 1, from + 1);
                (0..view.n).all(shown)
            }
            (reply, _) => reply.is_some(),
        };
        let replied: Vec<bool> = (0..view.n).map(whole).collect();
        if replied.iter().filter(|replied| **replied).count() < quorum(view.n) || forming.kind == VOUCH {
            if io.now >= forming.held + ((16 * view.config.root_wait) << self.stalls.min(3))
                && forming.leaves.is_none()
            {
                wire.pipe.cancel(self.me, forming.serial);
                (self.forming, self.stalls) = (None, self.stalls + 1);
            }
            return;
        }
        let slack = if forming.kind == ENROL { view.config.wait } else { 2 * view.config.root_wait };
        if forming.closes.is_none() {
            forming.slack = slack.max(2 * io.now.saturating_sub(forming.held)) << self.stalls.min(3);
        }
        let closes = *forming.closes.get_or_insert(io.now.max(forming.held) + forming.slack);
        let missing = (0..view.n).any(|i| forming.expected[i] && !replied[i]);
        if missing && (io.now < closes || forming.leaves.is_some()) {
            return;
        }
        // At the close each complaint whose parcel is here is judged, whatever stands beside it.
        let verdicts = forming.kind == FRONTS;
        let taken = std::mem::replace(&mut forming.replies, vec![None; view.n]).into_iter().zip(&replied);
        let replies: Vec<Vec<u8>> =
            taken.map(|(reply, whole)| reply.filter(|_| *whole || verdicts).unwrap_or_default()).collect();
        if forming.kind <= JOIN {
            forming.inside = replied.clone();
        }
        if forming.kind == ENROL {
            let keys: Vec<_> = replies.iter().map(|reply| reply.get(..KEY)).collect();
            forming.group = group(&self.deployment, &forming.terms, forming.serial, &keys).map(Arc::new);
            let end = (forming.terms.generation + 1) * view.n as u64 * view.config.slots;
            let slots = view.config.slots.min(end.saturating_sub(view.top) / view.n as u64 + 1);
            let present = keys.iter().flatten().count();
            forming.shape.nonces = forming.group.as_ref().map_or(1, |group| nonces(group, slots, present));
        }
        forming.expected = replied;
        // Reports of missing parcels end with their round.
        forming.leaves = None;
        forming.lacks.clear();
        let (Some(group), Some(stage)) = (forming.group.clone(), forming.stage.take()) else {
            self.forming = None;
            return;
        };
        let (serial, kind, shape, terms, seed) =
            (forming.serial, forming.kind, forming.shape, terms(&forming.terms), io.seed());
        wire.work.push_back(Work::new(move || {
            let g = &*group;
            // A step that stops gives the parties that it found false.
            let result = || -> Result<_, Vec<u8>> {
                Ok(match stage {
                    Stage::Started if kind == ENROL => {
                        let count = (shape.nonces as u64).to_be_bytes();
                        let entry = |reply: &Vec<u8>| {
                            if reply.is_empty() { vec![0; ENTRY] } else { reply.clone() }
                        };
                        (
                            Stage::Started,
                            Next::All(count.into_iter().chain(replies.iter().flat_map(entry)).collect()),
                            Vec::new(),
                        )
                    }
                    Stage::Started => {
                        let lives = lives(g, &replies);
                        (Stage::Greeted(lives.clone()), Next::All(lives), Vec::new())
                    }
                    Stage::Greeted(lives) => {
                        let (opened, requests) =
                            Opened::new(g, shape, &terms, &lives, &replies).map_err(|_| Vec::new())?;
                        (Stage::Opened(opened), Next::Each(requests), Vec::new())
                    }
                    Stage::Opened(opened) => {
                        let (checking, fronts) = opened.check_fronts(g, replies).map_err(cheats)?;
                        (Stage::Checking(checking), Next::All(fronts), Vec::new())
                    }
                    Stage::Checking(checking) => {
                        let (counted, request) =
                            checking.count(g, &replies, &[], &half(&seed)).map_err(cheats)?;
                        let named = counted.named.clone();
                        (Stage::Counted(counted), Next::All(request), named)
                    }
                    stage @ (Stage::Counted(_) | Stage::Planned(_)) if kind == COUNT || kind == PLAN => {
                        (stage, Next::Each(relay(g, &replies)), Vec::new())
                    }
                    Stage::Counted(counted) => {
                        let (planned, request) = counted.plan(g, &replies, &seed).map_err(cheats)?;
                        let named = planned.named.clone();
                        (Stage::Planned(Box::new(planned)), Next::All(request), named)
                    }
                    Stage::Planned(planned) => {
                        let (key, request) = planned.open(g, &replies, &seed).map_err(cheats)?;
                        let named = key.named.clone();
                        (Stage::Made(Box::new(key)), Next::All(request), named)
                    }
                    Stage::Made(_) => return Err(Vec::new()),
                })
            };
            match result() {
                Ok(result) => Turned { serial, result: Some(result), named: Vec::new() },
                Err(named) => Turned { serial, result: None, named },
            }
        }));
    }

    pub fn done(&mut self, view: &View, turned: Turned, wire: &mut Wire, io: &mut Io<impl Coins>) {
        self.bar(&turned.named);
        let Some(mut forming) = self.forming.take_if(|forming| forming.serial == turned.serial) else {
            return;
        };
        let Some((stage, next, named)) = turned.result else {
            self.stalls += 1;
            return;
        };
        self.bar(&named);
        (forming.stage, forming.kind, forming.sent, forming.closes) =
            (Some(stage), forming.kind + 1, io.now, None);
        (forming.held, forming.read) = (io.now, vec![false; view.n]);
        let head = self.head(forming.serial, forming.kind, 0);
        match next {
            Next::All(request) => {
                let sending = (view.n * request.len()) as u64 / view.config.ranges.pace.max(1);
                let arrived = io.now + sending.max(pipe::duration(request.len()));
                forming.reports = arrived + ((2 * view.config.root_wait) << self.stalls.min(3));
                wire.send(0..view.n, head, request, io);
            }
            Next::Each(requests) => {
                if forming.kind == DEAL {
                    forming.inside = requests.iter().map(|request| !request.is_empty()).collect();
                    forming.may_lack = forming.inside.clone();
                }
                for (to, request) in
                    requests.into_iter().enumerate().filter(|(_, request)| !request.is_empty())
                {
                    wire.send([to], head, request, io);
                }
            }
        }
        self.forming = Some(forming);
    }
}

/// Asks each holder whose part is missing, with the tags for it that are in hand.
fn ask(
    group: &Group,
    holders: &[bool],
    openings: Option<&[u8]>,
    echoes: &[Vec<u8>],
    due: &[Vec<u8>],
    head: Head,
    wire: &mut Wire,
    io: &mut Io<impl Coins>,
) {
    let any = echoes.iter().any(|echo| !echo.is_empty());
    for (to, tags) in relay(group, echoes).into_iter().enumerate() {
        if holders[to] && due[to].is_empty() {
            let tags = if any { tags } else { Vec::new() };
            match openings {
                Some(openings) => {
                    wire.send([to], head.with(OPENED, head.about), [&[1], openings, &tags].concat(), io)
                }
                None => wire.send([to], head.with(ASK, head.about), tags, io),
            }
        }
    }
}

impl Live {
    fn busy(&self) -> bool {
        self.job.as_ref().is_some_and(|job| job.attempt.is_some()) || self.audit.is_some()
    }

    /// Ends an attempt that gave no signature. A key that fails again and again is void.
    fn fails(&mut self) {
        (self.job, self.missed, self.failed) = (None, 0, self.failed + 1);
        self.worn |= self.failed >= FAILED;
    }

    /// Notes an attempt that was given up. The second in a row wears the key out.
    fn stalls(&mut self) -> bool {
        (self.missed, self.failed) = (self.missed + 1, self.failed + 1);
        let stalls = self.missed == 2 && !self.worn;
        self.worn |= self.missed == 2 || self.failed >= FAILED;
        stalls
    }
}

impl Forming {
    /// Members who can begin their step only at this time get the slack of the round.
    fn hold(&mut self, from: u64) {
        self.held = self.held.max(from);
        self.closes = self.closes.map(|closes| closes.max(from + self.slack));
    }

    fn card(&self, view: &View) -> Option<Vec<u8>> {
        let Some(Stage::Made(key)) = &self.stage else {
            return None;
        };
        let key = key.public_key().to_vec();
        Card { terms: self.terms.clone(), members: view.n, signers: Vec::new(), key }.encode()
    }
}

fn bar(barred: &mut [bool], me: usize, parties: &[u8]) {
    for member in parties.iter().map(|party| usize::from(*party) - 1).filter(|i| *i != me) {
        barred[member] = true;
    }
}

/// The parties that a step of key generation found false before it stopped.
fn cheats<S>(mut stopped: Stopped<S>) -> Vec<u8> {
    if let Fault::BadLot(dealer) = stopped.fault {
        stopped.named.push(dealer);
    }
    stopped.named
}

/// The members whose shares lie off the decoded polynomials, if the shares decode.
fn liars(group: &Group, shares: &[Vec<u8>], len: usize, io: &mut Io<impl Coins>) -> Option<Vec<u8>> {
    let rows =
        shares.iter().enumerate().filter_map(|(i, share)| Some((i as u32 + 1, get_values(share, len).ok()?)));
    let (points, rows): (Vec<u32>, Vec<Vec<u32>>) = rows.unzip();
    let weights = label::coordinator(&io.seed(), 2 * len);
    decode::robust(&points, &rows, group.f(), &weights).map(|(_, liars)| liars)
}
