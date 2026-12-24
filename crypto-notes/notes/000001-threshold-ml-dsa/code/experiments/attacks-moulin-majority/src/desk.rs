//! The coordinator, which is the adversary's: runs on the crate's own code with room for lies, their records, and
//! branches that drive some processes on changed replies.
use crate::each;
use crate::world::{Draw, Job, Process, World};
use moulin_core::field::Fp;
use moulin_core::fips::{LEN_L, PublicKey};
use moulin_core::hash::{Digest, g, g_under, prf};
use moulin_core::pack::{Vector, len, read_values};
use moulin_majority::Abort;
use moulin_majority::channel::{Channel, Message, chained, empty};
use moulin_majority::committee::{Committee, SHARE, Shared, Task};
use moulin_majority::coordinator::{Failure, Keying, Online, Preparing, Turn};
use moulin_majority::deal::Deal;
use moulin_majority::group::{Group, Kind, span};
use moulin_majority::pairs::Greeting;
use moulin_majority::prepare::{Early, Either, Outputs, Prepare, Program};
use moulin_majority::reshare::Reshare;
use moulin_majority::sealed::{HASH, MARK, ZEROS, follow_keygen, sealed_task, taggers};
use moulin_majority::sign::Batch;
use moulin_majority::suite::{PRIVATE, RESHARE_D, RESHARE_DQ, VIEW_STREAM, VIEW_TAG};
use moulin_majority::wire::{Cut, Field, Landed, Reply, Route, reply};
use std::cell::RefCell;

/// A round: its parties and fields, the transcript hash on which its messages were formed, the message of each place as
/// it came and as it opened, and the reply inside the layer.
#[derive(Clone)]
pub struct Round {
    /// The parties.
    pub group: Group,
    /// The fields.
    pub fields: Vec<Field>,
    /// The transcript hash.
    pub view: Digest,
    /// The messages on the wire.
    pub wire: Vec<Vec<u8>>,
    /// The opened messages.
    pub sent: Vec<Vec<u8>>,
    /// The inner reply.
    pub reply: Reply,
}

/// A run to start: its task, and the machine and job at each place.
#[derive(Clone)]
pub struct Session {
    /// The task, sealed if the hosts run the layer.
    pub task: Task,
    /// The machines by place.
    pub machines: Vec<usize>,
    /// The jobs by place.
    pub jobs: Vec<Job>,
    /// The coordinator's two salts in a batch.
    pub salts: [[u8; 64]; 2],
    /// The round whose reply the coordinator forms and holds back, if any.
    pub hold: Option<usize>,
    /// Other bytes of the task for some places.
    pub told: Vec<(usize, Vec<u8>)>,
    on: Option<Shared>,
}

/// What the coordinator holds of a run. Round r of the specification is at place r - 1.
#[derive(Clone)]
pub struct Record {
    /// The run.
    pub session: Session,
    /// Its rounds.
    pub rounds: Vec<Round>,
}

/// Where a lie can enter a round.
pub enum At<'a> {
    /// The processes, once their messages have come. A lie can only copy them.
    Processes(&'a [Process]),
    /// The opened messages, before the coordinator's code reads them.
    Sent(&'a mut [Vec<u8>]),
    /// The inner reply, before it leaves.
    Reply(&'a mut Reply),
    /// The answers to it on the wire, with the transcript hash that they were formed on. Only those of corrupt machines
    /// take a change, so the adversary can speak for a corrupt process that has stopped.
    Answers(&'a mut [Result<Vec<u8>, Abort>], &'a Digest),
}

/// A lie. The last round of the record is the one at hand.
pub type Cheat<'a> = dyn FnMut(&Record, At) + 'a;

/// How a run ended.
pub enum End {
    /// With a sharing, and the machines that report it.
    Key(Shared, Vec<usize>),
    /// With the coordinator's batch.
    Batch(Batch),
    /// The party at a place refused the task (round 0) or the reply to a round.
    Party(usize, usize, Abort),
    /// The coordinator's code ended the run in a round.
    Desk(usize, Failure),
    /// The coordinator holds a reply back. These are the fields of the next round.
    Held(Vec<Field>),
}

impl End {
    /// In words.
    pub fn told(&self) -> String {
        match self {
            End::Key(_, by) => format!("{} parties report", by.len()),
            End::Batch(_) => "the batch is ready".into(),
            End::Party(r, place, abort) => format!("place {place} stops at reply {r} ({abort:?})"),
            End::Held(_) => "a reply is held back".into(),
            End::Desk(r, _) => format!("a test of the coordinator fails in round {r}"),
        }
    }
}

/// A run with its processes by place.
pub struct Ran {
    /// The record.
    pub record: Record,
    /// The processes. Those that left a packed batch at its commit point stand last.
    pub processes: Vec<Process>,
    /// The end.
    pub end: End,
}

impl Session {
    fn of(w: &World, task: Task, machines: Vec<usize>, jobs: Vec<Job>, on: Option<Shared>) -> Self {
        let task = if w.sealed { sealed_task(task) } else { task };
        Self { task, machines, jobs, salts: [[1; 64], [2; 64]], hold: None, told: Vec::new(), on }
    }

    /// Key generation on the machines from first on.
    pub fn keygen(w: &World, committee: &Committee, first: usize) -> Self {
        let (machines, job) = (span(first, first + committee.n()), Job::KeyGen(committee.clone()));
        Self::of(w, Task::keygen(committee), machines, vec![job; committee.n()], None)
    }

    /// A batch on a sharing whose party 1 is machine first.
    pub fn batch(w: &World, on: &Shared, first: usize, task: Task) -> Self {
        let machines = Vec::from_iter(task.group.old.iter().map(|&i| first + i as usize - 1));
        let jobs = vec![Job::Batch; machines.len()];
        Self::of(w, task, machines, jobs, Some(on.clone()))
    }

    /// Resharing from a set of the committee at machine old to the committee at machine new.
    pub fn reshare(w: &World, from: &Shared, old: usize, set: &[u8], to: &Committee, new: usize) -> Self {
        let machines = Vec::from_iter(set.iter().map(|&i| old + i as usize - 1).chain(new..new + to.n()));
        let mut jobs = vec![Job::Give(to.clone()); set.len()];
        jobs.extend(vec![Job::Take(from.clone(), to.clone()); to.n()]);
        Self::of(w, Task::reshare(from, set, to).unwrap(), machines, jobs, Some(from.clone()))
    }

    /// Starts the party at a place. A key run needs an approval.
    pub fn start(&self, w: &World, place: usize, draw: Draw) -> Result<(Process, Vec<u8>), Abort> {
        let told =
            self.told.iter().find(|told| told.0 == place).map_or(self.task.write(), |told| told.1.clone());
        w.start(self.machines[place], &self.jobs[place], &told, draw)
    }
}

/// The fields of a round of resharing.
fn reshare_fields(group: &Group, round: usize) -> Vec<Field> {
    let (olds, news, all) = (group.olds(), group.news(), span(0, group.size()));
    let (p, q) = (RESHARE_D, RESHARE_DQ);
    let elements = [Vector::values(p), Vector::values_q(q)];
    let echo = |name: &[u8], from, to, form| vec![Field::new(group, Route::Echo, name, from, to, form)];
    match round {
        1 => Greeting::fields(group, empty(), &[]).0,
        2 => vec![
            Deal { kept: false, counts: [2 * p, 2 * q] }.field(group),
            Deal { kept: true, counts: [SHARE + p, LEN_L + q] }.field(group),
        ],
        3 => echo(b"dealt", &all, &all, &[]),
        4 => {
            let form = [Vector::values(SHARE + p), Vector::values_q(LEN_L + q)];
            vec![Field::plain(group, Route::Sum, &olds, &form)]
        }
        5 => echo(b"coin", &olds, &all, &elements),
        6 => echo(b"rows", &all, &news, &elements),
        _ => echo(b"stored", &news, &news, &[]),
    }
}

enum Follower {
    Keys(Keying),
    Batch(Preparing),
}

impl Follower {
    /// The parties and fields of round r.
    fn round(&self, task: &Task, r: usize) -> (Group, Vec<Field>) {
        match self {
            Follower::Batch(desk) => (desk.group().clone(), desk.channel().fields().to_vec()),
            Follower::Keys(Keying::KeyGen(party)) => (task.group.clone(), party.ch.fields().to_vec()),
            Follower::Keys(Keying::Stored(_, ch)) => (task.group.clone(), ch.fields().to_vec()),
            Follower::Keys(_) => (task.group.clone(), reshare_fields(&task.group, r)),
        }
    }
}

/// The sum of the tags for place i in the sealed messages of these places.
pub fn tags_for(among: &[usize], wire: &[Vec<u8>], i: usize) -> Vec<u8> {
    let (mut sum, r) = (vec![0; MARK], among.iter().position(|&j| j == i).unwrap());
    for (s, &j) in among.iter().enumerate().filter(|&(_, &j)| j != i) {
        let tag = wire[j].iter().skip(MARK * (r - usize::from(r > s))).take(MARK);
        sum.iter_mut().zip(tag).for_each(|(x, y)| *x ^= y);
    }
    sum
}

/// The sealed message of place i, if the tags in these messages open it. A last message holds hashes before its body.
pub fn open(
    label: &str,
    on: &Digest,
    group: &Group,
    among: &[usize],
    wire: &[Vec<u8>],
    i: usize,
    last: bool,
) -> Option<Vec<u8>> {
    let sealed = wire[i].get((MARK + if last { HASH } else { 0 }) * (among.len() - 1)..)?;
    let mut body = vec![0; sealed.len()];
    g_under(&tags_for(among, wire, i), label, &[on, &group.number(i)]).fill(&mut body);
    body.iter_mut().zip(sealed).for_each(|(x, y)| *x ^= y);
    body.starts_with(&[0; ZEROS]).then(|| body.split_off(ZEROS))
}

/// Whether place i gets no reply to its message of round r.
fn leaves(group: &Group, fields: &[Field], r: usize, i: usize) -> bool {
    let old = group.kind == Kind::Reshare && r == 6 && i < group.old.len();
    old || fields[0].name == b"locked" && !group.holders.contains(&i)
}

/// What the coordinator reads of the message of place i in round r.
fn opened(task: &Task, round: &Round, r: usize, on: &Digest, wire: &[Vec<u8>], i: usize) -> Option<Vec<u8>> {
    let among = taggers(&round.group, r);
    if !task.sealed || r < 3 || !among.contains(&i) {
        return Some(wire[i].clone());
    }
    open(VIEW_STREAM, on, &round.group, &among, wire, i, leaves(&round.group, &round.fields, r, i))
}

/// The reply of round r as it leaves, on the tags in these messages. The transcript hash moves on.
pub fn wrap(
    task: &Task,
    group: &Group,
    r: usize,
    mut reply: Reply,
    wire: &[Vec<u8>],
    view: &mut Digest,
) -> Reply {
    let (mut list, among) = (Vec::new(), taggers(group, r));
    for j in 0..if task.sealed { reply.private.len() } else { 0 } {
        reply.private[j].extend(if r >= 3 && among.contains(&j) {
            tags_for(&among, wire, j)
        } else {
            vec![]
        });
        list.extend(g(PRIVATE, &[&reply.private[j]]).bytes::<HASH>());
    }
    reply.private.iter_mut().for_each(|own| own.extend(&list));
    let nonces = 64 * group.size();
    *view =
        chained(&if r == 1 { task.session(&reply.common[..nonces]) } else { *view }, &reply.common, &list);
    reply
}

/// The message of round r as it leaves a corrupt party, from its channel on the transcript hash of that round.
pub fn close(task: &Task, ch: &Channel, r: usize, inner: &[u8]) -> Vec<u8> {
    if !task.sealed || r < 3 {
        return inner.to_vec();
    }
    let (group, mut out, mut sum) = (&ch.group, Vec::new(), [0; MARK]);
    for j in taggers(group, r).into_iter().filter(|&j| j != ch.me) {
        let key = &ch.pair_keys[64 * j..64 * (j + 1)];
        let tag = |a, b| prf(key, VIEW_TAG, &[&group.number(a), &group.number(b), &ch.view]).bytes::<MARK>();
        out.extend(tag(ch.me, j));
        sum.iter_mut().zip(tag(j, ch.me)).for_each(|(x, y)| *x ^= y);
    }
    let mut body = vec![0; ZEROS + inner.len()];
    g_under(&sum, VIEW_STREAM, &[&ch.view, &group.number(ch.me)]).fill(&mut body);
    body[ZEROS..].iter_mut().zip(inner).for_each(|(x, y)| *x ^= y);
    [out, body].concat()
}

/// A run under the coordinator's own code, with lies. Each call on a key generation or resharing stands for one approval
/// of each operator.
pub fn run(w: &World, session: &Session, draws: &[Draw], cheat: &mut Cheat) -> Ran {
    let (task, mut record) = (&session.task, Record { session: session.clone(), rounds: Vec::new() });
    let mut follower = match (&session.jobs[0], &session.on) {
        (Job::KeyGen(to), _) => Follower::Keys(Keying::KeyGen(Box::new(follow_keygen(to, task.sealed).0))),
        (Job::Give(to), Some(on)) => Follower::Keys(Keying::Reshare(Box::new(Reshare::follow(task, on, to)))),
        (_, on) => Follower::Batch(Preparing::start_on(on.as_ref().unwrap(), task.clone(), session.salts).0),
    };
    let (mut processes, mut wire, mut view) = (Vec::new(), Vec::new(), [0; 64]);
    for (place, &draw) in draws.iter().enumerate() {
        if matches!(follower, Follower::Keys(_)) {
            w.approve_run(session.machines[place]);
        }
        match session.start(w, place, draw) {
            Ok((process, message)) => (processes.push(process), wire.push(message)),
            Err(abort) => return Ran { record, processes, end: End::Party(0, place, abort) },
        };
    }
    loop {
        let r = record.rounds.len() + 1;
        let (group, fields) = follower.round(task, r);
        let mut round = Round { group, fields, view, wire, sent: vec![], reply: Reply::default() };
        let Some(mut sent) = (0..round.wire.len())
            .map(|i| opened(task, &round, r, &view, &round.wire, i))
            .collect::<Option<Vec<_>>>()
        else {
            return Ran { record, processes, end: End::Desk(r, Failure::Abort(Abort::FalseTag)) };
        };
        round.sent = sent.clone();
        record.rounds.push(round);
        cheat(&record, At::Processes(&processes));
        cheat(&record, At::Sent(&mut sent));
        let messages = Vec::from_iter(sent.into_iter().map(Some));
        let turn = match &mut follower {
            Follower::Batch(desk) => desk.round(&messages).map(|turn| match turn {
                Turn::Reply(reply) => (reply, None),
                Turn::Done(batch, reply) => (reply, Some(End::Batch(batch))),
            }),
            Follower::Keys(desk) => desk.round(&messages).map_err(Failure::Abort).map(|turn| match turn {
                Turn::Reply(reply) => (reply, None),
                Turn::Done(shared, reply) => (reply, Some(End::Key(shared, vec![]))),
            }),
        };
        let (mut inner, done) = match turn {
            Ok(turn) => turn,
            Err(failure) => return Ran { record, processes, end: End::Desk(r, failure) },
        };
        cheat(&record, At::Reply(&mut inner));
        let round = &mut record.rounds[r - 1];
        round.reply = inner.clone();
        if session.hold == Some(r) {
            return Ran { record, processes, end: End::Held(follower.round(task, r + 1).1) };
        }
        let (named, outer) = (view, wrap(task, &round.group, r, inner, &round.wire, &mut view));
        let stays = |i| !leaves(&round.group, &round.fields, r, i) && taggers(&round.group, r).contains(&i);
        let live = processes.iter_mut().enumerate().take(round.wire.len());
        let mut steps = each(live, |(i, p)| if stays(i) { p.round(&outer.to(i)) } else { Ok(vec![]) });
        let (stay, mut forged) = (Vec::from_iter((0..steps.len()).map(stays)), steps.clone());
        cheat(&record, At::Answers(&mut forged, &view));
        for (i, &machine) in session.machines.iter().enumerate().take(steps.len()) {
            if w.fallen(machine..machine + 1) == 1 {
                steps[i] = forged[i].clone();
            }
        }
        let stopped = steps.iter().position(|step| step.is_err());
        match (done, stopped) {
            (Some(End::Key(mut shared, _)), _) => {
                shared.name = named;
                let by = (0..steps.len()).filter(|&i| stay[i] && steps[i].is_ok());
                let end = End::Key(shared, by.map(|i| session.machines[i]).collect());
                return Ran { record, processes, end };
            }
            (_, Some(i)) => {
                let end = End::Party(r, i, steps[i].clone().unwrap_err());
                return Ran { record, processes, end };
            }
            (Some(End::Batch(mut batch)), _) => {
                batch.ch.view = view;
                return Ran { record, processes, end: End::Batch(batch) };
            }
            _ => wire = steps.into_iter().map(Result::unwrap).collect(),
        }
        if let Follower::Batch(desk) = &follower {
            wire.truncate(desk.group().size());
        }
    }
}

/// A key on the machines from first on, made with no lie. A key that fails its test is drawn again.
pub fn keyed(w: &World, t: usize, n: usize, first: usize) -> (Shared, Ran) {
    let session = Session::keygen(w, &w.committee(t, first..first + n), first);
    let made = (1_000..).map(|life| run(w, &session, &vec![crate::world::life(life); n], &mut |_, _| {}));
    made.take(8)
        .find_map(|ran| if let End::Key(on, _) = &ran.end { Some((on.clone(), ran)) } else { None })
        .unwrap()
}

impl Round {
    /// The reply to these opened messages, with the words and gifts of the recorded reply. Its sums are the recorded
    /// ones too, unless they are to be formed anew.
    pub fn relay(&self, sent: &[Vec<u8>], new_sums: bool) -> Option<Reply> {
        let (fields, group) = (&self.fields, &self.group);
        let cuts = (0..sent.len()).map(|i| Cut::message(fields, i, &sent[i])).collect::<Option<Vec<_>>>()?;
        let old = |j| Landed::cut(fields.clone(), group, j, &self.reply.to(j)).unwrap();
        let of = |route| (0..fields.len()).filter(move |&n| fields[n].route == route);
        let words = Vec::from_iter(of(Route::Word).map(|n| old(0).common.at(n).to_vec()));
        let gift = |n| (0..group.size()).map(move |j| old(j).private.at(n).to_vec());
        let mut out = reply(fields, group, &cuts, &words, &Vec::from_iter(of(Route::Give).flat_map(gift)));
        for n in of(Route::Sum).filter(|_| !new_sums) {
            let (start, sum) = (self.common_at(n), old(0).common.at(n).to_vec());
            out.common[start..start + sum.len()].copy_from_slice(&sum);
        }
        Some(out)
    }

    /// The round of a phase on which the channel of a corrupt party waits, with the reply to these messages.
    pub fn on(ch: &Channel, sent: Vec<Vec<u8>>) -> Self {
        let (group, fields) = (ch.group.clone(), ch.fields().to_vec());
        let cuts = Vec::from_iter((0..sent.len()).map(|i| Cut::message(&fields, i, &sent[i]).unwrap()));
        let reply = reply(&fields, &group, &cuts, &[], &[]);
        Self { group, fields, view: ch.view, wire: sent.clone(), sent, reply }
    }

    /// The byte at which field n starts in the common part.
    pub fn common_at(&self, n: usize) -> usize {
        let listed = |f: &Field| f.from.iter().map(|&i| len(&f.entry[i])).sum();
        let one = |f: &Field| match f.route {
            Route::List | Route::Echo => listed(f),
            Route::Sum | Route::Word => len(&f.entry[0]),
            _ => 0,
        };
        self.fields[..n].iter().map(one).sum()
    }

    /// The entry of place i in field n, without its tags.
    pub fn entry(&self, n: usize, i: usize) -> Vec<u8> {
        Cut::message(&self.fields, i, &self.sent[i]).unwrap().at(2 * n).to_vec()
    }
}

/// Moves the channel of a corrupt party on, with no test of tags or entries.
pub fn follow(ch: &mut Channel, reply: &Reply) -> Landed {
    let keys = std::mem::take(&mut ch.pair_keys);
    let landed = ch.take(&reply.to(ch.me)).unwrap();
    ch.pair_keys = keys;
    landed
}

/// Processes that run on beside a record. The messages of all other places can only be replayed.
pub struct Branch {
    /// The processes with their places.
    pub running: Vec<(usize, Process)>,
    /// The round whose messages have come.
    pub round: usize,
    /// These messages at the running places.
    pub wire: Vec<(usize, Vec<u8>)>,
    /// The transcript hash on which they were formed.
    pub view: Digest,
    /// Whether a changed private part leaves under the list of hashes from before the change.
    pub old_list: bool,
}

impl Branch {
    /// Copies of the processes at these places, as they were once they had sent their messages of this round.
    pub fn copies(ran: &Ran, places: &[usize], round: usize) -> Self {
        let at = &ran.record.rounds[round - 1];
        let running = Vec::from_iter(places.iter().map(|&i| (i, ran.processes[i].copy_at(round - 1))));
        let wire = places.iter().map(|&i| (i, at.wire[i].clone())).collect();
        Self { running, round, wire, view: at.view, old_list: false }
    }

    /// New processes on the task of a record. None if one refuses.
    pub fn starts(w: &World, record: &Record, draws: &[(usize, Draw)]) -> Option<Self> {
        let (mut running, mut wire) = (Vec::new(), Vec::new());
        for &(i, draw) in draws {
            let (process, message) = record.session.start(w, i, draw).ok()?;
            running.push((i, process));
            wire.push((i, message));
        }
        Some(Self { running, round: 1, wire, view: [0; 64], old_list: false })
    }

    /// The last messages of the branch, beside those of the others in a recorded round.
    pub fn beside(&self, round: &Round) -> Vec<Vec<u8>> {
        let mut wire = round.wire.clone();
        self.wire.iter().filter(|(i, _)| *i < round.wire.len()).for_each(|(i, m)| wire[*i] = m.clone());
        wire
    }

    /// What the coordinator reads of the last message of a place. Under the layer it tries the tags of the branch with
    /// those that the other parties sent in any recorded round.
    pub fn read(&self, record: &Record, place: usize) -> Option<Vec<u8>> {
        let (task, at) = (&record.session.task, &record.rounds[self.round - 1]);
        let tried = record.rounds.iter().skip(if task.sealed && self.round >= 3 { 2 } else { 0 });
        let alike = |round: &&Round| round.wire.len() == at.wire.len();
        tried
            .filter(alike)
            .find_map(|round| opened(task, at, self.round, &self.view, &self.beside(round), place))
    }

    /// Hands the running processes the recorded reply to this round, with their own entries and tags in place of the
    /// recorded ones where they open, through change. It gives the first place that refuses.
    pub fn step(&mut self, record: &Record, change: impl FnOnce(&mut Reply)) -> Result<(), (usize, Abort)> {
        let (task, round) = (&record.session.task, &record.rounds[self.round - 1]);
        let (wire, mut sent) = (self.beside(round), round.sent.clone());
        for (i, _) in self.wire.iter().filter(|(i, _)| *i < round.wire.len()) {
            sent[*i] = self.read(record, *i).unwrap_or(round.sent[*i].clone());
        }
        let mut inner = round.relay(&sent, false).unwrap_or(round.reply.clone());
        let before = inner.private.clone();
        change(&mut inner);
        let after = if self.old_list { std::mem::replace(&mut inner.private, before) } else { Vec::new() };
        let mut outer = wrap(task, &round.group, self.round, inner, &wire, &mut self.view);
        outer.private.iter_mut().zip(after).for_each(|(x, y)| x[..y.len()].copy_from_slice(&y));
        let stays = |i| !leaves(&round.group, &round.fields, self.round, i) && i < round.wire.len();
        let live = self.running.iter_mut().filter(|(i, _)| stays(*i));
        let steps = each(live, |(i, p)| p.round(&outer.to(*i)).map(|m| (*i, m)).map_err(|abort| (*i, abort)));
        self.round += 1;
        self.wire = steps.into_iter().collect::<Result<_, _>>()?;
        Ok(())
    }

    /// Steps until the messages of this round have come. The change gets the number of the round that a reply answers.
    pub fn until(
        &mut self,
        record: &Record,
        round: usize,
        change: impl Fn(usize, &mut Reply),
    ) -> Result<(), (usize, Abort)> {
        while self.round < round {
            let r = self.round;
            self.step(record, |reply| change(r, reply))?;
        }
        Ok(())
    }
}

impl Record {
    /// The run identifier.
    pub fn rid(&self) -> Digest {
        self.session.task.session(&self.rounds[0].reply.common[..64 * self.session.task.group.size()])
    }

    /// The channel of the corrupt party at a place after round 1, on the transcript hash of the last round.
    pub fn channel(&self, w: &World, place: usize, draw: Draw) -> Channel {
        let (s, first) = (&self.session, self.rounds[0].reply.to(place));
        let mut ch = w.channel_inside(s.machines[place], &s.jobs[place], &s.task, draw, &first);
        ch.view = self.rounds.last().unwrap().view;
        ch
    }

    /// The share of the key less the mask, which a holder sends after the commit point of a batch.
    pub fn loaded(&self, place: usize) -> Vec<Fp> {
        read_values(&self.rounds.iter().find(|r| r.fields[0].name == b"load").unwrap().entry(0, place))
    }

    /// The outputs of the party at a place of a batch, from its dither seeds and run keys, by the coordinator's replay.
    pub fn outputs(&self, key: &PublicKey, place: usize, seeds: &[u8], keys: &[u8]) -> Option<Outputs> {
        let nonce = &self.rounds[0].sent[place][..64];
        let mut replay = Prepare::<Spy>::replay(&self.session.task, key, place, nonce, seeds, keys);
        for round in &self.rounds {
            if replay.is_early() {
                replay.round(&round.reply.to(place)).ok()?;
            }
        }
        KEPT.take()
    }
}

thread_local! {
    static KEPT: RefCell<Option<Outputs>> = const { RefCell::new(None) };
}

/// The program of a batch, which hands its outputs to the caller of the replay.
struct Spy(Either);

impl Program for Spy {
    fn new(task: &Task) -> Self {
        Self(Either::new(task))
    }
    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        self.0.step(e, landed)
    }
    fn outputs(self) -> Outputs {
        KEPT.set(Some(self.0.outputs()));
        Outputs::default()
    }
}

/// An online phase as the coordinator saw it.
pub struct Phase {
    /// The request.
    pub request: Vec<u8>,
    /// The rounds.
    pub rounds: Vec<Round>,
    /// The signatures that verify.
    pub signatures: Vec<Vec<u8>>,
    /// Who ended the phase early, if anyone did.
    pub stopped: Option<End>,
}

/// The six rounds on these attempts under the coordinator's own code, with lies. The lie gets the rounds so far.
pub fn phase(
    held: &mut [Process],
    batch: &mut Batch,
    numbers: &[u8],
    message: &[u8],
    cheat: &mut dyn FnMut(&[Round], At),
) -> Phase {
    let set = batch.ch.group.old.clone();
    let (mut desk, request) = Online::start(batch, &set, numbers, message).unwrap();
    let mut out = Phase { request, rounds: Vec::new(), signatures: Vec::new(), stopped: None };
    let mut steps = each(held.iter_mut(), |p| p.sign(&out.request, message));
    loop {
        if let Some(i) = steps.iter().position(|step| step.is_err()) {
            out.stopped = Some(End::Party(out.rounds.len(), i, steps[i].clone().unwrap_err()));
            return out;
        }
        let (ch, mut sent) = (desk.channel(), Vec::from_iter(steps.into_iter().map(Result::unwrap)));
        let (group, fields, view, reply) =
            (ch.group.clone(), ch.fields().to_vec(), ch.view, Reply::default());
        out.rounds.push(Round { group, fields, view, wire: sent.clone(), sent: sent.clone(), reply });
        cheat(&out.rounds, At::Sent(&mut sent));
        let (mut reply, done) = match desk.round(batch, &Vec::from_iter(sent.into_iter().map(Some))) {
            Ok(Turn::Reply(reply)) => (reply, false),
            Ok(Turn::Done(signatures, reply)) => {
                out.signatures = signatures;
                (reply, true)
            }
            Err(failure) => {
                out.stopped = Some(End::Desk(out.rounds.len(), failure));
                return out;
            }
        };
        cheat(&out.rounds, At::Reply(&mut reply));
        out.rounds.last_mut().unwrap().reply = reply.clone();
        if reply.private.is_empty() {
            return out;
        }
        steps = each(held.iter_mut().enumerate(), |(i, p)| p.phase(p.phases().max(1) - 1, &reply.to(i)));
        let mut forged = steps.clone();
        cheat(&out.rounds, At::Answers(&mut forged, &desk.channel().view));
        for i in (0..held.len()).filter(|&i| held[i].is_corrupt()) {
            steps[i] = forged[i].clone();
        }
        if done {
            return out;
        }
    }
}
