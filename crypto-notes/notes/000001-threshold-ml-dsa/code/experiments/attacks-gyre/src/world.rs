//! Hosts, their callers and their processes, and a judge. A play reaches an honest party through messages alone, or
//! through an event that the world counts and prints with the outcome. Seeds are fixed, so that runs repeat, and no
//! play draws from those of a host. The calls of the judge come after a play.
use super::circuit::{Form, N1};
use super::coordinator::{Book, Coordinator, Event};
use super::field::Shares;
use super::finish::Key;
use super::member::Member;
use super::message::{Abort, DONE, LACK};
use super::net::{Group, Net, Party};
use super::newcomer::{may_erase_abandoned, receive};
use super::online::approval;
use super::poly::{combine, weights};
use super::task::{Committee, Held, Kind, Share, Sharing, Task};
use crate::algebra::forge;
use crate::switch::Switch;
use harness::seed::Seeds;
use harness::stock;

mod hosts;
mod moves;
pub use hosts::{Image, Word};
pub use moves::Post;

/// The message that no caller approves.
pub const NEVER: &[u8] = b"never approved";

/// A record, with the hosts at its points. The link seeds behind it stay with the hosts.
#[derive(Clone)]
pub struct Record(Group);

impl Record {
    /// The public record.
    pub fn committee(&self) -> &Committee {
        &self.0.committee
    }

    /// The host at a point.
    pub fn host(&self, party: u32) -> usize {
        self.0.places[party as usize - 1]
    }

    /// A task under this record, with short masks unless the record was set to wide ones.
    pub fn task(&self, kind: Kind, sharing: Option<&Sharing>, attempts: usize, at_once: usize) -> Task {
        Net::task(&self.0, kind, sharing, attempts, at_once)
    }

    /// The task that moves a sharing to the next record.
    pub fn moving(&self, sharing: &Sharing, next: &Record) -> Task {
        Task { target: Some(next.0.committee.clone()), ..self.task(Kind::Reshare, Some(sharing), 0, 0) }
    }

    /// Sets the form of masks for the key that this record will make.
    pub fn with_form(mut self, form: Form) -> Record {
        self.0.form = form;
        self
    }

    /// The book that an honest coordinator keeps for this record.
    pub fn book(&mut self) -> &mut Book {
        &mut self.0.book
    }
}

/// A process in one batch.
pub struct Process {
    /// Its point.
    pub party: u32,
    /// Its hello.
    pub hello: Vec<u8>,
    /// The number of the next message, as [World::send] counts.
    pub next: u32,
    host: usize,
    member: Member,
    task: Task,
    link: [u8; 64],
    draw: u64,
    past: Vec<Input>,
}

#[derive(Clone)]
enum Input {
    Delivery(Vec<u8>, Option<Switch>),
    Approval(Vec<u8>, Vec<u8>),
}

/// All hosts, of which some are corrupt from the start.
pub struct World {
    net: Net,
    corrupt: Vec<usize>,
    strangers: Vec<usize>,
    posed: bool,
    noted: Vec<(usize, [u8; 64])>,
    draws: u64,
    gone: Vec<[u8; 64]>,
    events: Vec<&'static str>,
    notes: hosts::Notes,
    planted: Option<(usize, Switch)>,
    watched: Option<(usize, fn(bool))>,
}

/// The stored form of a share, which a play can overwrite and not read.
pub struct Store {
    host: usize,
    link: [u8; 64],
    bytes: Vec<u8>,
    tag: Option<([u8; 32], [u8; 32])>,
}

impl Store {
    fn tag(key: &[u8; 32], bytes: &[u8]) -> [u8; 32] {
        mldsa::Xof::labelled(b"host/tag").with(key).with(bytes).digest32()
    }

    /// Overwrites the bytes from place at.
    pub fn write(&mut self, at: usize, bytes: &[u8]) {
        self.bytes[at..at + bytes.len()].copy_from_slice(bytes);
    }
}

/// One message with its number.
pub fn frame(number: u32, kind: u8, body: &[u8]) -> Vec<u8> {
    [&number.to_le_bytes()[..], &(body.len() as u32 + 1).to_le_bytes(), &[kind], body].concat()
}

impl World {
    /// Hosts 0 to n - 1 on fixed seeds. Labels hold their numbers alone, on this thread.
    pub fn new(n: usize, corrupt: &[usize], label: &'static str) -> World {
        Switch::BareLabel.set(1);
        let net = Net::new(n, Seeds::Fixed(label));
        World {
            net,
            corrupt: corrupt.to_vec(),
            strangers: Vec::new(),
            posed: false,
            noted: Vec::new(),
            draws: 0,
            gone: Vec::new(),
            events: Vec::new(),
            notes: hosts::Notes::default(),
            planted: None,
            watched: None,
        }
    }

    /// A key at hosts 0 to n - 1, where host i is party i + 1 and the listed parties are corrupt.
    pub fn keyed(
        t: usize,
        n: usize,
        f: usize,
        corrupt: &[u32],
        label: &'static str,
    ) -> (World, Record, Sharing) {
        let mut world = World::new(n, &corrupt.iter().map(|&i| i as usize - 1).collect::<Vec<_>>(), label);
        let mut record = world.record(&(0..n).collect::<Vec<_>>(), t, f);
        let sharing = world.keygen(&mut record).expect("an honest key generation");
        (world, record, sharing)
    }

    /// Bytes from a fixed seed, for the adversary's draws, for hedges that need no secrecy and for keys that no record lists.
    pub fn coins<const N: usize>(&mut self) -> [u8; N] {
        self.draws += 1;
        self.net.seeds.get("adversary", 0, self.draws)
    }

    /// Moves on to draws that no world of another lane makes, so that worlds on one label run other batches.
    pub fn lane(&mut self, lane: u64) {
        self.draws += lane << 32;
    }

    /// A record for a key generation. Each host draws a master seed and a link seed for it.
    pub fn record(&mut self, hosts: &[usize], t: usize, f: usize) -> Record {
        self.record_from(hosts, t, f, [0; 64], [0; 64])
    }

    /// A record, under a higher label, that takes a sharing from an old record.
    pub fn next_record(
        &mut self,
        hosts: &[usize],
        t: usize,
        f: usize,
        old: &Record,
        from: &Sharing,
    ) -> Record {
        let next = self.record_from(hosts, t, f, from.name, old.0.committee.name());
        next.with_form(old.0.form)
    }

    /// A record whose callers were given this name and this digest of a record as its source.
    pub fn record_from(
        &mut self,
        hosts: &[usize],
        t: usize,
        f: usize,
        origin: [u8; 64],
        parent: [u8; 64],
    ) -> Record {
        self.posed |= hosts.iter().any(|host| self.strangers.contains(host));
        let mut group = self.net.group(hosts, t, f);
        self.net.renew(&mut group);
        self.net.link(&mut group, origin, parent);
        Record(group)
    }

    /// A record for a key generation whose last point has no host. The callers list this key there, which is an
    /// event, and the adversary signs a link key of its own under it.
    pub fn record_beside(
        &mut self,
        hosts: &[usize],
        t: usize,
        f: usize,
        by: &crate::Identity,
        seed: &[u8; 64],
    ) -> Record {
        let mut group = self.net.group(hosts, t, f);
        self.net.renew(&mut group);
        group.committee.keys[hosts.len() - 1] = by.public.clone();
        self.events.push("blank key");
        self.net.link(&mut group, [0; 64], [0; 64]);
        let entry = crate::transport::link_record(by, seed, &group.committee.joined(), &[3; 64]);
        group.committee.links.truncate(hosts.len() - 1);
        group.committee.links.push(entry);
        Record(group)
    }

    /// A key generation in which all parties and the coordinator follow the rules.
    pub fn keygen(&mut self, record: &mut Record) -> Option<Sharing> {
        let task = record.task(Kind::Keygen, None, 0, 0);
        let mut processes = self.join_all(record, &task);
        let mut batch = self.open(record, &task, &processes)?;
        match self.serve(&mut batch, &mut processes, |world, p, delivery| world.step(p, delivery).ok()) {
            Event::Key(sharing, ..) => Some(*sharing),
            _ => None,
        }
    }

    /// A process of a party for a task that its caller approves, on a fresh draw. None if the party refuses.
    pub fn join(&mut self, record: &Record, task: &Task, party: u32) -> Option<Process> {
        self.draws += 1;
        self.start(record.host(party), record.0.links[party as usize - 1], task, party, self.draws)
    }

    /// The same for a host that takes its link seed from one record and its point from the task.
    pub fn join_as(&mut self, record: &Record, seat: u32, task: &Task, party: u32) -> Option<Process> {
        self.draws += 1;
        self.start(record.host(seat), record.0.links[seat as usize - 1], task, party, self.draws)
    }

    /// A process of each party that does not refuse.
    pub fn join_all(&mut self, record: &Record, task: &Task) -> Vec<Process> {
        record.0.committee.parties().into_iter().filter_map(|party| self.join(record, task, party)).collect()
    }

    fn start(&mut self, host: usize, link: [u8; 64], task: &Task, party: u32, draw: u64) -> Option<Process> {
        if self.gone.contains(&link) {
            return None;
        }
        self.noted.extend(task.target.as_ref().map(|next| (host, next.joined())));
        let (fresh, at) = (self.net.seeds.get("draw", host, draw), &mut self.net.parties[host]);
        at.act_as(task.committee.keys.get(party as usize - 1)?);
        let (member, hello) =
            Member::join(&at.identity, task.clone(), party, &link, hosts::found(at, &link, task), &fresh)?;
        Some(Process {
            party,
            host,
            hello,
            next: 0,
            member,
            task: task.clone(),
            link,
            draw,
            past: Vec::new(),
        })
    }

    fn note(&mut self, host: usize, event: &'static str) {
        if !self.corrupt.contains(&host) {
            self.events.push(event);
        }
    }

    /// A start whose source repeats the draw of an earlier process. At an honest host it is an event.
    pub fn repeat(&mut self, p: &Process, task: &Task) -> Option<Process> {
        self.note(p.host, "repeated draw");
        self.start(p.host, p.link, task, p.party, p.draw)
    }

    /// A copy of a running process. At an honest host it is an event.
    pub fn copy(&mut self, p: &Process) -> Process {
        self.note(p.host, "copy");
        let mut twin = self.start(p.host, p.link, &p.task, p.party, p.draw).expect("the process had joined");
        for input in &p.past {
            match input {
                Input::Delivery(bytes, fault) => drop(self.run(&mut twin, bytes, *fault)),
                Input::Approval(context, message) => _ = self.approve(&mut twin, context, message),
            }
        }
        assert!(twin.member.view == p.member.view && twin.member.seen == p.member.seen);
        twin.next = p.next;
        twin
    }

    fn run(&mut self, p: &mut Process, delivery: &[u8], fault: Option<Switch>) -> Result<Vec<u8>, Abort> {
        p.past.push(Input::Delivery(delivery.to_vec(), fault));
        let host = &mut self.net.parties[p.host];
        host.act_as(&p.task.committee.keys[p.party as usize - 1]);
        fault.iter().for_each(|fault| fault.set(1));
        let watch = self.watched.filter(|watched| watched.0 == p.host).map(|watched| watched.1);
        watch.iter().for_each(|call| call(true));
        let answer = p.member.step(Some(&host.identity), delivery);
        watch.iter().for_each(|call| call(false));
        fault.iter().for_each(|fault| fault.set(0));
        answer
    }

    /// The host passes a delivery on, and stores a fresh share before its certificate leaves. After an erasure the
    /// reply is the bare end that a notice gives, and in key generation there is none.
    pub fn step(&mut self, p: &mut Process, delivery: &[u8]) -> Result<Vec<u8>, Abort> {
        self.step_with(p, delivery, None)
    }

    /// The same with a fault, which acts in this step alone. At an honest host it is an event.
    pub fn step_with(
        &mut self,
        p: &mut Process,
        delivery: &[u8],
        fault: Option<Switch>,
    ) -> Result<Vec<u8>, Abort> {
        if self.gone.contains(&p.link) {
            return if p.task.kind == Kind::Keygen { Err(Abort::OutOfTurn) } else { Ok(vec![DONE]) };
        }
        let fault =
            fault.or_else(|| self.planted.take_if(|planted| planted.0 == p.host).map(|planted| planted.1));
        fault.iter().for_each(|_| self.note(p.host, "fault"));
        let answer = self.run(p, delivery, fault)?;
        let host = &mut self.net.parties[p.host];
        match if answer == [DONE] { p.member.take_share(host.under(&p.link)) } else { None } {
            Some((share, certificate)) => {
                host.store(share);
                Ok(certificate)
            }
            None => Ok(answer),
        }
    }

    /// One message under the next number. None if the process refuses it or lacks tags or an approval.
    pub fn send(&mut self, p: &mut Process, kind: u8, body: &[u8]) -> Option<Vec<u8>> {
        self.send_with(p, kind, body, None)
    }

    /// The same with a fault.
    pub fn send_with(
        &mut self,
        p: &mut Process,
        kind: u8,
        body: &[u8],
        fault: Option<Switch>,
    ) -> Option<Vec<u8>> {
        let answer = self.step_with(p, &frame(p.next, kind, body), fault).ok()?;
        (answer.len() != 5 || answer[0] != LACK).then_some(())?;
        p.next += 1;
        Some(answer)
    }

    /// The caller approves a message for the record of the process.
    pub fn approve(&mut self, p: &mut Process, context: &[u8], message: &[u8]) -> bool {
        assert!(message != NEVER);
        p.past.push(Input::Approval(context.to_vec(), message.to_vec()));
        p.member.approve(&p.task.committee.name(), context, message)
    }

    /// The signed approval of a party.
    pub fn approval(
        &mut self,
        record: &Record,
        party: u32,
        key: &Key,
        context: &[u8],
        message: &[u8],
    ) -> Vec<u8> {
        assert!(message != NEVER);
        let (hedge, who) = (self.coins(), &record.0.committee);
        let host = &mut self.net.parties[record.host(party)];
        host.act_as(&who.keys[party as usize - 1]);
        approval(&host.identity, &who.name(), key, context, message, &hedge).unwrap()
    }

    /// An honest coordinator on the hellos of these processes and the book of the record.
    pub fn open(&self, record: &Record, task: &Task, processes: &[Process]) -> Option<Coordinator> {
        let hello = |party| processes.iter().find(|p| p.party == party).map(|p| p.hello.clone());
        let hellos: Vec<_> = task.committee.parties().into_iter().map(hello).collect();
        Coordinator::new(task.clone(), record.0.book.clone(), &hellos)
    }

    /// One round of an honest coordinator on timely links. Honest processes answer by the rules, and the call
    /// answers for the corrupt ones.
    pub fn round(
        &mut self,
        batch: &mut Coordinator,
        processes: &mut [Process],
        mut cheat: impl FnMut(&mut World, &mut Process, &[u8]) -> Option<Vec<u8>>,
    ) -> Event {
        let mut replies = Vec::new();
        for (party, delivery) in batch.outgoing() {
            let reply = processes.iter_mut().find(|p| p.party == party).and_then(|p| {
                if self.corrupt.contains(&p.host) {
                    cheat(self, p, &delivery)
                } else {
                    self.step(p, &delivery).ok()
                }
            });
            replies.push((party, reply));
        }
        batch.incoming(replies)
    }

    /// Rounds until an event other than Continue.
    pub fn serve(
        &mut self,
        batch: &mut Coordinator,
        processes: &mut [Process],
        mut cheat: impl FnMut(&mut World, &mut Process, &[u8]) -> Option<Vec<u8>>,
    ) -> Event {
        loop {
            match self.round(batch, processes, &mut cheat) {
                Event::Continue => {}
                event => return event,
            }
        }
    }

    /// A newcomer takes gifts on a task that its caller approves, stores its share and gives its receipt.
    pub fn take(&mut self, next: &Record, task: &Task, party: u32, gifts: &[u8]) -> Result<Vec<u8>, Abort> {
        let (hedge, link) = (self.coins(), &next.0.links[party as usize - 1]);
        if self.gone.contains(link) {
            return Err(Abort::OutOfTurn);
        }
        self.noted.push((next.host(party), next.0.committee.joined()));
        let host = &mut self.net.parties[next.host(party)];
        host.act_as(&next.0.committee.keys[party as usize - 1]);
        let (share, receipt) = receive(&host.identity, task, party, link, host.under(link), gifts, &hedge)?;
        if hosts::barred(host, &share.sharing.name) {
            return Err(Abort::NotApproved);
        }
        host.store(share);
        Ok(receipt)
    }

    /// A resharing in which all follow the rules, up to the receipts. It gives the new sharing and the proof of the move.
    pub fn reshare(&mut self, old: &Record, from: &Sharing, next: &Record) -> Option<(Sharing, Vec<u8>)> {
        let task = old.moving(from, next);
        let mut processes = self.join_all(old, &task);
        let mut batch = self.open(old, &task, &processes)?;
        let event = self.serve(&mut batch, &mut processes, |world, p, delivery| world.step(p, delivery).ok());
        matches!(event, Event::Gifts).then_some(())?;
        let take = |(party, gifts): (u32, Vec<u8>)| self.take(next, &task, party, &gifts).ok();
        let receipts: Option<Vec<_>> = batch.gifts().into_iter().map(take).collect();
        Some((
            Sharing::made(&batch.shape.session, &batch.view, from.key.clone()),
            batch.erasure_proof(&receipts?)?,
        ))
    }

    /// A party of the record is shown the proof of a move from its name (Rule A). It gives whether a share went.
    pub fn erase(&mut self, record: &Record, party: u32, task: &Task, proof: &[u8]) -> bool {
        let (spare, k) = (self.coins(), party as usize - 1);
        let (host, link) = (&mut self.net.parties[record.host(party)], record.0.links[k]);
        host.link = link;
        let done = host.erase(task, k, &link, proof, &spare);
        if host.link != link {
            self.gone.push(link);
        }
        done
    }

    /// The same for a name that was given up (Rule B), on a task that the caller approves.
    pub fn erase_abandoned(&mut self, record: &Record, party: u32, task: &Task, proof: &[u8]) -> bool {
        let link = record.0.links[party as usize - 1];
        let host = &self.net.parties[record.host(party)];
        let Held::Whole(share) = host.under(&link) else { return false };
        let done = may_erase_abandoned(share, &record.0.committee, task, proof);
        if done {
            self.discard(record, party);
        }
        done
    }

    /// The host drops its share and both seeds for this record with no test: Rule B has passed, the purpose is given up, or a
    /// looser rule has it do so.
    pub fn discard(&mut self, record: &Record, party: u32) {
        let (spare, k) = (self.coins(), party as usize - 1);
        let (host, link) = (&mut self.net.parties[record.host(party)], record.0.links[k]);
        host.older.retain(|share| **share.link != link);
        host.share.take_if(|share| **share.link == link);
        host.act_as(&record.0.committee.keys[k]);
        if host.identity.public == record.0.committee.keys[k] && !Switch::KeptMaster.on() {
            host.identity = host.others.pop().unwrap_or_else(|| super::task::Identity::new(&spare).unwrap());
        }
        self.gone.push(link);
    }

    /// All that a corrupt host holds, with its identity for this record in use, and its link seed.
    pub fn own(&mut self, record: &Record, party: u32) -> (&mut Party, [u8; 64]) {
        assert!(self.corrupt.contains(&record.host(party)), "the party is honest");
        self.disk(record, party)
    }

    /// A read of, or a write to, the disk of a host, which is an event under this name at an honest one.
    pub fn reach(&mut self, record: &Record, party: u32, event: &'static str) -> (&mut Party, [u8; 64]) {
        self.note(record.host(party), event);
        self.disk(record, party)
    }

    fn disk(&mut self, record: &Record, party: u32) -> (&mut Party, [u8; 64]) {
        let link = record.0.links[party as usize - 1];
        let host = &mut self.net.parties[record.host(party)];
        host.act_as(&record.0.committee.keys[party as usize - 1]);
        (host, if self.gone.contains(&link) { [0; 64] } else { link })
    }

    /// The next step at the host of this party has this fault.
    pub fn plant(&mut self, record: &Record, party: u32, fault: Switch) {
        self.planted = Some((record.host(party), fault));
    }

    /// A start on a task that a fault has changed in the memory of the host, which is an event at an honest one.
    pub fn join_faulty(&mut self, record: &Record, task: &Task, party: u32) -> Option<Process> {
        self.note(record.host(party), "fault");
        self.join(record, task, party)
    }

    /// A delivery for which a host of several parties passes the identity of another one, which is an event.
    pub fn step_as(
        &mut self,
        p: &mut Process,
        delivery: &[u8],
        record: &Record,
        other: u32,
    ) -> Option<Vec<u8>> {
        self.note(p.host, "sibling's identity");
        let host = &mut self.net.parties[record.host(other)];
        host.act_as(&record.0.committee.keys[other as usize - 1]);
        p.member.step(Some(&host.identity), delivery).ok()
    }

    /// The call runs before and after each later step at the host of this party, with true and with false. It serves
    /// a later read of what the steps leave in memory, which is an event under this name at an honest host.
    pub fn watch(&mut self, record: &Record, party: u32, event: &'static str, call: fn(bool)) {
        self.note(record.host(party), event);
        self.watched = Some((record.host(party), call));
    }

    /// The stored form of a party's share, for one that can write to it and not read it, which is an event at an
    /// honest host. With a key, the host also keeps a tag on these bytes, and tests it at each load.
    pub fn writer(&mut self, record: &Record, party: u32, keyed: bool) -> Store {
        self.note(record.host(party), "writer");
        let bytes = self.stored(record, party).expect("a stored share").to_bytes().to_vec();
        let key = keyed.then(|| self.net.seeds.get("key of tags", record.host(party), 0));
        let tag = key.map(|key| (key, Store::tag(&key, &bytes)));
        Store { host: record.host(party), link: record.0.links[party as usize - 1], bytes, tag }
    }

    /// One overwrite of the stored form of a party's share from place at, and a new start. It is an event at an honest host.
    pub fn overwrite(&mut self, record: &Record, party: u32, at: usize, bytes: &[u8]) {
        let before = self.events.len();
        let mut store = self.writer(record, party, false);
        self.events[before..].fill("overwrite");
        store.write(at, bytes);
        self.load(&store);
    }

    /// A new start of a host that loads nothing more once a load has failed.
    pub fn load_until_failure(&mut self, store: &Store) {
        if self.net.parties[store.host].damaged.is_empty() {
            self.load(store);
        }
    }

    /// A new start of the host, which loads the store and tests it afresh, whatever an earlier start found.
    pub fn load(&mut self, store: &Store) {
        let passes = store.tag.is_none_or(|(key, tag)| Store::tag(&key, &store.bytes) == tag);
        let host = &mut self.net.parties[store.host];
        host.damaged.clear();
        host.restart(&store.link, if passes { &store.bytes } else { &[] });
    }

    /// The memory of a process of a corrupt host.
    pub fn inside<'a>(&self, p: &'a mut Process) -> &'a mut Member {
        assert!(self.corrupt.contains(&p.host), "the process is honest");
        &mut p.member
    }

    /// The bytes that the source of a host gave to a process, which is an event at an honest one.
    pub fn seen_draw(&mut self, p: &Process) -> [u8; 64] {
        self.note(p.host, "seen draw");
        self.net.seeds.get("draw", p.host, p.draw)
    }

    fn stored(&self, record: &Record, party: u32) -> Option<&Share> {
        match self.net.parties[record.host(party)].under(&record.0.links[party as usize - 1]) {
            Held::Whole(share) => Some(share),
            _ => None,
        }
    }

    /// Judge: whether this vector is the share that the party stores.
    pub fn is_share(&self, record: &Record, party: u32, guess: &[u32]) -> bool {
        self.stored(record, party).is_some_and(|share| share.s1.0 == guess)
    }

    /// Judge: the honest parties that store a share under the record and this name.
    pub fn holders(&self, record: &Record, name: &[u8; 64]) -> Vec<u32> {
        let honest = |&party: &u32| !self.corrupt.contains(&record.host(party));
        let holds =
            |&party: &u32| self.stored(record, party).is_some_and(|share| share.sharing.name == *name);
        record.0.committee.parties().into_iter().filter(honest).filter(holds).collect()
    }

    /// Judge: the count of coefficients in which a guess differs from s1, after the play.
    pub fn wrong(&self, record: &Record, guess: &[u32]) -> usize {
        self.with_key(record, |s1| s1.iter().zip(guess).filter(|pair| pair.0 != pair.1).count())
    }

    /// Judge: whether this vector is the point of the party on the polynomials through the first f + 1 stored shares.
    pub fn is_point(&self, record: &Record, party: u32, guess: &[u32]) -> bool {
        let who = &record.0.committee;
        let held = |party| Some((party, self.stored(record, party)?.s1.copy()));
        let (points, shares): (Vec<u32>, Vec<Shares>) =
            who.parties().into_iter().filter_map(held).take(who.f + 1).unzip();
        combine(&weights(&points, party), &shares, N1).0 == guess
    }

    /// Judge: a test that reads the true s1, after the play. The box and the judge of the module ideal take the key here before a play.
    pub fn with_key<T>(&self, record: &Record, test: impl FnOnce(&[u32]) -> T) -> T {
        let who = &record.0.committee;
        let held = |party| Some((party, self.stored(record, party)?.s1.copy()));
        let (points, shares): (Vec<u32>, Vec<Shares>) =
            who.parties().into_iter().filter_map(held).take(who.f + 1).unzip();
        test(&combine(&weights(&points, 0), &shares, N1).0)
    }

    /// Judge: "forgery" if the guess of s1 signs [NEVER] under the key for the stock verifiers, and else "no key".
    pub fn judge(&self, key: &Key, guess: &[u32]) -> String {
        let made = forge(key.encoded(), NEVER, guess);
        let passes = made.is_some_and(|sig| stock::verifies(key.encoded(), b"", NEVER, &sig));
        self.outcome(if passes { "forgery" } else { "no key" })
    }

    /// Judge: the honest parties that a book marks as liars, or as silent.
    pub fn named(&self, record: &Record, book: &Book) -> (Vec<u32>, Vec<u32>) {
        let honest = |marks: &[bool]| {
            let marked = record.0.committee.parties().into_iter().filter(|&party| marks[party as usize - 1]);
            marked.filter(|&party| !self.corrupt.contains(&record.host(party))).collect()
        };
        (honest(&book.lied), honest(&book.silent))
    }

    /// An outcome, with the count of corrupt hosts and the events at honest ones.
    pub fn outcome(&self, text: &str) -> String {
        let mut events = self.events.clone();
        events.sort();
        let mut out = format!("{text} (corrupt {}", self.corrupt.len() - self.strangers.len());
        out += if self.posed { ", strangers" } else { "" };
        for run in events.chunk_by(|a, b| a == b) {
            out += &format!(", {} {}", run[0], run.len());
        }
        out + ")"
    }
}
