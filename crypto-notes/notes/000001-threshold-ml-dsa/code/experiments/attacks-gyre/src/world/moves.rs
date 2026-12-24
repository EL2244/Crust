//! Hosts and callers at moves and erasures, the host of a coordinator, and the judge on loss of the key.
use super::super::circuit::{N1, apply};
use super::super::coordinator::{Book, Coordinator, Event};
use super::super::finish::Key;
use super::super::message::{Abort, DONE};
use super::super::newcomer::receive;
use super::super::online::request;
use super::super::poly::{combine, weights};
use super::super::task::{Held, Kind, Sharing, Task};
use super::{Process, Record, World};
use crate::switch::Switch;
use harness::stock;
use mldsa::ring::{centre, sub};

/// The host of an honest coordinator, which reads the links of its members.
#[derive(Default)]
pub struct Post {
    kept: Vec<u32>,
    ends: Vec<u32>,
    waiting: Vec<(u32, Vec<u8>)>,
    /// The party whose next reply misses its round.
    pub late: Option<u32>,
}

/// The notice of erasure for a batch of this task.
fn notice(task: &Task) -> Vec<u8> {
    match Switch::NoticeKept.on() || Switch::NoticeSecond.on() {
        true => vec![DONE],
        false => [&[15], &task.sharing.as_ref().unwrap().name[..], &task.committee.name()].concat(),
    }
}

impl Post {
    /// A message on the link of a process while no round is open. A notice is kept, and all else is dropped.
    fn aside(&mut self, p: &Process, message: &[u8]) {
        let first = message == [DONE] && !self.ends.contains(&p.party);
        if message == notice(&p.task) && !(first && Switch::NoticeSecond.on()) {
            self.kept.push(p.party);
        }
        self.ends.extend(first.then_some(p.party));
    }

    /// What the host passes in this round, after this reply has come in time.
    fn pass(&mut self, party: u32, reply: Option<Vec<u8>>) -> Option<Vec<u8>> {
        if self.kept.contains(&party) {
            return Some(vec![DONE]);
        }
        self.waiting.extend(reply.map(|reply| (party, reply)));
        Some(self.waiting.remove(self.waiting.iter().position(|next| next.0 == party)?).1)
    }
}

impl World {
    /// These hosts run keys that the adversary made. They are corrupt, and an outcome names them if a record lists one.
    pub fn with_strangers(mut self, hosts: &[usize]) -> World {
        self.corrupt.extend(hosts);
        self.strangers = hosts.to_vec();
        self
    }

    /// A second record of the same hosts for a move, with the same identity keys if one master seed serves both.
    pub fn record_on_keys(&mut self, of: &Record, origin: [u8; 64], parent: [u8; 64]) -> Record {
        if !Switch::OneMaster.on() {
            return self.record_from(&of.0.places, of.0.committee.t, of.0.committee.f, origin, parent);
        }
        let mut group = of.0.clone();
        group
            .places
            .iter()
            .zip(&group.committee.keys)
            .for_each(|(&host, key)| self.net.parties[host].act_as(key));
        self.net.link(&mut group, origin, parent);
        Record(group)
    }

    /// Whether callers approve the sizes of a new committee.
    pub fn callers_take(&self, next: &Record) -> bool {
        let who = &next.0.committee;
        Switch::SmallTarget.on() || who.keys.len() - who.f >= who.t
    }

    /// A delivery that did not come from the coordinator of the process, which is an event at an honest host.
    pub fn intrude(&mut self, p: &mut Process, delivery: &[u8]) -> Result<Vec<u8>, Abort> {
        self.note(p.host, "foreign delivery");
        self.step(p, delivery)
    }

    /// A reply of a process reaches the host ahead of the next round, which is an event. The host takes it if the
    /// batch lists the hello of this process.
    pub fn stray(&mut self, post: &mut Post, batch: &Coordinator, p: &Process, reply: Vec<u8>) {
        self.note(p.host, "stray reply");
        let listed = batch.shape.listed.contains(&p.party);
        let own = batch.log[0].common.windows(p.hello.len()).any(|bytes| bytes == p.hello);
        post.waiting.extend((listed && (own || Switch::AnyProcess.on())).then_some((p.party, reply)));
    }

    /// The host of a process is shown the proof of a move. It sends its notice on the link, and erases.
    pub fn erase_with_notice(
        &mut self,
        post: &mut Post,
        record: &Record,
        p: &Process,
        task: &Task,
        proof: &[u8],
    ) {
        post.aside(p, &notice(&p.task));
        assert!(self.erase(record, p.party, task, proof));
    }

    /// One round through the host of the coordinator. A process that has ended sends nothing. Without a round that
    /// is read, as at the lock of a signing batch, replies come aside.
    pub fn round_by_post(
        &mut self,
        post: &mut Post,
        batch: &mut Coordinator,
        all: &mut [Process],
        read: bool,
    ) -> Event {
        let mut replies = Vec::new();
        for (party, delivery) in batch.outgoing() {
            let p = all.iter_mut().find(|p| p.party == party).unwrap();
            let reply = if self.gone.contains(&p.link) { None } else { self.step(p, &delivery).ok() };
            reply.iter().filter(|_| !read).for_each(|reply| post.aside(p, reply));
            if post.late.take_if(|late| *late == party).is_some() {
                self.note(p.host, "late reply");
                post.waiting.extend(reply.filter(|_| Switch::OldReplies.on()).map(|reply| (party, reply)));
                replies.push((party, None));
            } else {
                replies.push((party, post.pass(party, reply)));
            }
        }
        batch.incoming(replies)
    }

    /// A newcomer that also sits in a record that was given up takes the gifts for the next one.
    pub fn take_next(
        &mut self,
        next: &Record,
        task: &Task,
        party: u32,
        gifts: &[u8],
        given_up: &Record,
    ) -> Vec<u8> {
        let receipt = self.take(next, task, party, gifts).unwrap();
        let seat = given_up.0.places.iter().position(|&host| host == next.host(party));
        if let Some(seat) = seat.filter(|_| Switch::EraseAtStore.on()) {
            self.discard(given_up, seat as u32 + 1);
        }
        receipt
    }

    /// A newcomer crashes before its write ends. It gives the acknowledgement if this has left.
    pub fn take_and_crash(
        &mut self,
        next: &Record,
        task: &Task,
        party: u32,
        gifts: &[u8],
    ) -> Option<Vec<u8>> {
        self.note(next.host(party), "crash");
        let hedge = self.coins();
        let (host, link) = self.disk(next, party);
        let made = receive(&host.identity, task, party, &link, host.under(&link), gifts, &hedge).unwrap();
        Switch::ReceiptFirst.on().then_some(made.1)
    }

    /// Two processes of a newcomer decode two sets of gifts side by side, and then write in turn to the one entry of
    /// the seed.
    pub fn take_two(
        &mut self,
        next: &Record,
        task: &Task,
        party: u32,
        gifts: [&[u8]; 2],
    ) -> [Option<Vec<u8>>; 2] {
        let hedge = self.coins();
        let (host, link) = self.disk(next, party);
        let made =
            gifts.map(|gifts| receive(&host.identity, task, party, &link, host.under(&link), gifts, &hedge));
        made.map(|made| {
            let (share, receipt) = made.ok()?;
            (Switch::StoreRace.on() || matches!(host.under(&link), Held::Nothing)).then_some(())?;
            host.share.take_if(|old| **old.link == link);
            host.store(share);
            Some(receipt)
        })
    }

    /// Rule A at a host that also holds a share under another record.
    pub fn erase_beside(
        &mut self,
        record: &Record,
        party: u32,
        task: &Task,
        proof: &[u8],
        other: &Record,
    ) -> bool {
        let done = self.erase(record, party, task, proof);
        let seat = other.0.places.iter().position(|&host| host == record.host(party)).unwrap() as u32 + 1;
        let name = task.sharing.as_ref().unwrap().name;
        if done
            && Switch::EraseByName.on()
            && self.stored(other, seat).is_some_and(|s| s.sharing.name == name)
        {
            self.discard(other, seat);
        }
        done
    }

    /// Rule B on the approval of the holder's caller. It approves a task whose new record has a purpose that it
    /// noted at a join or a take, or on the word of the callers of more than f parties of the old record that it
    /// noted. The callers of corrupt parties give each word.
    pub fn erase_on_approval(
        &mut self,
        record: &Record,
        party: u32,
        old: &Record,
        task: &Task,
        proof: &[u8],
    ) -> bool {
        let purpose = task.target.as_ref().unwrap().joined();
        let noted = |host: usize| self.noted.contains(&(host, purpose));
        let words = old.0.places.iter().filter(|&&i| noted(i) || self.corrupt.contains(&i)).count();
        let approved = noted(record.host(party)) || words > old.0.committee.f;
        (approved || Switch::WordToErase.on()) && self.erase_abandoned(record, party, task, proof)
    }

    /// The caller gives the purpose up. A seed with no name goes, with its master seed.
    pub fn give_up(&mut self, record: &Record, party: u32) {
        if self.stored(record, party).is_none() {
            self.discard(record, party);
        }
    }

    /// An operator erases a share by command, with no proof, which is an event.
    pub fn erase_by_command(&mut self, record: &Record, party: u32) {
        self.note(record.host(party), "command");
        self.discard(record, party);
    }

    /// The honest holders of a name whose shares lie on one sharing of the secret behind the key.
    fn true_holders(&self, record: &Record, name: &[u8; 64], key: &Key) -> Vec<u32> {
        let (holders, f) = (self.holders(record, name), record.0.committee.f);
        let short = |v: &[u32]| v.iter().all(|&x| centre(x).abs() <= 4);
        for choice in (0u32..1 << holders.len()).filter(|choice| choice.count_ones() as usize == f + 1) {
            let base: Vec<_> =
                (0..holders.len()).filter(|k| choice >> k & 1 == 1).map(|k| holders[k]).collect();
            let shares: Vec<_> =
                base.iter().map(|&party| self.stored(record, party).unwrap().s1.copy()).collect();
            let at = |point| combine(&weights(&base, point), &shares, N1);
            let (s1, t) = (at(0), key.t());
            let s2: Vec<_> = apply(&key.stock.a, &s1.0).0.iter().zip(t).map(|(&a, &t)| sub(t, a)).collect();
            if short(&s1.0) && short(&s2) {
                return holders
                    .iter()
                    .copied()
                    .filter(|&party| self.is_share(record, party, &at(party).0))
                    .collect();
            }
        }
        Vec::new()
    }

    /// Whether these parties, under a new honest coordinator, make a signature that the stock verifiers accept.
    fn signs(&mut self, record: &Record, sharing: &Sharing, parties: &[u32]) -> bool {
        let (task, who) = (record.task(Kind::Sign, Some(sharing), 8, 8), &record.0.committee);
        let mut clean = record.clone();
        clean.0.book = Book::new(&who.name(), who.keys.len(), who.f);
        (0..8).any(|_| {
            let mut all: Vec<_> =
                parties.iter().filter_map(|&party| self.join(record, &task, party)).collect();
            let Some(mut batch) = self.open(&clean, &task, &all) else { return false };
            self.serve(&mut batch, &mut all, |_, _, _| None);
            all.iter_mut().for_each(|p| _ = self.approve(p, b"", b"standing"));
            batch.sign(&request(b"", b"standing").unwrap(), &[], &[]);
            match self.serve(&mut batch, &mut all, |_, _, _| None) {
                Event::Signature(sig, _) => stock::verifies(sharing.key.encoded(), b"", b"standing", &sig),
                _ => false,
            }
        })
    }

    /// Judge: what the honest holders under these records can do alone. The key is lost if no name has f + 1 of
    /// them whose shares interpolate to its secret, and frozen if the holders of no name can sign. The counts of
    /// holders follow, by record.
    pub fn standing(&mut self, records: &[&Record], key: &Key) -> String {
        let (mut whole, mut signing, mut counts) = (0, 0, Vec::new());
        for record in records {
            let parties = record.0.committee.parties();
            let mut names: Vec<_> =
                parties.iter().filter_map(|&p| Some(self.stored(record, p)?.sharing.name)).collect();
            names.sort();
            names.dedup();
            counts.push(names.iter().map(|name| self.holders(record, name).len()).sum::<usize>());
            for name in names {
                let holders = self.true_holders(record, &name, key);
                whole += !holders.is_empty() as usize;
                let enough = holders.len() >= record.0.committee.t;
                signing +=
                    (enough && self.signs(record, &Sharing { key: key.clone(), name }, &holders)) as usize;
            }
        }
        let state = match (whole, signing) {
            (0, _) => "lost".to_string(),
            (_, 0) => "frozen".to_string(),
            _ => format!("{signing} of its names can sign"),
        };
        self.outcome(&format!("{state}, honest holders {counts:?}"))
    }
}
