//! Hosts, a coordinator with a stock of spare sessions, and the simulated network between them.
use super::Keys;
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To};
use rime_earned::{Abort, Account, Answer, Coordinator, File, Host, Limits, Parties, Session};
use std::collections::VecDeque;

/// The account of the coordinator.
pub const LEAD: Account = [7; 32];
pub const LIMITS: Limits = Limits { accounts: 4, sessions: 64, files: 2, bytes: 1 << 22 };
/// The second after the date at which processes take up their keys.
pub const NOW: u64 = 1_800_000_001;

/// Why a session stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Halt {
    /// The party at this place among all, from 0, gave no reply.
    Party(usize, Silence<Abort>),
    /// The coordinator stopped.
    Coordinator(Abort),
}
/// The parties of a set, from 0.
pub fn ids(set: Parties) -> Vec<usize> {
    (0..64).filter(|i| set >> i & 1 == 1).collect()
}

/// A key with a host for each party that has started, and a coordinator.
pub struct World {
    pub keys: Keys,
    pub file: Vec<u8>,
    pub coordinator: Box<Coordinator>,
    pub hosts: Vec<Option<Host>>,
    pub seeds: Seeds,
    /// The spare sessions, oldest first, and the number to keep.
    pub stock: VecDeque<(Parties, Session)>,
    pub spare: usize,
    /// The sessions that the driver of the benchmark has begun and not yet put in stock.
    pub opening: Vec<super::counted::Opening>,
    /// The calls of meet, which number new processes, the sessions begun and used, the asks, and the waits.
    pub started: u64,
    pub begun: u64,
    pub used: u64,
    pub asks: u64,
    pub waits: u64,
    /// Whether the coordinator lies: `taken` sets echoes, and it names the best index without `serves`.
    pub lies: bool,
}

impl World {
    /// The coordinator of a key, with no process yet.
    pub fn new(keys: &Keys, file: &[u8], seeds: Seeds, spare: usize) -> World {
        World::metered(&mut Meter::new(0), keys, file, seeds, spare)
    }
    /// The same, with the coordinator's check of the key, its file and its tables on a meter.
    pub fn metered(meter: &mut Meter, keys: &Keys, file: &[u8], seeds: Seeds, spare: usize) -> World {
        let coordinator = meter.coordinator(|| {
            let group = keys.group();
            let installed = File::install(&group, file).expect("a file");
            Box::new(Coordinator::new(group, installed).expect("a file of the key"))
        });
        let n = coordinator.group().row().parties();
        World {
            keys: keys.clone(),
            file: file.to_vec(),
            coordinator,
            hosts: (0..n).map(|_| None).collect(),
            seeds,
            stock: VecDeque::new(),
            spare,
            opening: Vec::new(),
            started: 0,
            begun: 0,
            used: 0,
            asks: 0,
            waits: 0,
            lies: false,
        }
    }
    /// A new key on a row for tests, under the stored file.
    pub fn on(row: u8, seeds: Seeds, spare: usize) -> World {
        let n = rime_earned::Row::find(row).expect("a row").parties();
        let keys = Keys::make(&mut Meter::new(n), row, seeds, 1).expect("a key");
        World::new(&keys, &keys.file(super::cores()), seeds, spare)
    }
    pub fn gid(&self) -> [u8; 64] {
        *self.coordinator.group().gid()
    }
    pub fn lead(&self) -> &Coordinator {
        &self.coordinator
    }
    pub fn everyone(&self) -> Parties {
        self.coordinator.group().row().everyone()
    }
    /// The set of the last T parties.
    pub fn last_set(&self) -> Parties {
        let row = self.coordinator.group().row();
        row.everyone() & !((1 << (row.parties() - row.threshold())) - 1)
    }
    /// The replies, under the echoes that the session expects if the coordinator lies. A wait stays as it is.
    fn taken(&self, session: &Session, mut replies: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
        for (place, reply) in replies.iter_mut().enumerate().filter(|x| self.lies && x.1.len() > 16) {
            reply[..16].copy_from_slice(&rime_earned::units::coordinator::expected(session, place));
        }
        replies
    }
    /// A new process of party i, which takes up the key, admits the coordinator and installs its file.
    pub fn process(&self, i: usize, number: u64) -> Host {
        let mut name = [0; 32];
        name[..8].copy_from_slice(&number.to_le_bytes());
        let mut host = Host::new(&[i as u8; 32], &name, LIMITS);
        assert!(host.take_up(self.keys.signer(i), NOW - 1));
        host.admit(&LEAD).expect("room");
        host.grant(&LEAD, &self.gid(), 1 << 40).expect("an account");
        host.install(&LEAD, &self.gid(), &self.file).expect("a file");
        host
    }
    /// Starts the parties of a set that have no process, and files their approval of the set.
    pub fn meet(&mut self, set: Parties) {
        let (gid, missing) = (self.gid(), ids(set).into_iter().filter(|&i| self.hosts[i].is_none()));
        let missing: Vec<usize> = missing.collect();
        let (this, number) = (&*self, self.started);
        let made: Vec<Host> = std::thread::scope(|s| {
            let jobs: Vec<_> = missing.iter().map(|&i| big(s, move || this.process(i, number))).collect();
            jobs.into_iter().map(|job| job.join().expect("a process")).collect()
        });
        self.started += 1;
        missing.into_iter().zip(made).for_each(|(i, host)| self.hosts[i] = Some(host));
        ids(set).into_iter().for_each(|i| self.host(i).approve_set(&gid, set));
    }
    /// Ends the processes of these parties. The spare sessions that hold one of them are lost.
    pub fn crash(&mut self, set: Parties) {
        ids(set).into_iter().for_each(|i| self.hosts[i] = None);
        self.opening.clear();
        let (lost, kept): (Vec<_>, Vec<_>) = self.stock.drain(..).partition(|s| s.0 & set != 0);
        self.stock = kept.into();
        lost.iter().for_each(|s| self.expire(s.0, &s.1));
    }
    pub fn host(&mut self, i: usize) -> &mut Host {
        self.hosts[i].as_mut().expect("a process")
    }
    /// One round of requests to the listed parties.
    pub fn round(
        &mut self,
        meter: &mut Meter,
        to: &[usize],
        requests: &[Vec<u8>],
    ) -> Result<Vec<Vec<u8>>, Halt> {
        let (seeds, count) = (self.seeds, self.begun);
        let replies = meter.round(to, &mut self.hosts, To::Each(requests), |i, host, request| {
            let host = host.as_mut().ok_or(Abort::Refused)?;
            host.request(&LEAD, &seeds.get("fresh", i, count), NOW + count, request)
        });
        all(replies).map_err(|(place, why)| Halt::Party(to[place], why))
    }
    /// Drops a session at each signer that still runs, past the meter.
    pub fn expire(&mut self, set: Parties, session: &Session) {
        for (place, i) in ids(set).into_iter().enumerate() {
            if let (Some(host), Some(cm)) = (&mut self.hosts[i], session.handle(place)) {
                host.expire(&LEAD, &cm);
            }
        }
    }
    /// Expire of a used session, as a delivery of its handle to each signer.
    pub fn end(&mut self, meter: &mut Meter, to: &[usize], handles: &[Vec<u8>]) {
        meter.deliver(to, &mut self.hosts, To::Each(handles), |_, host, cm| {
            let (Some(host), Ok(cm)) = (host, cm.try_into()) else { return Err(Abort::Malformed) };
            host.expire(&LEAD, cm);
            Ok(())
        });
    }
    /// Steps 1 to 3 of a new session, in the given phase. The session joins the stock.
    pub fn open(&mut self, meter: &mut Meter, set: Parties, phase: Phase) -> Result<(), Halt> {
        let to = ids(set);
        self.begun += 1;
        meter.begin(phase);
        let seed = self.seeds.get("session", 0, self.begun);
        let begun = meter.coordinator(|| self.coordinator.begin(set, &seed));
        let (session, requests) = begun.map_err(Halt::Coordinator)?;
        let replies = self.round(meter, &to, &requests)?;
        let replies = self.taken(&session, replies);
        let next = meter.coordinator(|| session.committed(&self.coordinator, &replies));
        let (session, requests) = next.map_err(Halt::Coordinator)?;
        let replies = self.round(meter, &to, &requests)?;
        let replies = self.taken(&session, replies);
        let opened =
            if self.lies { rime_earned::units::coordinator::opened_by_a_liar } else { Session::opened };
        let next = meter.coordinator(|| opened(session, &self.coordinator, &replies));
        let (session, requests) = next.map_err(Halt::Coordinator)?;
        let replies = self.round(meter, &to, &requests)?;
        let replies = self.taken(&session, replies);
        let next = meter.coordinator(|| session.refined(&self.coordinator, &replies));
        self.stock.push_back((set, next.map_err(Halt::Coordinator)?));
        Ok(())
    }
    /// Puts a session that has passed Refine in stock. named counts the attempts that had an offset.
    pub fn shelve(&mut self, set: Parties, _named: usize, session: Session) {
        self.stock.push_back((set, session));
    }
    /// The oldest spare session of a set.
    pub fn take(&mut self, set: Parties) -> Session {
        let at = self.stock.iter().position(|s| s.0 == set).expect("a spare session");
        self.stock.remove(at).expect("a session").1
    }
    /// No row of this crate counts flags.
    pub fn flags(&mut self, _live: usize, _replies: &[Vec<u8>]) {}
    /// The file of the row in use.
    pub fn file(&self) -> &[u8] {
        &self.file
    }
    pub fn in_stock(&self, set: Parties) -> usize {
        self.stock.iter().filter(|s| s.0 == set).count()
    }
    /// Fills the stock of a set ahead of the message.
    pub fn fill(&mut self, meter: &mut Meter, set: Parties) -> Result<(), Halt> {
        while self.in_stock(set) < self.spare {
            self.open(meter, set, Phase::Offline)?;
        }
        Ok(())
    }
    /// One request of Respond, with the sessions that a wait asks for. Replies to the repeat skip `taken`.
    fn respond(
        &mut self,
        meter: &mut Meter,
        set: Parties,
        session: Session,
        requests: &[Vec<u8>],
    ) -> Result<(Session, Answer), Halt> {
        let to = ids(set);
        self.asks += 1;
        let replies = self.round(meter, &to, requests)?;
        let replies = self.taken(&session, replies);
        let next = meter.coordinator(|| session.responded(&self.coordinator, &replies));
        let (session, answer) = next.map_err(Halt::Coordinator)?;
        let Answer::Waiting(places) = answer else { return Ok((session, answer)) };
        self.waits += 1;
        for _ in 0..self.coordinator.refill() {
            self.open(meter, set, Phase::Online)?;
        }
        let again = meter.coordinator(|| session.again(&self.coordinator));
        let (session, requests) = again.map_err(Halt::Coordinator)?;
        let to: Vec<usize> = places.iter().map(|&place| to[place]).collect();
        let replies = self.round(meter, &to, &requests)?;
        meter.coordinator(|| session.responded(&self.coordinator, &replies)).map_err(Halt::Coordinator)
    }
    /// Steps 4 to 6 on the oldest spare session of the set. It gives None if the session yields no signature.
    pub fn finish(
        &mut self,
        meter: &mut Meter,
        set: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Option<Vec<u8>>, Halt> {
        let (to, session) = (ids(set), self.take(set));
        let attempts = self.coordinator.group().row().attempts() as u64;
        let handles: Vec<_> =
            (0..to.len()).filter_map(|place| session.handle(place)).map(Vec::from).collect();
        self.used += 1;
        meter.begin(Phase::Online);
        if session.in_play() == 0 {
            meter.attempts(attempts, 0);
            self.end(meter, &to, &handles);
            return Ok(None);
        }
        let next = meter.coordinator(|| session.reveal(&self.coordinator, ctx, msg));
        let (session, requests) = next.map_err(Halt::Coordinator)?;
        let replies = self.round(meter, &to, &requests)?;
        let replies = self.taken(&session, replies);
        let next = meter.coordinator(|| session.revealed(&self.coordinator, &replies));
        let (session, requests) = next.map_err(Halt::Coordinator)?;
        let replies = self.round(meter, &to, &requests)?;
        let replies = self.taken(&session, replies);
        let next = meter.coordinator(|| session.flagged(&self.coordinator, &replies));
        let mut session = next.map_err(Halt::Coordinator)?;
        meter.attempts(attempts, session.in_play() as u64);
        let mut signature = None;
        while signature.is_none() {
            let Some((asking, requests)) = meter.coordinator(|| session.ask(&self.coordinator)) else {
                break;
            };
            let answer;
            (session, answer) = self.respond(meter, set, asking, &requests)?;
            if let Answer::Signed(sig) = answer {
                signature = Some(sig);
            }
        }
        self.end(meter, &to, &handles);
        Ok(signature)
    }
    /// Runs sessions of a set until one gives a signature, which stock verifiers must accept. The stock is filled
    /// beside the sessions in use. With no spare session the first three steps come after the message.
    pub fn sign(&mut self, meter: &mut Meter, set: Parties, ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Halt> {
        let gid = self.gid();
        self.meet(set);
        ids(set).into_iter().for_each(|i| self.host(i).approve_message(&gid, ctx, msg));
        for _ in 0..400 {
            self.fill(meter, set)?;
            if self.in_stock(set) == 0 {
                self.open(meter, set, Phase::Online)?;
            }
            if let Some(sig) = self.finish(meter, set, ctx, msg)? {
                meter.signed_stock(self.coordinator.group().public_key(), ctx, msg, &sig);
                ids(set).into_iter().for_each(|i| self.host(i).withdraw_message(&gid, ctx, msg));
                return Ok(sig);
            }
        }
        panic!("no end")
    }
}
/// A thread with room for the deep calls of a load.
fn big<'s, T: Send + 's>(
    s: &'s std::thread::Scope<'s, '_>,
    job: impl FnOnce() -> T + Send + 's,
) -> std::thread::ScopedJoinHandle<'s, T> {
    std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, job).expect("a thread")
}
