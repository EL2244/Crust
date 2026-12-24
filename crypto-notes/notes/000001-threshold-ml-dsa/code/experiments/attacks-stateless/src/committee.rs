//! Four parties in key generation, as an adversary meets them.
//!
//! The parties and the honest coordinators are those of the crate. Their secrets come from fixed seeds that no play
//! forms, and their memory and disks are private to this module. So a play reaches an honest party only by requests and
//! by the events below: a restart, a copy, an older image, a new draw. A play holds the secrets of the corrupt party
//! ([Committee::insider]) and, if the committee has a coordinator that lies, its signature ([Committee::certify]).
//! [Committee::sign] and the calls whose names begin with judge read honest state, and serve only to form an outcome.
use harness::seed::fixed;
use nunatak_stateless::coordinator as signing;
use nunatak_stateless::keygen::coordinator::{Coordinator, Status};
use nunatak_stateless::keygen::seeds::{
    self, Bytes, Certificate, Dealing, Forward, Header, Hello, Item, Listed, Own, Purpose,
};
use nunatak_stateless::keygen::wire::{self, Reply, Request, Signatures};
use nunatak_stateless::keygen::{Disk, Party};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::oracle::{RULES, View};
use nunatak_stateless::{Abort, ext, party};

/// The coordinators that the callers name to each party. Only number 0 may lie.
const NAMED: usize = 3;

/// An answer on a link.
pub type Answer = Result<Vec<u8>, Abort>;
/// The network, which carries a request of an honest coordinator to a place and brings the answer.
pub type Net<'a> = &'a mut dyn FnMut(&mut Committee, usize, &[u8]) -> Answer;

/// The processes of one purpose. Process i below 4 starts at place i, and copies take the numbers from 4 on.
pub struct Committee {
    /// The purpose.
    pub purpose: Purpose,
    /// Its digest.
    pub pi: View,
    /// At each place, the process on the link of the coordinators.
    pub links: [usize; 4],
    corrupt: Option<usize>,
    liar: bool,
    running: Vec<Party>,
    drawn: u64,
}

/// The bytes of a disk at some time. A play can start a process on them, and cannot read them.
pub struct Image {
    place: usize,
    bytes: Vec<u8>,
}

/// The key pair of party i, or of coordinator i - 4.
fn identity(i: usize) -> (Vec<u8>, Vec<u8>) {
    let (key, secret) = ext::identity(&fixed("attacks-stateless/keygen/identity", i as u64));
    (key, secret.to_vec())
}

/// A party to which its caller has named all coordinators.
fn named(mut party: Party) -> Party {
    for k in 0..NAMED {
        party.name_coordinator(&identity(4 + k).0).expect("a name");
    }
    party
}

impl Committee {
    /// The parties of a task at their first draw, with one corrupt party or none. Coordinator 0 lies if liar is true.
    pub fn new(task: &str, corrupt: Option<usize>, liar: bool) -> Committee {
        let identities = [0, 1, 2, 3].map(|i| identity(i).0);
        let purpose = Purpose { task: task.as_bytes().to_vec(), identities, rules: RULES };
        let pi = purpose.digest();
        let mut c =
            Committee { purpose, pi, links: [0, 1, 2, 3], corrupt, liar, running: Vec::new(), drawn: 0 };
        c.running = (0..4).map(|i| c.started(i, 0)).collect();
        c
    }

    /// Party i at its first draw, on the fresh bytes of this number.
    fn started(&self, i: usize, fresh: u64) -> Party {
        let bytes = fixed(&format!("attacks-stateless/keygen/fresh/{i}"), fresh);
        named(Party::new(i, &self.purpose, &identity(i).1, &bytes).expect("a party"))
    }

    /// The place of a process.
    pub fn place(&self, process: usize) -> usize {
        self.running[process].disk().me
    }

    /// The answer of a process to the bytes of a request.
    pub fn answer(&mut self, process: usize, request: &[u8]) -> Answer {
        self.running[process].answer(request)
    }

    /// The answer on the link of a place.
    pub fn carry(&mut self, place: usize, request: &[u8]) -> Answer {
        self.answer(self.links[place], request)
    }

    /// The reply of a process to a request.
    pub fn ask(&mut self, process: usize, request: &Request) -> Result<Reply, Abort> {
        Ok(Reply::decode_named(&self.answer(process, &request.encode())?)?.1)
    }

    /// The outcome of a last delivery.
    pub fn deliver(&mut self, process: usize, delivery: &[u8]) -> (View, Result<(), Abort>) {
        self.running[process].finish_named(delivery)
    }

    /// The disk of a process, as its caller wrote it after the last call.
    pub fn image(&self, process: usize) -> Image {
        Image { place: self.place(process), bytes: self.running[process].disk().encode().to_vec() }
    }

    /// A party on the bytes of an image.
    fn restored(&self, image: &Image) -> Party {
        Party::restore(image.place, &self.purpose, &identity(image.place).1, &image.bytes).expect("a disk")
    }

    /// A process restarts from its last write.
    pub fn restart(&mut self, process: usize) {
        self.running[process] = self.restored(&self.image(process));
    }

    /// A copy starts on an image, beside the running party, and gets the next number.
    pub fn copy(&mut self, image: &Image) -> usize {
        self.running.push(self.restored(image));
        self.running.len() - 1
    }

    /// An older image takes the place of a disk. If the operator reports this, the party notes a loss.
    pub fn put_back(&mut self, process: usize, image: &Image, reported: bool) {
        let secret = identity(image.place).1;
        self.running[process] = match reported {
            true => {
                named(Party::after_loss(image.place, &self.purpose, &secret, &image.bytes).expect("a head"))
            }
            false => self.restored(image),
        };
    }

    /// A process drops its disk and draws a new purpose seed, under this draw number. Numbers start at 0.
    pub fn draw(&mut self, process: usize, number: u8) {
        let place = self.place(process);
        self.drawn += 1;
        let fresh = fixed(&format!("attacks-stateless/keygen/fresh/{place}"), self.drawn);
        self.running[process] = match number {
            0 => self.started(place, self.drawn),
            _ => named(
                Party::redraw(place, &self.purpose, &identity(place).1, number, &fresh).expect("a draw"),
            ),
        };
    }

    /// Two requests meet one disk, each in a process that starts on it. In turn, the second reads what the first wrote.
    /// A race is modelled by its effect: both read the disk before either writes, both replies leave, and the later
    /// write stays. One process goes on from that write.
    pub fn two_requests(
        &mut self,
        process: usize,
        both: [&Request; 2],
        race: bool,
    ) -> [Result<Reply, Abort>; 2] {
        let before = self.image(process);
        both.map(|request| {
            let read = if race { self.restored(&before) } else { self.restored(&self.image(process)) };
            self.running[process] = read;
            self.ask(process, request)
        })
    }

    /// The secrets of the corrupt party.
    pub fn insider(&self) -> Insider {
        let me = self.corrupt.expect("a corrupt party");
        let sigma = self.started(me, 0).disk().sigma;
        Insider { me, sigma, secret: identity(me).1, pi: self.pi, ids: self.purpose.identities.clone() }
    }

    /// A further process of the corrupt party, with its purpose seed and no other write.
    pub fn another_insider(&mut self) -> usize {
        self.running.push(self.started(self.corrupt.expect("a corrupt party"), 0));
        self.running.len() - 1
    }

    /// A certificate of coordinator 0, which signs any list if it lies.
    pub fn certify(&self, list: &Listed, accepts: &Signatures) -> Option<Box<Certificate>> {
        assert!(self.liar, "no named coordinator lies");
        let (key, secret) = identity(4);
        let lambda = seeds::list_digest(&self.pi, list);
        Some(Box::new(
            Certificate::make(&self.pi, &lambda, accepts.clone(), &key, &secret).expect("a signature"),
        ))
    }

    /// Fresh bytes for the stamps of a coordinator.
    fn stamps(&mut self) -> [u8; 32] {
        self.drawn += 1;
        fixed("attacks-stateless/keygen/stamps", self.drawn)
    }

    /// Coordinator k as the first one of the purpose.
    pub fn first(&mut self, k: usize) -> Honest {
        let ((key, secret), fresh) = (identity(4 + k), self.stamps());
        Honest::on(k, Coordinator::new(&self.purpose, &key, &secret, &fresh).expect("a coordinator"))
    }

    /// Coordinator k, which takes over and holds nothing.
    pub fn taking_over(&mut self, k: usize) -> Honest {
        let ((key, secret), fresh) = (identity(4 + k), self.stamps());
        let all: Vec<Vec<u8>> = (0..NAMED).map(|k| identity(4 + k).0).collect();
        Honest::on(
            k,
            Coordinator::take_over(&self.purpose, &key, &secret, &fresh, &all).expect("a coordinator"),
        )
    }

    /// A coordinator after a restart from its last write.
    pub fn restarted(&mut self, old: Honest) -> Honest {
        let ((key, secret), fresh) = (identity(4 + old.number), self.stamps());
        let all: Vec<Vec<u8>> = (0..NAMED).map(|k| identity(4 + k).0).collect();
        let again = Coordinator::restart(&self.purpose, &key, &secret, &fresh, &all, &old.disk);
        Honest::on(old.number, again.expect("a restart"))
    }

    /// The signature on a message by the signers on the stored keys of three processes, under an honest coordinator
    /// that goes twice through all six choices of roles. None if a process has no keys or the signing fails.
    pub fn sign(&self, who: [usize; 3], message: &[u8]) -> Option<Vec<u8>> {
        assert!(message != crate::NEVER, "nobody approves this message");
        let mut signers: [Option<party::Party>; 4] = [None, None, None, None];
        for process in who {
            signers[self.place(process)] = Some(party::Party::decode(&self.running[process].stored()?).ok()?);
        }
        let [a, b, c] = who.map(|process| self.place(process));
        let order = vec![[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]];
        let key = self.running[who[0]].published()?;
        let pk = key.ready(&self.purpose)?;
        let start = signing::Coordinator::new(&pk, key.kd, b"", message, &[9; 32], 1, 1, 0, 2, order);
        let mut coordinator = start.ok()?.with_passes(2);
        while *coordinator.status() == signing::Status::Going {
            for (place, request) in coordinator.requests() {
                let reply = signers[place].as_mut()?.answer(&request, b"", message);
                if !coordinator.take(place, &request, reply) {
                    // An answer under another key names no request, so the timer runs out.
                    coordinator.take(place, &request, Err(Abort::Link));
                }
            }
        }
        match coordinator.status() {
            signing::Status::Signed(sig) if harness::stock::verifies(&pk, b"", message, sig) => {
                Some(sig.clone())
            }
            _ => None,
        }
    }

    /// The disk of a process.
    pub fn judge_disk(&self, process: usize) -> &Disk {
        self.running[process].disk()
    }

    /// The stored keys of a process.
    pub fn judge_keys(&self, process: usize) -> Option<Keys> {
        Keys::decode(&self.running[process].stored()?).ok()
    }

    /// The honest processes on the links.
    fn honest(&self) -> Vec<usize> {
        (0..4).filter(|&i| Some(i) != self.corrupt).map(|i| self.links[i]).collect()
    }

    /// The public key, if all honest parties on the links hold stored keys under one key that is ready.
    pub fn judge_one_key(&self) -> Option<Vec<u8>> {
        let key =
            |&i: &usize| self.running[i].stored().and(self.running[i].published()?.ready(&self.purpose));
        let keys: Option<Vec<Vec<u8>>> = self.honest().iter().map(key).collect();
        keys.filter(|k| k.iter().all(|x| *x == k[0])).map(|k| k[0].clone())
    }

    /// How many honest parties hold a mark on each list, most first, then how many wrote commits and a final state.
    pub fn judge_writes(&self) -> String {
        let disks: Vec<&Disk> = self.honest().iter().map(|&i| self.running[i].disk()).collect();
        let mut lists: Vec<View> = disks.iter().filter_map(|d| d.mark()).collect();
        lists.sort();
        let mut counts: Vec<usize> = lists.chunk_by(|a, b| a == b).map(|same| same.len()).collect();
        counts.sort_by(|a, b| b.cmp(a));
        let commits = disks.iter().filter(|d| d.committed.is_some()).count();
        let last = disks.iter().filter(|d| d.last.is_some()).count();
        format!("honest marks {counts:?}, commits {commits}, final states {last}")
    }
}

/// A coordinator that follows the rules, with the write that its caller makes before requests leave.
pub struct Honest {
    /// The coordinator.
    pub coordinator: Coordinator,
    /// Rounds of requests so far.
    pub rounds: usize,
    number: usize,
    disk: Vec<u8>,
}

impl Honest {
    fn on(number: usize, coordinator: Coordinator) -> Honest {
        Honest { disk: coordinator.disk(), coordinator, rounds: 0, number }
    }

    /// One round of requests or deliveries. False if the coordinator has ended or stopped.
    pub fn round(&mut self, c: &mut Committee, net: Net) -> bool {
        match self.coordinator.status() {
            Status::Going => {
                let requests = self.coordinator.requests();
                self.disk = self.coordinator.disk();
                self.rounds += 1;
                for (place, request) in requests {
                    let answer = net(c, place, &request);
                    self.coordinator.take(place, answer);
                }
            }
            Status::Deliver => {
                for (place, delivery) in self.coordinator.deliveries() {
                    let (names, outcome) = c.deliver(c.links[place], &delivery);
                    self.coordinator.delivered(place, &names, outcome);
                }
            }
            Status::Done | Status::Failed => return false,
        }
        true
    }

    /// Rounds up to the first one that holds a request of this kind.
    pub fn until(&mut self, c: &mut Committee, net: Net, kind: fn(&Request) -> bool) {
        let mut seen = false;
        while !seen {
            let mut watch = |c: &mut Committee, place: usize, request: &[u8]| {
                seen = seen || kind(&step(request));
                net(c, place, request)
            };
            assert!(self.round(c, &mut watch), "the run ends before this step");
        }
    }

    /// Runs to the end, and goes on this many times after the bound on rounds. After the end it repairs each party
    /// that the coordinator names for repair, twice at most. Gives the rounds up to the end, or None.
    pub fn settle(&mut self, c: &mut Committee, net: Net, resumes: usize) -> Option<usize> {
        while self.round(c, net) {}
        for _ in 0..resumes {
            if self.coordinator.resume() {
                while self.round(c, net) {}
            }
        }
        let end = (self.coordinator.status() == Status::Done).then_some(self.rounds)?;
        for place in [0, 1, 2, 3, 0, 1, 2, 3] {
            if self.coordinator.owes_repair(place) {
                self.repair(c, net, place);
            }
        }
        Some(end)
    }

    /// The repair of one party after the end.
    pub fn repair(&mut self, c: &mut Committee, net: Net, place: usize) {
        if self.coordinator.repair(place) {
            while self.round(c, net) {}
        }
    }

    /// Settles, and says how the run went.
    pub fn outcome(&mut self, c: &mut Committee, net: Net, resumes: usize) -> String {
        match self.settle(c, net, resumes) {
            Some(end) => {
                format!("ends in {end} rounds, one key at all honest parties {}", c.judge_one_key().is_some())
            }
            None => format!("no end in {} rounds, {}", self.rounds, c.judge_writes()),
        }
    }
}

/// The step that a request asks for, without the view that it names or the steps on which it rests.
pub fn step(request: &[u8]) -> Request {
    match Request::decode(request).expect("a request") {
        Request::At { request, .. } => *request,
        Request::Whole(mut steps) => steps.pop().expect("a step"),
        other => other,
    }
}

/// The reply inside an answer.
pub fn reply(answer: &Answer) -> Option<Reply> {
    Some(Reply::decode_named(answer.as_ref().ok()?).ok()?.1)
}

/// What the corrupt party holds.
pub struct Insider {
    /// Its place.
    pub me: usize,
    /// Its first purpose seed.
    pub sigma: [u8; 64],
    secret: Vec<u8>,
    pi: View,
    ids: [Vec<u8>; 4],
}

impl Insider {
    /// Its signature on any statement.
    pub fn sign(&self, kind: &[u8], body: &[u8]) -> Vec<u8> {
        seeds::sign(&self.secret, &self.ids, &self.pi, self.me, kind, body).expect("a signature")
    }

    /// Its accept or commit on a list.
    pub fn sign_list(&self, kind: &[u8], list: &Listed) -> (usize, Vec<u8>) {
        (self.me, self.sign(kind, &seeds::list_digest(&self.pi, list)))
    }

    /// A hello with keys of its choice.
    pub fn hello(&self, draw: u8, keys: [Vec<u8>; 4]) -> Hello {
        let sig = self.sign(b"hello", &[&[draw][..], &keys.concat()].concat());
        Hello { from: self.me, draw, keys, sig }
    }

    /// A dealing from any purpose seed, and so under any table.
    pub fn deal(&self, sigma: &[u8; 64], hellos: &[Hello]) -> Dealing {
        Dealing::make(self.me, 0, sigma, &self.secret, &self.ids, &self.pi, hellos).expect("a dealing")
    }

    /// A dealing signed anew, after a change of its items.
    pub fn resign(&self, dealing: &mut Dealing) {
        dealing.resign(&self.secret, &self.ids, &self.pi).expect("a signature");
    }

    /// The contributions of a list that its items give it, beside its own.
    pub fn bytes(&self, list: &Listed, deals: &[(Header, Item)], forwards: &[Forward]) -> Bytes {
        let own = Own { me: self.me, draw: 0, sigma: &self.sigma, purpose: &self.pi, ids: &self.ids };
        seeds::gather(&own, list, deals, forwards, &[]).held.bytes.clone()
    }

    /// The body of a dealt item under its first hello.
    pub fn open(&self, header: &Header, item: &Item) -> Option<Vec<u8>> {
        match seeds::open_body(self.me, 0, &self.sigma, &self.pi, &self.ids, header, item) {
            seeds::Opened::Good(body) => Some(body),
            _ => None,
        }
    }

    /// A certificate under its own key, which nobody named.
    pub fn certify(&self, list: &Listed, accepts: &Signatures) -> Option<Box<Certificate>> {
        let lambda = seeds::list_digest(&self.pi, list);
        let made = Certificate::make(&self.pi, &lambda, accepts.clone(), &self.ids[self.me], &self.secret);
        Some(Box::new(made.expect("a signature")))
    }

    /// A reply of its own making, which names the request.
    pub fn says(&self, request: &[u8], reply: Reply) -> Answer {
        Ok(reply.named(&wire::answers(&self.pi, self.me, request)))
    }
}
