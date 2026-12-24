//! Sessions step by step, for tests that change a request, a reply, an account or a process.
// A step that stays gives its state back by value.
#![allow(clippy::result_large_err)]
use super::Keys;
use super::world::ids;
use harness::Meter;
use harness::seed::Seeds;
use rime_earned::{
    Abort, Account, Committed, Coordinator, File, Flagged, Kind, Opened, Parties, Process, Refined, Revealed,
    Row, Session, Signer, Stop, plays,
};
use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

/// Bytes of the head of a request, and of an echo.
pub const HEAD: usize = 73;
pub const ECHO: usize = 16;
/// Two accounts, which each process admits, and one that none admits.
pub const LEAD: Account = [7; 32];
pub const OTHER: Account = [8; 32];
pub const STRANGER: Account = [9; 32];
pub const DATE: u64 = 1_800_000_000;
/// A row and a signer set for each kind of key, a fixed set in both formats first.
pub const ALL: [(u8, Parties); 5] =
    [(201, 0b111), (202, 0b111), (203, 0b10110), (204, 0b01011), (205, 0b10_1110_1101)];
/// The same for the kinds with tags and masks.
pub const MASKED: [(u8, Parties); 3] = [ALL[2], ALL[3], ALL[4]];

pub type Step<S> = (Vec<S>, Session, Vec<Vec<u8>>);
pub type Run<S> = fn(&mut Desk, S, &[u8]) -> Result<Vec<u8>, Why>;

/// Why a step gave no next state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Why {
    Stranger,
    Wait(Vec<u8>),
    Ended(Abort),
}
pub const REFUSED: Why = Why::Ended(Abort::Refused);
pub const MALFORMED: Why = Why::Ended(Abort::Malformed);
pub const NOBODY: Why = Why::Ended(Abort::Nobody);
pub fn why<S>(stop: Stop<S>) -> Why {
    match stop {
        Stop::Stranger(_) => Why::Stranger,
        Stop::Wait(_, reply) => Why::Wait(reply),
        Stop::Ended(a) => Why::Ended(a),
    }
}
/// The value of a step that must pass.
#[track_caller]
pub fn ok<T, S>(result: Result<T, Stop<S>>) -> T {
    result.map_err(why).expect("a step")
}

/// The key of a row under a number, made once for all tests of a file.
pub fn keys(row: u8, run: u64) -> Keys {
    type Made = Mutex<HashMap<(u8, u64), Arc<OnceLock<Keys>>>>;
    static MADE: OnceLock<Made> = OnceLock::new();
    let cell = MADE.get_or_init(Made::default).lock().unwrap().entry((row, run)).or_default().clone();
    let n = Row::find(row).expect("a row").parties();
    cell.get_or_init(|| Keys::make(&mut Meter::new(n), row, Seeds::Run(run), 1).expect("a key")).clone()
}

/// A process with the file of the key.
pub struct Node {
    pub p: Process,
    pub file: File,
}
/// A key with a process for each signer of a set, and a coordinator.
pub struct Desk {
    pub keys: Keys,
    pub c: Box<Coordinator>,
    pub set: Parties,
    pub nodes: Vec<Node>,
    /// K, D and C.
    pub size: (usize, u64, u64),
    /// The account that runs the sessions.
    pub account: Account,
    pub seeds: Seeds,
    pub sessions: u64,
    pub started: u8,
}
impl Desk {
    /// Key number 0 of a row, with three attempts in a session, a price of 1 and a ceiling of 16.
    pub fn new(at: (u8, Parties), test: u64) -> Desk {
        Desk::sized(at, 0, test, (3, 1, 16))
    }
    pub fn sized(at: (u8, Parties), key: u64, test: u64, size: (usize, u64, u64)) -> Desk {
        let keys = keys(at.0, key);
        let mut g = keys.group();
        plays::resize(&mut g, size.0, size.1, size.2);
        let file = File::install(&g, &super::files::stored()).unwrap();
        let c = Box::new(Coordinator::new(g, file).unwrap());
        let (seeds, nodes) = (Seeds::Run(1000 + test), Vec::new());
        let mut d = Desk { keys, c, set: at.1, nodes, size, account: LEAD, seeds, sessions: 0, started: 0 };
        d.nodes = ids(at.1).into_iter().map(|i| d.node(i)).collect();
        d
    }
    pub fn gid(&self) -> [u8; 64] {
        *self.c.group().gid()
    }
    pub fn row(&self) -> Row {
        self.c.group().row().clone()
    }
    pub fn t(&self) -> usize {
        self.nodes.len()
    }
    pub fn fixed(&self) -> bool {
        self.row().kind() == Kind::Fixed
    }
    /// The number of the signer at a place of the set.
    pub fn party(&self, place: usize) -> u16 {
        ids(self.set)[place] as u16 + self.row().first_party()
    }
    /// The place of the list of pairs in Open, of the named bits in Refine and of the tags in Sign.
    pub fn list(&self) -> usize {
        HEAD + 64 + if self.fixed() { 0 } else { 8 }
    }
    pub fn named(&self) -> usize {
        HEAD + 48 * self.t()
    }
    /// The key of party i, from 0, at the sizes of this desk.
    pub fn signer(&self, i: usize) -> Signer {
        let mut s = self.keys.signer(i);
        plays::resize(plays::group_of(&mut s), self.size.0, self.size.1, self.size.2);
        rime_earned::units::session::reseal(&mut s);
        s
    }
    /// A process under these names, which admits both accounts and holds the key of party i.
    pub fn process(&self, i: usize, machine: u8, name: u8, date: u64) -> Process {
        let mut p = Process::new(&[machine; 32], &[name; 32]);
        p.admit(&LEAD);
        p.admit(&OTHER);
        assert!(p.take_up(self.signer(i), date));
        p
    }
    /// A new process of party i.
    pub fn node(&mut self, i: usize) -> Node {
        self.started += 1;
        let file = File::install(self.c.group(), &super::files::stored()).unwrap();
        Node { p: self.process(i, i as u8, self.started, DATE), file }
    }
    /// Ends the process at a place, and starts another.
    pub fn restart(&mut self, place: usize) {
        self.nodes[place] = self.node(ids(self.set)[place]);
    }
    /// Starts the first signer again on a changed group, under a new seal.
    pub fn change_first(&mut self, change: impl Fn(&mut rime_earned::Group)) {
        let mut s = self.signer(ids(self.set)[0]);
        change(plays::group_of(&mut s));
        rime_earned::units::session::reseal(&mut s);
        self.nodes[0].p = Process::new(&[0; 32], &[99; 32]);
        self.nodes[0].p.admit(&LEAD);
        self.nodes[0].p.take_up(s, DATE);
    }
    /// The credit of the account at the first place.
    pub fn credit(&self) -> u64 {
        self.nodes[0].p.credit(&self.gid(), &self.account)
    }
}

/// The states after Commit, the session that waits for the replies, and these.
pub fn commits(d: &mut Desk) -> Step<Committed> {
    d.sessions += 1;
    assert!(d.sessions < 800, "no end");
    let (seeds, n, a) = (d.seeds, d.sessions, d.account);
    let (session, r) = d.c.begin(d.set, &seeds.get("session", 0, n)).unwrap();
    let one = |(i, x): (usize, &mut Node)| x.p.commit(&a, &seeds.get("fresh", i, n), &r[i]).unwrap();
    let (states, replies) = d.nodes.iter_mut().enumerate().map(one).unzip();
    (states, session, replies)
}
pub fn commit(d: &mut Desk) -> Step<Committed> {
    let (states, session, replies) = commits(d);
    let (session, requests) = session.committed(&d.c, &replies).unwrap();
    (states, session, requests)
}
pub type Next<N, S> = Result<(N, Vec<u8>), Stop<S>>;
pub fn open_one(d: &mut Desk, l: usize, s: Committed, r: &[u8]) -> Next<Opened, Committed> {
    let x = &mut d.nodes[l];
    s.open(&mut x.p, &d.account, &x.file, d.set, r)
}
pub fn refine_one(d: &mut Desk, l: usize, s: Opened, r: &[u8]) -> Next<Refined, Opened> {
    s.refine(&d.nodes[l].p, &d.account, &d.nodes[l].file, r)
}
pub fn reveal_one(d: &mut Desk, l: usize, s: Refined, r: &[u8]) -> Next<Revealed, Refined> {
    s.reveal(&d.nodes[l].p, &d.account, &d.gid(), b"", b"m", r)
}
pub fn sign_one(d: &mut Desk, l: usize, s: Revealed, r: &[u8]) -> Next<Flagged, Revealed> {
    s.sign(&d.nodes[l].p, &d.account, r)
}
pub fn respond_one(d: &mut Desk, l: usize, s: Flagged, r: &[u8]) -> Next<Flagged, Flagged> {
    s.respond(&mut d.nodes[l].p, &d.account, r)
}
pub fn each<A, B>(
    d: &mut Desk,
    states: Vec<A>,
    requests: &[Vec<u8>],
    step: fn(&mut Desk, usize, A, &[u8]) -> Next<B, A>,
) -> (Vec<B>, Vec<Vec<u8>>) {
    states.into_iter().enumerate().map(|(l, s)| ok(step(d, l, s, &requests[l]))).unzip()
}
pub fn open(d: &mut Desk) -> Step<Opened> {
    let (states, session, requests) = commit(d);
    let (states, replies) = each(d, states, &requests, open_one);
    let (session, requests) = session.opened(&d.c, &replies).unwrap();
    (states, session, requests)
}
/// The same, in a session in which all attempts have an offset.
pub fn open_all(d: &mut Desk) -> Step<Opened> {
    loop {
        let step = open(d);
        if step.1.in_play() == d.size.0 {
            return step;
        }
    }
}
/// A session with all attempts live, and the requests of Reveal for the message m.
pub fn refine(d: &mut Desk) -> Step<Refined> {
    loop {
        let (states, session, requests) = open_all(d);
        let (states, replies) = each(d, states, &requests, refine_one);
        let session = session.refined(&d.c, &replies).unwrap();
        if session.in_play() == d.size.0 {
            let (session, requests) = session.reveal(&d.c, b"", b"m").unwrap();
            return (states, session, requests);
        }
    }
}
pub fn reveal(d: &mut Desk) -> Step<Revealed> {
    let (states, session, requests) = refine(d);
    let (states, replies) = each(d, states, &requests, reveal_one);
    let (session, requests) = session.revealed(&d.c, &replies).unwrap();
    (states, session, requests)
}
/// The states after Sign in a session where all signers flag all attempts, with the requests of Sign.
pub fn flagged(d: &mut Desk) -> Step<Flagged> {
    loop {
        let (states, session, requests) = reveal(d);
        let (states, replies) = each(d, states, &requests, sign_one);
        let session = session.flagged(&d.c, &replies).unwrap();
        if session.in_play() == d.size.0 {
            return (states, session, requests);
        }
    }
}
/// The state of the first signer in such a session.
pub fn first_flagged(d: &mut Desk) -> Flagged {
    flagged(d).0.remove(0)
}
pub fn ask(s: &Flagged, list: &[u16]) -> Vec<u8> {
    let list = list.iter().flat_map(|j| j.to_le_bytes());
    [6].into_iter().chain(*s.handle()).chain([0; 8]).chain(list).collect()
}
/// Such states, with a request for two responses to each.
pub fn asked(d: &mut Desk) -> Step<Flagged> {
    let (states, session, _) = flagged(d);
    let requests = states.iter().map(|s| ask(s, &[0, 1])).collect();
    (states, session, requests)
}
/// Such states, with the coordinator's requests of Respond.
pub fn wanted(d: &mut Desk) -> Step<Flagged> {
    loop {
        let (states, session, _) = flagged(d);
        if let Some((session, requests)) = session.ask(&d.c) {
            return (states, session, requests);
        }
    }
}
/// Runs a step of the first signer on a changed request, in a fresh session each time.
pub fn on<S>(
    d: &mut Desk,
    before: fn(&mut Desk) -> Step<S>,
    step: Run<S>,
    change: impl Fn(&[u8]) -> Vec<u8>,
) -> Result<Vec<u8>, Why> {
    let (mut states, _, requests) = before(d);
    step(d, states.remove(0), &change(&requests[0]))
}
pub fn at_open(d: &mut Desk, s: Committed, r: &[u8]) -> Result<Vec<u8>, Why> {
    open_one(d, 0, s, r).map(|x| x.1).map_err(why)
}
pub fn at_refine(d: &mut Desk, s: Opened, r: &[u8]) -> Result<Vec<u8>, Why> {
    refine_one(d, 0, s, r).map(|x| x.1).map_err(why)
}
pub fn at_reveal(d: &mut Desk, s: Refined, r: &[u8]) -> Result<Vec<u8>, Why> {
    reveal_one(d, 0, s, r).map(|x| x.1).map_err(why)
}
pub fn at_sign(d: &mut Desk, s: Revealed, r: &[u8]) -> Result<Vec<u8>, Why> {
    sign_one(d, 0, s, r).map(|x| x.1).map_err(why)
}
pub fn at_respond(d: &mut Desk, s: Flagged, r: &[u8]) -> Result<Vec<u8>, Why> {
    respond_one(d, 0, s, r).map(|x| x.1).map_err(why)
}
pub fn flipped(b: &[u8], at: usize) -> Vec<u8> {
    let mut out = b.to_vec();
    out[at] ^= 1;
    out
}
/// The string with a part replaced by one of its length.
pub fn with(b: &[u8], at: usize, part: &[u8]) -> Vec<u8> {
    [&b[..at], part, &b[at + part.len()..]].concat()
}
/// Ones in the digits of row 0 and of the last row of vector j among the K from place at on. One of the two moduli is no
/// power of two, so a group is too large.
pub fn spoiled(d: &Desk, b: &[u8], at: usize, j: usize) -> Vec<u8> {
    let (len, top) = ((b.len() - at) / d.size.0, 128 * d.row().format().params().k);
    with(&with(b, at + len * j + top + 8, &[255; 16]), at + len * (j + 1) - 16, &[255; 16])
}
/// H, computed apart from the crate.
pub fn h(tag: &str, parts: &[&[u8]]) -> [u8; 64] {
    long(tag, parts, 64).try_into().unwrap()
}
pub fn long(tag: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let (label, mut out) = (format!("rime-earned/{tag}"), vec![0; len]);
    let input: Vec<u8> = parts.iter().flat_map(|x| [&(x.len() as u64).to_le_bytes(), *x].concat()).collect();
    mldsa::Xof::labelled(label.as_bytes()).with(&input).finish().squeeze(&mut out);
    out
}
/// The reply wait to a request.
pub fn wait(request: &[u8]) -> Vec<u8> {
    h("wait", &[request])[..ECHO].to_vec()
}
/// A reply with this body to each request of steps 1 to 5.
pub fn echoed(requests: &[Vec<u8>], body: &[u8]) -> Vec<Vec<u8>> {
    requests.iter().map(|r| [&h("echo", &[r, &[]])[..ECHO], body].concat()).collect()
}
/// The replies under the echoes of these requests, as a lying coordinator takes them.
pub fn heard(requests: &[Vec<u8>], replies: &[Vec<u8>]) -> Vec<Vec<u8>> {
    (0..requests.len()).map(|l| echoed(&requests[l..l + 1], &replies[l][ECHO..]).remove(0)).collect()
}
