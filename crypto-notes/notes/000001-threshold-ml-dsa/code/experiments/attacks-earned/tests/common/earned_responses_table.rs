//! Sessions among honest hosts, cheaters and a lying coordinator. An honest party is the crate's Host, which shows no
//! inner value. A cheater runs the crate's steps on its own store and reads its own states.
use super::krate::{
    Abort, Account, Answer, Committed, Coordinator, File, Flagged, Host, Limits, Opened, Parties, Process,
    Refined, Revealed, Session, Signer, Stop,
};
use super::{Key, formed, plays};
use attacks_earned::algebra::{from_responses, quotients};
use attacks_earned::source;
use mldsa::Poly;
use mldsa::ring::{centre, from_signed};

pub const PRIME: i64 = (1 << 20) - 3;
/// The accounts that each honest host admits.
pub const LEAD: Account = [7; 32];
pub const OTHER: Account = [8; 32];
pub const DATE: u64 = 1_800_000_000;
pub const APPROVED: &[u8] = b"approved";
const LIMITS: Limits = Limits { accounts: 4, sessions: 64, files: 8, bytes: 1 << 22 };
const ECHO: usize = 16;

pub type Vector = Vec<[i64; 256]>;
/// The parties of a set, from 0.
pub fn ids(set: Parties) -> Vec<usize> {
    (0..64).filter(|i| set >> i & 1 == 1).collect()
}
/// H of the specification, computed apart from the crate.
pub fn h(tag: &str, parts: &[&[u8]]) -> [u8; 64] {
    let (label, mut out) = (format!("rime-earned/{tag}"), [0; 64]);
    let input: Vec<u8> = parts.iter().flat_map(|x| [&(x.len() as u64).to_le_bytes(), *x].concat()).collect();
    mldsa::Xof::labelled(label.as_bytes()).with(&input).finish().squeeze(&mut out);
    out
}
/// The jobs 0 to count - 1 on four threads, in order.
pub fn spread<T: Send>(count: usize, job: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let mut all: Vec<(usize, T)> = std::thread::scope(|s| {
        let (job, big) = (&job, || std::thread::Builder::new().stack_size(8 << 20));
        let part = |k: usize| move || (k..count).step_by(4).map(|a| (a, job(a))).collect::<Vec<_>>();
        let jobs: Vec<_> = (0..4).map(|k| big().spawn_scoped(s, part(k)).expect("a thread")).collect();
        jobs.into_iter().flat_map(|x| x.join().expect("a job")).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

enum State {
    Committed(Committed),
    Opened(Opened),
    Refined(Refined),
    Revealed(Revealed),
    Flagged(Flagged),
}
/// A process of the adversary, with its states by handle.
pub struct Cheat {
    p: Process,
    file: File,
    states: Vec<([u8; 64], Box<State>)>,
}
impl Cheat {
    fn request(
        &mut self,
        t: (&[u8; 64], Parties, &[u8]),
        fresh: &[u8; 48],
        r: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        fn pass<N, S>(
            x: Result<(N, Vec<u8>), Stop<S>>,
            f: fn(N) -> State,
        ) -> Result<(State, Vec<u8>), Abort> {
            x.map(|(n, out)| (f(n), out)).map_err(|e| if let Stop::Ended(a) = e { a } else { Abort::Refused })
        }
        if r[0] == 1 {
            let (s, out) = self.p.commit(&LEAD, fresh, r)?;
            self.states.push((*s.handle(), Box::new(State::Committed(s))));
            return Ok(out);
        }
        let at = self.states.iter().position(|s| s.0[..] == r[1..65]).ok_or(Abort::Refused)?;
        let ((cm, s), p) = (self.states.remove(at), &mut self.p);
        let (next, out) = match *s {
            State::Committed(s) => pass(s.open(p, &LEAD, &self.file, t.1, r), State::Opened),
            State::Opened(s) => pass(s.refine(p, &LEAD, &self.file, r), State::Refined),
            State::Refined(s) => pass(s.reveal(p, &LEAD, t.0, b"", t.2, r), State::Revealed),
            State::Revealed(s) => pass(s.sign(p, &LEAD, r), State::Flagged),
            State::Flagged(s) => pass(s.respond(p, &LEAD, r), State::Flagged),
        }?;
        self.states.push((cm, Box::new(next)));
        Ok(out)
    }
    fn flagged(&self, cm: &[u8; 64]) -> &Flagged {
        match &*self.states.iter().find(|s| s.0 == *cm).expect("a state").1 {
            State::Flagged(s) => s,
            _ => panic!("a state after Sign"),
        }
    }
}
pub enum Seat {
    Honest(Box<Host>),
    Cheat(Box<Cheat>),
}
/// The names of machine and process, and the date at which the process takes up the key.
#[derive(Clone, Copy)]
pub struct Start(pub u8, pub u8, pub u64);

/// A key with a coordinator and a seat for each party that runs.
pub struct Table {
    pub key: Key,
    pub c: Coordinator,
    pub gid: [u8; 64],
    pub seats: Vec<Option<Seat>>,
    pub set: Parties,
    /// The source of each party: its name and the number of its next draw. The last is the coordinator's.
    pub sources: Vec<(String, u64)>,
    pub now: u64,
    /// The name that the transport gives the caller.
    pub account: Account,
    /// The requests that honest parties served, with their replies.
    pub heard: Vec<(usize, Vec<u8>, Vec<u8>)>,
    /// The attempts that passed Open and the responses that left, at honest parties.
    pub opened: u64,
    pub answered: u64,
}
/// A session after Sign.
pub struct Flags {
    pub session: Option<Session>,
    pub set: Parties,
    pub handles: Vec<[u8; 64]>,
    /// The flags of each place.
    pub bits: Vec<Vec<bool>>,
}
/// The pick of an attempt, with the view, as a cheater of the session holds them.
#[derive(Clone)]
pub struct Pick {
    pub j: usize,
    pub bytes: Vec<u8>,
    pub view: [u8; 64],
}
impl Pick {
    /// c'.
    pub fn c(&self) -> [i64; 256] {
        std::array::from_fn(|i| i64::from(self.bytes[self.bytes.len() - 256 + i] as i8))
    }
}

impl Table {
    /// A table with no seat, whose sources bear this name.
    pub fn new(key: &Key, name: &str) -> Table {
        let g = key.group();
        let (gid, n, file) = (*g.gid(), g.row().parties(), File::install(&g, &key.file()).expect("a file"));
        Table {
            key: key.clone(),
            c: Coordinator::new(g, file).expect("a coordinator"),
            gid,
            seats: (0..n).map(|_| None).collect(),
            set: 0,
            sources: vec![(name.to_string(), 0); n + 1],
            now: DATE + 1,
            account: LEAD,
            heard: Vec::new(),
            opened: 0,
            answered: 0,
        }
    }
    /// The honest parties on machines of their own and the cheaters, with the message approved.
    pub fn seated(key: &Key, name: &str, honest: Parties, cheaters: Parties) -> Table {
        let mut t = Table::new(key, name);
        ids(honest).into_iter().for_each(|i| t.start(i, Start(i as u8, 1, DATE)));
        ids(cheaters).into_iter().for_each(|i| t.cheat(key.cheater(i)));
        t
    }
    /// Starts a process of honest party i, which holds one approved message.
    pub fn start(&mut self, i: usize, s: Start) {
        let mut host = Host::new(&[s.0; 32], &[s.1; 32], LIMITS);
        assert!(self.key.take_up(&mut host, i, s.2));
        for account in [LEAD, OTHER] {
            host.admit(&account).expect("room");
            host.grant(&account, &self.key.name(), 1 << 40).expect("a grant");
            host.install(&account, &self.gid, &self.key.file()).expect("a file");
        }
        host.approve_message(&self.key.name(), b"", APPROVED);
        self.seats[i] = Some(Seat::Honest(Box::new(host)));
    }
    pub fn cheat(&mut self, s: Signer) {
        let i = usize::from(s.party() - s.group().row().first_party());
        let (mut p, file) = (Process::new(&[0; 32], &[0; 32]), File::install(s.group(), &self.key.file()));
        p.admit(&LEAD);
        assert!(p.take_up(s, DATE));
        self.seats[i] =
            Some(Seat::Cheat(Box::new(Cheat { p, file: file.expect("a file"), states: Vec::new() })));
    }
    pub fn host(&mut self, i: usize) -> &mut Host {
        match &mut self.seats[i] {
            Some(Seat::Honest(host)) => host,
            _ => panic!("an honest party"),
        }
    }
    fn cheater(&self, i: usize) -> Option<&Cheat> {
        match &self.seats[i] {
            Some(Seat::Cheat(x)) => Some(x),
            _ => None,
        }
    }
    pub fn cheats(&self, i: usize) -> bool {
        self.cheater(i).is_some()
    }
    /// The key of a cheater.
    pub fn store(&self, i: usize) -> &Signer {
        self.cheater(i).expect("a cheater").p.signer(&self.gid).expect("a key")
    }
    /// Takes a set for the next sessions, which its honest parties approve.
    pub fn meet(&mut self, set: Parties) {
        let name = self.key.name();
        for i in ids(set) {
            if let Some(Seat::Honest(host)) = &mut self.seats[i] {
                host.approve_set(&name, set);
            }
        }
        self.set = set;
    }
    /// Gives the sources of these parties another name.
    pub fn rename(&mut self, parties: Parties, name: &str) {
        ids(parties).into_iter().for_each(|i| self.sources[i].0 = name.to_string());
    }
    fn draw<const N: usize>(&mut self, i: usize) -> [u8; N] {
        self.sources[i].1 += 1;
        source(&self.sources[i].0, i, self.sources[i].1)
    }
    /// One request to party i. Only Commit draws.
    pub fn send(&mut self, i: usize, r: &[u8]) -> Result<Vec<u8>, Abort> {
        let fresh = if r[0] == 1 { self.draw(i) } else { [0; 48] };
        match self.seats[i].as_mut().expect("a seat") {
            Seat::Cheat(x) => x.request((&self.gid, self.set, APPROVED), &fresh, r),
            Seat::Honest(host) => {
                let out = host.request(&self.account, &fresh, self.now, r)?;
                self.heard.push((i, r.to_vec(), out.clone()));
                self.opened += u64::from(r[0] == 2) * self.c.group().row().attempts() as u64;
                self.answered += u64::from(r[0] == 6 && out.len() > ECHO) * (r.len() as u64 - 73) / 2;
                Ok(out)
            }
        }
    }
    pub fn round(&mut self, requests: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        ids(self.set).into_iter().zip(requests).map(|(i, r)| self.send(i, r)).collect()
    }
    /// The requests of Commit.
    pub fn begin(&mut self) -> (Session, Vec<Vec<u8>>) {
        let seed = self.draw(self.seats.len());
        self.c.begin(self.set, &seed).expect("a session")
    }
    /// From the replies to Commit to the replies to Refine.
    pub fn refine(&mut self, s: Session, commits: &[Vec<u8>]) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        let (s, r) = s.committed(&self.c, commits)?;
        let replies = self.round(&r)?;
        let (s, r) = s.opened(&self.c, &replies)?;
        Ok((s, self.round(&r)?))
    }
    /// Steps 1 to 3.
    pub fn ahead(&mut self) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        let (s, r) = self.begin();
        let commits = self.round(&r)?;
        self.refine(s, &commits)
    }
    /// From the replies to Refine to the flags on the approved message.
    pub fn flags(&mut self, s: Session, refined: &[Vec<u8>]) -> Result<Flags, Abort> {
        self.flags_less(s, refined, &[])
    }
    /// The same, where the last signer, a cheater, clears its flags on the listed attempts.
    pub fn flags_less(&mut self, s: Session, refined: &[Vec<u8>], less: &[usize]) -> Result<Flags, Abort> {
        let (s, r) = s.refined(&self.c, refined)?.reveal(&self.c, b"", APPROVED)?;
        let replies = self.round(&r)?;
        let (s, r) = s.revealed(&self.c, &replies)?;
        let mut replies = self.round(&r)?;
        less.iter().for_each(|j| replies[r.len() - 1][ECHO + j / 8] &= !(1 << (j % 8)));
        let k = self.c.group().row().attempts();
        let bits = |b: &Vec<u8>| (0..k).map(|j| b[ECHO + j / 8] >> (j % 8) & 1 == 1).collect();
        let handles = (0..r.len()).map(|place| s.handle(place).expect("a handle")).collect();
        let bits = replies.iter().map(bits).collect();
        Ok(Flags { session: Some(s.flagged(&self.c, &replies)?), set: self.set, handles, bits })
    }
    /// Steps 1 to 5.
    pub fn session(&mut self) -> Result<Flags, Abort> {
        let (s, replies) = self.ahead()?;
        self.flags(s, &replies)
    }
    /// The least credit of the coordinator at the honest parties of the set.
    pub fn credit(&mut self) -> u64 {
        let (gid, honest): (_, Vec<_>) =
            (self.gid, ids(self.set).into_iter().filter(|&i| !self.cheats(i)).collect());
        let account = self.account;
        honest.into_iter().map(|i| self.host(i).process().credit(&gid, &account)).min().unwrap_or(u64::MAX)
    }
    /// Opens sessions, and drops them, until the credit reaches a value.
    pub fn earn(&mut self, credit: u64) -> Result<(), Abort> {
        while self.credit() < credit {
            let (s, r) = self.begin();
            let commits = self.round(&r)?;
            let (s, r) = s.committed(&self.c, &commits)?;
            self.round(&r)?;
            let handles: Vec<_> = (0..r.len()).map(|place| s.handle(place).expect("a handle")).collect();
            self.expire(self.set, &handles);
        }
        Ok(())
    }
    pub fn expire(&mut self, set: Parties, handles: &[[u8; 64]]) {
        for (i, cm) in ids(set).into_iter().zip(handles) {
            match self.seats[i].as_mut().expect("a seat") {
                Seat::Honest(host) => host.expire(&self.account, cm),
                Seat::Cheat(x) => x.states.retain(|s| s.0 != *cm),
            }
        }
    }
    /// The signatures that the coordinator forms if it asks as often as it may, each passed by the stock verifiers. It
    /// stops at a wait.
    pub fn signatures(&mut self, f: &mut Flags) -> Result<Vec<Vec<u8>>, Abort> {
        let mut out = Vec::new();
        while let Some((s, r)) = f.session.take().and_then(|s| s.ask(&self.c)) {
            let replies = self.round(&r)?;
            let (s, answer) = s.responded(&self.c, &replies)?;
            f.session = Some(s);
            if let Answer::Signed(sig) = answer {
                harness::stock::assert_verifies(self.c.group().public_key(), b"", APPROVED, &sig);
                out.push(sig);
            }
        }
        Ok(out)
    }
    /// The pick of attempt j, if a cheater and all honest parties have flagged it.
    pub fn pick(&self, f: &Flags, j: usize) -> Option<Pick> {
        let all = ids(f.set);
        if (0..all.len()).any(|a| !self.cheats(all[a]) && !f.bits[a][j]) {
            return None;
        }
        let a = (0..all.len()).find(|&a| self.cheats(all[a]) && f.bits[a][j])?;
        let s = self.cheater(all[a])?.flagged(&f.handles[a]);
        Some(Pick { j, bytes: plays::picked(s, &[j]), view: plays::flagged_view(s) })
    }
    /// The request of Respond to party i.
    pub fn ask(f: &Flags, i: usize, list: &[usize]) -> Vec<u8> {
        let cm = f.handles[ids(f.set).iter().position(|&x| x == i).expect("a signer")];
        let list = list.iter().flat_map(|&j| (j as u16).to_le_bytes());
        [6].into_iter().chain(cm).chain([0; 8]).chain(list).collect()
    }
    /// The response of party i on a pick, as it is sent. Its echo shows that the party holds the same pick.
    pub fn respond(&mut self, f: &Flags, i: usize, x: &Pick) -> Result<Vector, Abort> {
        let r = Table::ask(f, i, &[x.j]);
        let (out, clear) = (self.send(i, &r)?, self.key.modulus() == 0);
        if out[..ECHO] != h("echo", &[&r, &x.bytes])[..ECHO] || (clear && out[ECHO] == 0) {
            return Err(Abort::Stale);
        }
        let (at, bits, lift) = if clear { (ECHO + 1, 19, 1 << 18) } else { (ECHO, 20, 0) };
        let poly =
            |l| mldsa::encode::unpack(&out, at + 32 * bits * l, bits as u32).map(|v| i64::from(v) - lift);
        Ok((0..(out.len() - at) / (32 * bits)).map(poly).collect())
    }
    /// Takes the mask of the pair of i and a off a response of i.
    pub fn unmask(&self, z: &mut Vector, x: &Pick, i: usize, a: usize, key: &[u8; 32]) {
        let (m, tilde) = (self.key.modulus(), x.bytes.len() - 256);
        let label = h("mask", &[&x.view, &(x.j as u16).to_le_bytes(), &x.bytes[..tilde], &x.bytes[tilde..]]);
        let mut blocks = [[0; 136]; 34];
        rime::parts::f(key, 18, 0, &label, &mut blocks);
        let b = blocks.as_flattened();
        let word = |at: usize| i64::from(b[at]) | i64::from(b[at + 1]) << 8 | i64::from(b[at + 2]) << 16;
        let values = (0..1849).map(|n| word(5 * n / 2) >> (4 * (n % 2)) & 0xf_ffff).filter(|&v| v < m);
        for (v, mask) in z.as_flattened_mut().iter_mut().zip(values) {
            *v = (if a > i { *v - mask } else { *v + mask }).rem_euclid(m);
        }
    }
    /// The response of party i less its masks with the cheaters of the set.
    pub fn bare(&mut self, f: &Flags, i: usize, x: &Pick) -> Result<Vector, Abort> {
        let (mut z, first) = (self.respond(f, i, x)?, self.c.group().row().first_party());
        for a in ids(f.set).into_iter().filter(|&a| self.key.modulus() > 0 && self.cheats(a)) {
            self.unmask(&mut z, x, i, a, &plays::pair(self.store(a), i as u16 + first));
        }
        Ok(z)
    }
    /// The share that two responses on one nonce give.
    pub fn share(&self, z: &Vector, x: &Pick, z2: &Vector, x2: &Pick) -> Option<Vector> {
        let m = self.key.modulus();
        let gap: Vector = z.iter().zip(z2).map(|(a, b)| std::array::from_fn(|i| a[i] - b[i])).collect();
        if m == PRIME {
            let d = std::array::from_fn(|i| x.c()[i] - x2.c()[i]);
            return Some(centred(&quotients(&d, &gap, m)?, m));
        }
        let (gap, zero) = (lifted(&centred(&gap, m)), vec![[0; 256]; z.len()]);
        let out = from_responses(&gap, &lifted(&[x.c()])[0], &zero, &lifted(&[x2.c()])[0])?;
        Some(out.iter().map(|p| p.map(|v| i64::from(centre(v)))).collect())
    }
    /// The sum of a vector and the answering shares of the cheaters of a set.
    pub fn with_cheaters(&self, mut sum: Vector, set: Parties) -> Vector {
        for a in ids(set).into_iter().filter(|&a| self.cheats(a)) {
            add(&mut sum, &answer(self.store(a), set));
        }
        centred(&sum, self.key.modulus())
    }
    pub fn forges(&self, s1: &Vector) -> bool {
        crate::judge::forges(self.c.group().public_key(), &lifted(s1))
    }
}
/// The answering share of a loaded key.
pub fn answer(s: &Signer, set: Parties) -> Vector {
    formed(s, set).1.iter().map(|p| p.map(i64::from)).collect()
}
pub fn add(sum: &mut Vector, x: &Vector) {
    sum.as_flattened_mut().iter_mut().zip(x.as_flattened()).for_each(|(a, b)| *a += b);
}
/// Centred residues, or the values themselves for the modulus 0.
pub fn centred(x: &[[i64; 256]], m: i64) -> Vector {
    x.iter().map(|p| p.map(|v| if m == 0 { v } else { (v + m / 2).rem_euclid(m) - m / 2 })).collect()
}
pub fn lifted(x: &[[i64; 256]]) -> Vec<Poly> {
    x.iter().map(|p| p.map(|v| from_signed(v as i32))).collect()
}
/// For the judge: the first part of the key, from the stores of a set.
pub fn true_key(key: &Key, set: Parties) -> Vector {
    let mut all = ids(set).into_iter().map(|i| answer(&key.signer(i), set));
    let mut sum = all.next().expect("a signer");
    all.for_each(|x| add(&mut sum, &x));
    centred(&sum, key.modulus())
}
/// The reply of a cheater to Refine with zeros in place of its values, which moves the sums.
pub fn zeroed(reply: &mut [u8], k: usize) {
    reply[ECHO + k.div_ceil(8)..].fill(0);
}
