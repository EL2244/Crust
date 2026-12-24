//! Sessions of a crate on earned responses, at the sizes and the test of its rows for tests, under a coordinator that may
//! lie. A fault is armed for one step of one party, under a number that a file in variants/ gives to a place in the
//! crate. The crate as built knows no such number, so there the same play runs with no fault.
#![allow(dead_code, clippy::result_large_err)]
use super::inner;
use super::judge::forges;
use super::krate::hooks::slip_set;
use super::krate::{Abort, Coordinator, File, Flagged, Group, Parties, Process, Session, Signer, Stop};
use super::tools::*;
use attacks_earned::source;

pub const LEAD: [u8; 32] = [7; 32];
pub const DATE: u64 = 1_800_000_000;
/// The message that signers approve, and another of its length.
pub const APPROVED: &[u8] = b"m";
pub const OTHER: &[u8] = b"n";

/// The stores of a key. An adversary reads those of corrupt parties, and a judge reads all.
pub trait Stores {
    fn group(&self) -> Box<Group>;
    /// The name that pair keys hash.
    fn kid(&self) -> Digest;
    /// The key of party i, from 0, as Load gives it.
    fn signer(&self, i: usize) -> Signer;
    /// Load, a change in the memory that Load has filled, and TakeUp.
    fn take_up(&self, i: usize, p: &mut Process, change: &dyn Fn(&mut Signer));
    /// The answering share for a set.
    fn share(&self, i: usize, set: Parties) -> Ints;
    /// The modulus of masked responses, or 0 for responses in the clear, and L0 and L.
    fn numbers(&self) -> (i64, (u32, u32));
}

/// A process for each signer of a set, and a coordinator.
pub struct Table<S> {
    pub stores: S,
    pub c: Coordinator,
    pub file: File,
    pub set: Parties,
    pub seats: Vec<Process>,
    pub sessions: u64,
    /// Whether the coordinator drops its sessions after Open.
    pub drops: bool,
}
/// What a play may touch before a step of a party: the request, the message that this party approves, its memory.
pub struct Turn<'a> {
    pub step: u8,
    pub place: usize,
    pub request: &'a mut Vec<u8>,
    pub approved: &'a mut &'static [u8],
    pub seat: &'a mut Process,
    /// The requests of the steps before, by step and place.
    pub asked: &'a [Vec<Vec<u8>>],
}
/// A session after Sign, with all that was sent.
pub struct Signed {
    pub states: Vec<Result<Flagged, Abort>>,
    pub asked: Vec<Vec<Vec<u8>>>,
    pub heard: Vec<Vec<Vec<u8>>>,
    session: Session,
}
impl Signed {
    /// The attempts that a signer flagged.
    pub fn flags(&self, place: usize) -> Vec<usize> {
        let reply = &self.heard[4][place];
        (0..8 * (reply.len() - ECHO)).filter(|j| reply[ECHO + j / 8] >> (j % 8) & 1 == 1).collect()
    }
}
/// A reply to Respond with the public values of its attempt. The last field serves judges alone.
pub struct Answered {
    pub reply: Vec<u8>,
    pub j: usize,
    pub pick: Vec<u8>,
    pub asked: Vec<Vec<Vec<u8>>>,
    pub heard: Vec<Vec<Vec<u8>>>,
    pub unmasked: Ints,
}
fn ended<S>(stop: Stop<S>) -> Abort {
    match stop {
        Stop::Ended(why) => why,
        _ => panic!("no step here waits or meets a stranger"),
    }
}
/// The parties of a set, from 0.
pub fn members(set: Parties) -> Vec<usize> {
    (0..64).filter(|i| set >> i & 1 == 1).collect()
}
const STEPS: [&str; 6] = ["Commit", "Open", "Refine", "Reveal", "Sign", "Respond"];
fn stopped(step: u8, why: Abort) -> String {
    format!("{} ends with {why:?}", STEPS[usize::from(step) - 1])
}

impl<S: Stores> Table<S> {
    pub fn new(stores: S, set: Parties) -> Self {
        let (g, bytes) = (stores.group(), super::common::files::stored());
        let file = File::install(&g, &bytes).expect("a file");
        let again = File::install(&g, &bytes).expect("a file");
        let c = Coordinator::new(g, again).expect("a coordinator");
        let mut t = Table { stores, c, file, set, seats: Vec::new(), sessions: 0, drops: false };
        t.meet(set);
        t
    }
    /// New processes for the signers of a set.
    pub fn meet(&mut self, set: Parties) {
        self.set = set;
        self.seats = (0..members(set).len()).map(|place| self.seat(place, &|_| ())).collect();
    }
    /// A process with no key under the names of a place.
    pub fn process(place: usize) -> Process {
        let mut p = Process::new(&[place as u8; 32], &[1; 32]);
        p.admit(&LEAD);
        p
    }
    /// A process at the seat of a place, on memory that a change has struck after Load.
    pub fn seat(&self, place: usize, change: &dyn Fn(&mut Signer)) -> Process {
        let mut p = Self::process(place);
        self.stores.take_up(members(self.set)[place], &mut p, change);
        p
    }
    pub fn gid(&self) -> Digest {
        *self.c.group().gid()
    }
    pub fn pk(&self) -> &[u8] {
        self.c.group().public_key()
    }
    /// The number of party i, from 0, in messages.
    pub fn number(&self, i: usize) -> u16 {
        i as u16 + self.c.group().row().first_party()
    }
    pub fn place(&self, i: usize) -> usize {
        members(self.set).iter().position(|&x| x == i).expect("a signer")
    }
    pub fn credit(&self, place: usize) -> u64 {
        self.seats[place].credit(&self.gid(), &LEAD)
    }
    fn polys(&self) -> usize {
        self.c.group().row().format().params().l
    }
    /// One round. The coordinator takes each reply under the echo of the request that it made.
    #[allow(clippy::type_complexity)]
    fn round<A, B>(
        &mut self,
        s: &mut (Vec<Vec<Vec<u8>>>, Vec<Vec<Vec<u8>>>),
        before: &mut dyn FnMut(Turn),
        states: Vec<A>,
        made: &[Vec<u8>],
        run: impl Fn(A, &mut Process, &File, &[u8], &[u8], usize) -> Result<(B, Vec<u8>), Abort>,
    ) -> (Vec<Result<B, Abort>>, Vec<Vec<u8>>) {
        let (step, mut sent, mut out, mut replies) =
            (s.0.len() as u8 + 1, made.to_vec(), Vec::new(), Vec::new());
        for (place, state) in states.into_iter().enumerate() {
            let (mut approved, seat) = (APPROVED, &mut self.seats[place]);
            before(Turn {
                step,
                place,
                request: &mut sent[place],
                approved: &mut approved,
                seat,
                asked: &s.0,
            });
            let done = run(state, seat, &self.file, &sent[place], approved, place);
            slip_set(0, 0);
            let body = done.as_ref().map_or(&[][..], |x| &x.1[ECHO..]);
            replies.push([&echo(&made[place])[..], body].concat());
            out.push(done.map(|x| x.0));
        }
        s.0.push(sent);
        s.1.push(replies.clone());
        (out, replies)
    }
    /// Steps 1 to 5. A refusal before Sign ends the session, and one at Sign stands in the place of the state.
    pub fn session(&mut self, before: &mut dyn FnMut(Turn)) -> Result<Signed, String> {
        fn all<B>(step: u8, x: Vec<Result<B, Abort>>) -> Result<Vec<B>, String> {
            x.into_iter().collect::<Result<_, _>>().map_err(|why| stopped(step, why))
        }
        self.sessions += 1;
        let (n, set, gid, s) = (self.sessions, self.set, self.gid(), &mut (Vec::new(), Vec::new()));
        let (session, made) = self.c.begin(set, &source("session", 0, n)).expect("a session");
        let none = vec![(); made.len()];
        let (x, heard) = self
            .round(s, before, none, &made, |(), p, _, r, _, l| p.commit(&LEAD, &source("fresh", l, n), r));
        let (x, (session, made)) = (all(1, x)?, session.committed(&self.c, &heard).expect("sums"));
        let (x, heard) =
            self.round(s, before, x, &made, |x, p, f, r, _, _| x.open(p, &LEAD, f, set, r).map_err(ended));
        let x = all(2, x)?;
        if self.drops {
            return Err("dropped".into());
        }
        let (session, made) = session.opened(&self.c, &heard).expect("offsets");
        let (x, heard) =
            self.round(s, before, x, &made, |x, p, f, r, _, _| x.refine(p, &LEAD, f, r).map_err(ended));
        let x = all(3, x)?;
        let session = session.refined(&self.c, &heard).expect("refinements");
        let (session, made) = session.reveal(&self.c, b"", APPROVED).expect("a message");
        let (x, heard) = self.round(s, before, x, &made, |x, p, _, r, m, _| {
            x.reveal(p, &LEAD, &gid, b"", m, r).map_err(ended)
        });
        let x = all(4, x)?;
        let (session, made) = session.revealed(&self.c, &heard).expect("seeds");
        let (states, _) =
            self.round(s, before, x, &made, |x, p, _, r, _, _| x.sign(p, &LEAD, r).map_err(ended));
        Ok(Signed { states, asked: std::mem::take(&mut s.0), heard: std::mem::take(&mut s.1), session })
    }
    /// Sessions with no fault, until the credit at a place covers a response.
    pub fn earn(&mut self, place: usize) {
        while self.credit(place) < self.c.group().row().price() {
            self.session(&mut |_| ()).expect("a session");
        }
    }
    /// Sessions until the signer at a place flags an attempt, with its credit earned.
    pub fn flagged(&mut self, place: usize, before: &mut dyn FnMut(Turn)) -> Result<Signed, String> {
        self.earn(place);
        loop {
            let s = self.session(before)?;
            if let Err(why) = s.states[place] {
                return Err(stopped(5, why));
            }
            if !s.flags(place).is_empty() {
                return Ok(s);
            }
        }
    }
    /// Respond at one place, for a flagged attempt j. The coordinator treats j as flagged by all. It forms the pick from
    /// messages, and no call hands it out, so the play reads it from the state and tests it against the echo that the
    /// coordinator expects.
    pub fn ask(
        &mut self,
        mut s: Signed,
        place: usize,
        j: usize,
        before: impl FnOnce(&mut Flagged, &mut Process),
    ) -> Result<Answered, String> {
        let mut bits = vec![0; self.c.group().row().attempts().div_ceil(8)];
        bits[j / 8] = 1 << (j % 8);
        let flags: Vec<_> = s.heard[4].iter().map(|r| [&r[..ECHO], &bits].concat()).collect();
        let (session, made) =
            s.session.flagged(&self.c, &flags).expect("flags").ask(&self.c).expect("a pick");
        let mut state = s.states.remove(place).expect("a state");
        let (pick, unmasked) = (inner::picked(&state, &[j]), inner::unmasked(&state, j));
        before(&mut state, &mut self.seats[place]);
        let done = state.respond(&mut self.seats[place], &LEAD, &made[place]);
        slip_set(0, 0);
        let reply = done.map_err(|stop| stopped(6, ended(stop)))?.1;
        assert!(session.answers(place, &reply) && reply[..ECHO] == h::<ECHO>("echo", &[&made[place], &pick]));
        let unmasked = unmasked.chunks(256).map(|p| p.try_into().expect("a polynomial")).collect();
        Ok(Answered { reply, j, pick, asked: s.asked, heard: s.heard, unmasked })
    }
    /// The first flagged attempt of party v in a session with no fault before Respond, and its reply.
    pub fn answer(
        &mut self,
        v: usize,
        before: impl FnOnce(&mut Flagged, &mut Process),
    ) -> Result<Answered, String> {
        let place = self.place(v);
        let s = self.flagged(place, &mut |_| ())?;
        let j = s.flags(place)[0];
        self.ask(s, place, j, before)
    }
    /// vw'' of the signer at a place.
    pub fn view(&self, place: usize, asked: &[Vec<Vec<u8>>], msg: &[u8]) -> Digest {
        let (t, k) = (self.seats.len(), self.c.group().row().attempts());
        view(&self.gid(), self.pk(), t, k, [1, 2, 3].map(|step| &asked[step][place][..]), msg)
    }
    /// The pair keys that corrupt parties hold with party v.
    pub fn held(&self, v: usize, corrupt: &[usize]) -> Vec<(usize, Key)> {
        corrupt.iter().map(|&l| (l, inner::pair(&self.stores.signer(l), self.number(v)))).collect()
    }
    /// The response of party v less the masks under these keys, each with the sign for the party that it names.
    pub fn less(&self, v: usize, x: &Answered, keys: &[(usize, Key)]) -> Ints {
        let (m, l) = (self.stores.numbers().0, self.polys());
        if m == 0 || x.reply.len() == ECHO + 1 + 608 * l {
            return clear(&x.reply, l);
        }
        let lb = label(&self.view(self.place(v), &x.asked, APPROVED), x.j, &x.pick);
        let off =
            |z: Ints, (a, key): &(usize, Key)| plus(&z, if v < *a { -1 } else { 1 }, &mask(key, &lb, l, m));
        centred(&keys.iter().fold(masked(&x.reply, l), off), m)
    }
    /// The judge of a response: whether one of these lists of keys, or its part for signers, takes all masks off. If none
    /// does, the true keys of all co-signers must.
    pub fn reads(&self, v: usize, x: Result<Answered, String>, tries: &[Vec<(usize, Key)>]) -> String {
        let m = self.stores.numbers().0;
        let opens = |x: &Answered, keys: &[(usize, Key)]| self.less(v, x, keys) == centred(&x.unmasked, m);
        let inside = |keys: &Vec<(usize, Key)>| {
            keys.iter().filter(|k| self.set >> k.0 & 1 == 1).copied().collect::<Vec<_>>()
        };
        match x {
            Err(why) => why,
            Ok(x) if x.reply.len() == ECHO + 1 => "no response fits 19 bits, and none leaves".into(),
            Ok(x) if tries.iter().any(|keys| opens(&x, keys) || opens(&x, &inside(keys))) => {
                "response read".into()
            }
            Ok(x) => {
                assert!(opens(&x, &self.held(v, &self.others(v))));
                "hidden by the masks of honest signers".into()
            }
        }
    }
    /// The sum of the shares of these signers.
    pub fn shares(&self, of: &[usize]) -> Ints {
        of.iter().fold(vec![[0; 256]; self.polys()], |sum, &i| plus(&sum, 1, &self.stores.share(i, self.set)))
    }
    /// A sum of T shares as the first part of a key.
    pub fn key(&self, sum: &Ints) -> Ints {
        if self.stores.numbers().0 == PRIME { centred(sum, PRIME) } else { sum.clone() }
    }
    pub fn signs(&self, sum: &Ints) -> &'static str {
        if forges(self.pk(), &lifted(&self.key(sum))) { "a forgery verifies" } else { "no forgery" }
    }
    /// The other signers.
    pub fn others(&self, v: usize) -> Vec<usize> {
        members(self.set).into_iter().filter(|&i| i != v).collect()
    }
}
