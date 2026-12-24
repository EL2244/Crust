//! The driver of the plays for the coordinator of key generation. A play ends well if all honest parties hold one
//! key, their pair keys for each other and the true key tags of each honest giver, within the bound on lists and with
//! no honest party named (proofs/stateless-keygen.md, Theorems 2 and 3).
#![allow(dead_code, clippy::type_complexity)]
#[path = "../lies/mod.rs"]
mod lies;

use crate::common::Ends;
use crate::common::{
    self, first_coordinator, keygen_parties, kind, last_step, names, restarting, taking_over,
};
use harness::seed::Seeds;
pub use lies::Lie;
use lies::tell;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::{Coordinator, Status};
use nunatak_stateless::keygen::seeds::{Header, Purpose};
use nunatak_stateless::keygen::wire::{self, Delivery, Reply, Request};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::{Abort, ext, tags};

pub const SEEDS: Seeds = Seeds::Fixed("keygen coordinator");

pub type Out = Result<Vec<u8>, Abort>;
pub type Hook<'a> = &'a mut dyn FnMut(usize, &[u8], &mut [Party]) -> Out;

pub fn ask(p: usize, m: &[u8], parties: &mut [Party]) -> Out {
    parties[p].answer(m)
}

pub fn secret(i: usize) -> zeroize::Zeroizing<Vec<u8>> {
    ext::identity(&SEEDS.get("identity", i, 0)).1
}

pub fn ids() -> [Vec<u8>; 4] {
    [0, 1, 2, 3].map(|i| ext::identity(&SEEDS.get("identity", i, 0)).0)
}

pub fn pi() -> [u8; 64] {
    static PI: std::sync::OnceLock<[u8; 64]> = std::sync::OnceLock::new();
    *PI.get_or_init(|| keygen_parties(SEEDS).0.digest())
}

/// A reply as party p sends it, naming the request m.
pub fn named(p: usize, m: &[u8], r: Reply) -> Out {
    Ok(r.named(&wire::answers(&pi(), p, m)))
}

/// An earlier reply of party p under the name of the request m.
pub fn renamed(p: usize, m: &[u8], old: &[u8]) -> Out {
    named(p, m, Reply::decode_named(old)?.1)
}

/// Party c's replies pass through change, and None is silence.
pub fn changed(
    c: usize,
    mut change: impl FnMut(&Request, Reply) -> Option<Reply>,
) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    move |p, m, parties| {
        let out = parties[p].answer(m);
        if p != c {
            return out;
        }
        match change(&bare(m)?, Reply::decode_named(&out?)?.1) {
            Some(x) => named(p, m, x),
            None => Err(Abort::Link),
        }
    }
}

/// Requests for which lost holds do not reach their party.
pub fn dropping(
    mut lost: impl FnMut(usize, &Request) -> bool,
) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    move |p, m, parties| if lost(p, &bare(m)?) { Err(Abort::Link) } else { parties[p].answer(m) }
}

pub struct Drive {
    pub purpose: Purpose,
    pub c: Coordinator,
    pub parties: Vec<Party>,
    pub log: Vec<(usize, Request, Option<Reply>)>,
    /// Whether each request of the log went with the whole transcript.
    pub whole: Vec<bool>,
    /// The number of the present coordinator's key, and its last write.
    pub key: usize,
    pub disk: Vec<u8>,
    pub delivered: Vec<(usize, Delivery)>,
    pub deaf: Option<usize>,
    /// Deliveries that each party still misses, and the refusal that it gives.
    pub lose: [(usize, Abort); 4],
    pub most_lists: usize,
    pub rounds: usize,
    /// The network keeps a party's first reply to a request of these kinds, and hands it in again after each later one.
    pub repeats: fn(&Request) -> bool,
    kept: Vec<(usize, Request, Vec<u8>)>,
    /// Whether the network hands in a party's first outcome of a delivery again, before each later one.
    pub repeats_outcomes: bool,
    outcomes: [Option<([u8; 64], Result<(), Abort>)>; 4],
}

impl Drive {
    pub fn new(lies: &[(usize, Lie)]) -> Drive {
        let (purpose, mut parties) = keygen_parties(SEEDS);
        for &(i, l) in lies {
            tell(&mut parties[i], l);
        }
        let c = first_coordinator(&purpose);
        let disk = c.disk();
        Drive {
            purpose,
            c,
            parties,
            log: Vec::new(),
            whole: Vec::new(),
            key: 0,
            disk,
            delivered: Vec::new(),
            deaf: None,
            lose: [(0, Abort::Link); 4],
            most_lists: 2,
            rounds: 0,
            repeats: |_| false,
            kept: Vec::new(),
            repeats_outcomes: false,
            outcomes: [None; 4],
        }
    }

    fn replace(&mut self, c: Coordinator) {
        (self.c, self.log, self.whole, self.rounds) = (c, Vec::new(), Vec::new(), 0);
        self.disk = self.c.disk();
    }

    /// The next named coordinator takes over.
    pub fn take_over(&mut self) {
        self.key += 1;
        self.replace(taking_over(&self.purpose, self.key));
    }

    /// The first coordinator starts again with nothing and takes no mark, as one that lies may do.
    pub fn start_again(&mut self) {
        self.replace(first_coordinator(&self.purpose));
    }

    /// The present coordinator restarts from its last write.
    pub fn restart_coordinator(&mut self) {
        self.replace(restarting(&self.purpose, self.key, &self.disk).expect("a restart"));
    }

    pub fn step(&mut self, a: Hook) -> bool {
        match self.c.status() {
            Status::Going => {
                let requests = self.c.requests();
                self.disk = self.c.disk();
                self.rounds += !requests.is_empty() as usize;
                for (p, m) in requests {
                    let reply = a(p, &m, &mut self.parties);
                    let seen = reply.as_ref().ok().and_then(|b| Reply::decode_named(b).ok()).map(|x| x.1);
                    if std::env::var("TRACE").is_ok() {
                        let q = format!("{:?}", bare(&m).unwrap());
                        let r = match (&reply, &seen) {
                            (Err(e), _) => format!("Err({e:?})"),
                            (_, Some(Reply::Complain(x))) => format!("Complain{x:?}"),
                            (_, Some(x)) => {
                                format!("{x:?}").chars().take_while(|c| c.is_alphabetic()).collect()
                            }
                            _ => "?".into(),
                        };
                        let q: String = q.chars().take_while(|c| c.is_alphabetic()).collect();
                        println!("round {} party {p}: {q} (kind {}) -> {r}", self.rounds, kind(&m));
                    }
                    self.log.push((p, bare(&m).unwrap(), seen));
                    self.whole.push(kind(&m) == 16);
                    let (step, first) = (bare(&m).unwrap(), reply.clone().ok());
                    self.c.take(p, reply);
                    self.repeat(p, step, first);
                }
                true
            }
            Status::Deliver => {
                let all = self.c.deliveries();
                assert!(!all.is_empty(), "a delivery to nobody");
                for (p, m) in all {
                    self.delivered.push((p, Delivery::decode(&m).unwrap()));
                    let out = if self.deaf == Some(p) {
                        Err(Abort::Link)
                    } else if self.lose[p].0 > 0 {
                        self.lose[p].0 -= 1;
                        Err(self.lose[p].1)
                    } else {
                        self.parties[p].end(&m)
                    };
                    if std::env::var("TRACE").is_ok() {
                        println!("deliver {p}: {:?}", out.as_ref().map(|_| ()));
                    }
                    let outcome = (names(&self.parties[p], &m), out.map(|_| ()));
                    let first = *self.outcomes[p].get_or_insert(outcome);
                    if self.repeats_outcomes {
                        self.c.delivered(p, &first.0, first.1);
                    }
                    self.c.delivered(p, &outcome.0, outcome.1);
                }
                true
            }
            _ => false,
        }
    }

    /// Hands in the kept reply of party p to this step, or keeps the present one.
    fn repeat(&mut self, p: usize, step: Request, reply: Option<Vec<u8>>) {
        if !(self.repeats)(&step) {
            return;
        }
        match (self.kept.iter().find(|x| x.0 == p && x.1 == step), reply) {
            (Some(old), _) => self.c.take(p, Ok(old.2.clone())),
            (None, Some(new)) => self.kept.push((p, step, new)),
            _ => {}
        }
    }

    pub fn run(&mut self, a: Hook) {
        for _ in 0..400 {
            if !self.step(a) {
                return;
            }
        }
        panic!("the run does not end");
    }

    pub fn until(&mut self, a: Hook, kind: fn(&Request) -> bool) {
        while !self.log.iter().any(|x| kind(&x.1)) {
            assert!(self.step(a), "the run ended early: {}", self.summary());
        }
    }

    pub fn summary(&self) -> String {
        let r = self.c.refusals();
        let last = &r[r.len().saturating_sub(4)..];
        let (status, counts, named) = (self.c.status(), self.c.counts(), self.c.named());
        format!("{status:?}, rounds {}, {counts:?}, named {named:?}, last refusals {last:?}", self.rounds)
    }

    /// Runs to the end, repairs each honest party that the coordinator names for repair, and judges.
    pub fn settle(&mut self, corrupt: usize, a: Hook) -> Result<(), String> {
        self.run(a);
        for _ in 0..8 {
            for i in 0..4 {
                if i != corrupt && self.c.owes_repair(i) && self.c.repair(i) {
                    self.run(a);
                }
            }
            if self.judge(corrupt).is_ok() {
                break;
            }
        }
        self.judge(corrupt)
    }

    pub fn judge(&self, corrupt: usize) -> Result<(), String> {
        let fail = |what: String| Err(format!("{what}: {}", self.summary()));
        let honest: Vec<usize> = (0..4).filter(|&i| i != corrupt).collect();
        let mut keys: Vec<Option<Keys>> = vec![None, None, None, None];
        for &i in &honest {
            match self.parties[i].stored() {
                Some(b) if !self.c.named()[i] => keys[i] = Some(Keys::decode(&b).unwrap()),
                _ => return fail(format!("honest party {i} is named or has no keys")),
            }
        }
        for &p in &honest {
            let k = keys[p].as_ref().unwrap();
            for &g in honest.iter().filter(|&&g| g != p) {
                let o = keys[g].as_ref().unwrap();
                if (k.kd, &k.pk) != (o.kd, &o.pk) || k.lacks[g] || k.pair[g] != o.pair[p] {
                    return fail(format!("parties {p} and {g} differ in the key or their pair key"));
                }
                for w in (0..4).filter(|&w| w != p && w != g) {
                    let (chi, masks) = tags::lasting(&o.seeds[p], &k.kd, k.rules, w);
                    if k.key_tags[w][g] != tags::key_tags(&chi, &masks, &k.pieces[w]) {
                        return fail(format!("party {p} lacks the true key tags of {g} for {w}"));
                    }
                }
            }
        }
        if self.c.counts().lists > self.most_lists || self.c.status() != Status::Done {
            return fail("more than f + 1 lists, or no end".into());
        }
        Ok(())
    }

    /// The headers of the dealings in the log, by dealer.
    pub fn headers(&self) -> Vec<Option<Header>> {
        let mut out = vec![None; 4];
        for (p, _, r) in &self.log {
            if let Some(Reply::Deal(d)) = r {
                out[*p] = Some(d.header.clone());
            }
        }
        out
    }

    pub fn count(&self, party: usize, kind: impl Fn(&Request) -> bool) -> usize {
        self.log.iter().filter(|x| x.0 == party && kind(&x.1)).count()
    }
}

pub fn must(r: Result<(), String>) {
    if let Err(e) = r {
        panic!("{e}");
    }
}

pub fn is_commit(r: &Request) -> bool {
    matches!(r, Request::Commit { .. })
}

pub fn is_cubes(r: &Request) -> bool {
    matches!(r, Request::Cubes { .. })
}

pub fn is_key(r: &Request) -> bool {
    matches!(r, Request::Key { .. })
}

/// The step that a request asks for.
pub fn bare(m: &[u8]) -> Result<Request, Abort> {
    last_step(m).ok_or(Abort::Malformed)
}

/// Party p restarts from the bytes of its disk.
pub fn restart(purpose: &Purpose, p: usize, parties: &mut [Party]) {
    parties[p] = Party::restore(p, purpose, &secret(p), &parties[p].disk().encode()).unwrap();
}

/// Party p loses all writes but its purpose seed, and its caller names the coordinators again.
pub fn lose(purpose: &Purpose, p: usize, parties: &mut [Party]) {
    let disk = parties[p].disk().encode();
    parties[p] = common::named(Party::after_loss(p, purpose, &secret(p), &disk).unwrap());
}

/// Party p loses its disk and draws anew.
pub fn redraw(purpose: &Purpose, p: usize, draw: u8, fresh: u8, parties: &mut [Party]) {
    parties[p] = common::named(Party::redraw(p, purpose, &secret(p), draw, &[fresh; 32]).unwrap());
}

/// A generator of small random numbers.
pub struct Dice(pub u64);

impl Dice {
    pub fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
}
