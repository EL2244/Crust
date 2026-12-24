//! The signers' exchange on plain bodies. A signer holds the common pair key, so a corrupt one can send any body
//! under a good pad and MAC. Here each signer sits behind a frame that takes the pad and the MACs off the bodies
//! that it sends and puts them on the bodies that it takes, over its own transcript. A test changes a body between
//! the two frames, and the change meets the receiver's checks of the content, and no MAC.
#![allow(dead_code)]
use harness::seed::Seeds;
use mldsa::{Matrix, Set};
use nunatak::engine::{self, Keys, Plan, Signer, SignerLie};
use nunatak::hash::{self, Key, Sid};
use nunatak::params::LEVELS;
use nunatak::{Abort, Roles};

/// A party's key material for the engine, with random pair keys and zero pieces.
#[derive(Clone)]
pub struct Party {
    pub number: usize,
    pub pair: [Key; 3],
    pub s1: [Vec<u32>; 3],
    pub s2: [Vec<u32>; 3],
    pub a: Matrix,
    pub tr: [u8; 64],
}

impl Party {
    pub fn keys(&self) -> Keys<'_> {
        Keys { party: self.number, pair: &self.pair, s1: &self.s1, s2: &self.s2, a: &self.a, tr: &self.tr }
    }
}

pub fn parties(seeds: Seeds) -> Vec<Party> {
    let keys: [Key; 3] = [seeds.get("pair", 0, 0), seeds.get("pair", 1, 0), seeds.get("pair", 2, 0)];
    let rho: [u8; 32] = seeds.get("rho", 0, 0);
    let party = |i: usize| {
        let mut pair = keys;
        pair[i] = [0; 32];
        Party {
            number: i,
            pair,
            s1: [vec![0; 1280], vec![0; 1280], vec![0; 1280]],
            s2: [vec![0; 1536], vec![0; 1536], vec![0; 1536]],
            a: mldsa::sample::expand_a(Set::MlDsa65, &rho),
            tr: seeds.get("tr", 0, 0),
        }
    };
    (0..3).map(party).collect()
}

/// One fresh nonce and two attempts on it: 31 openings, with halves of 160 bytes and then of 384.
pub fn plan() -> Plan {
    Plan { roles: Roles::new(1, 2, 0).unwrap(), fresh: 1, old: Vec::new(), attempts: vec![0, 0] }
}

/// The openings of plan().
pub const OPENINGS: usize = 31;
pub const N1: [u8; 32] = [1; 32];
pub const N2: [u8; 32] = [2; 32];

/// A request with both signers' tags, as E1 sends it to the dealer.
pub fn tagged(all: &[Party], plan: &Plan, rq: &[u8]) -> Vec<u8> {
    let (roles, sid) = (plan.roles, hash::sid(rq));
    let one = engine::request_tag(&all[roles.first].pair[roles.a()], &sid, true);
    let two = engine::request_tag(&all[roles.second].pair[roles.b()], &sid, false);
    [rq, &one[..], &two[..]].concat()
}

/// The honest dealer's parts for E1 and E2 under plan().
pub fn dealt(all: &[Party]) -> (Vec<u8>, Vec<u8>) {
    let rq = engine::request(&all[0].tr, &plan(), &N1, &N2);
    engine::dealer(&all[plan().roles.dealer].keys(), &tagged(all, &plan(), &rq)).expect("an honest request")
}

fn xor(key: &Key, name: &Sid, label: &str, number: u32, bytes: &mut [u8]) {
    let mut pad = vec![0u8; bytes.len()];
    hash::stream(key, name, label.as_bytes(), number).squeeze(&mut pad);
    bytes.iter_mut().zip(&pad).for_each(|(b, p)| *b ^= p);
}

/// A part of the dealer's message with its plain bytes changed, sealed again as a corrupt dealer would.
pub fn reseal(key: &Key, sid: &Sid, part: &[u8], change: impl Fn(&mut Vec<u8>)) -> Vec<u8> {
    let mut bytes = part[..part.len() - 32].to_vec();
    xor(key, sid, "nunatak/dealer", 0, &mut bytes);
    change(&mut bytes);
    xor(key, sid, "nunatak/dealer", 0, &mut bytes);
    let mut link = [0u8; 32];
    hash::stream(key, sid, b"nunatak/link-mac", 0).squeeze(&mut link);
    [&bytes[..], &hash::mac(&link, b"nunatak/dealer", &bytes)[..]].concat()
}

fn label(purpose: &str, first: bool) -> String {
    format!("nunatak/{purpose}-{}", if first { "first" } else { "second" })
}

/// Whether a plain body, as tests see it, closes with an end: its flag, and 32 zero bytes in place of the MAC.
fn has_end(body: &[u8]) -> bool {
    body.len() >= 33 && body[body.len() - 33] == 1 && body[body.len() - 32..] == [0; 32]
}

/// A signer behind its frame.
pub struct Side {
    /// The signer; E2's exists from its first body on.
    pub signer: Option<Box<Signer>>,
    /// The last plain bodies that it sent and took.
    pub last_sent: Vec<u8>,
    pub last_taken: Vec<u8>,
    party: Party,
    first: bool,
    trusting: bool,
    sid: Sid,
    transcript: Vec<u8>,
    counts: (u32, u32),
    head: Vec<u8>,
}

impl Side {
    fn common(&self) -> Key {
        self.party.pair[plan().roles.c()]
    }

    fn mac(&self, purpose: &str, first: bool, body: &[u8]) -> [u8; 32] {
        let mut key = [0u8; 32];
        hash::stream(&self.common(), &self.sid, b"nunatak/exchange-mac", 0).squeeze(&mut key);
        hash::mac(&key, label(purpose, first).as_bytes(), &[&self.transcript[..], body].concat())
    }

    /// The plain form of a body that this signer sent, with zero bytes for the MAC of its end.
    fn strip(&mut self, framed: &[u8]) -> Vec<u8> {
        let (name, mut body) = (hash::pad_name(&self.sid, &self.transcript), framed.to_vec());
        xor(&self.common(), &name, &label("pad", self.first), self.counts.0, &mut body);
        body.truncate(body.len() - 32);
        let (mut plain, at) = (body.clone(), body.len().saturating_sub(32));
        if at > 0 && body[at - 1] == 1 && body[at..] == self.mac("end", self.first, &body[..at]) {
            plain[at..].fill(0);
        }
        self.counts.0 += 1;
        self.transcript.extend_from_slice(&body);
        self.last_sent = plain.clone();
        plain
    }

    /// A plain body as the other signer would send it over this signer's transcript.
    pub fn frame(&mut self, plain: &[u8]) -> Vec<u8> {
        let mut body = plain.to_vec();
        if has_end(plain) {
            let at = body.len() - 32;
            let end = self.mac("end", !self.first, &body[..at]);
            body[at..].copy_from_slice(&end);
        }
        let name = hash::pad_name(&self.sid, &self.transcript);
        let mut framed = [&body[..], &self.mac("body", !self.first, &body)[..]].concat();
        xor(&self.common(), &name, &label("pad", !self.first), self.counts.1, &mut framed);
        self.counts.1 += 1;
        self.transcript.extend_from_slice(&body);
        self.last_taken = plain.to_vec();
        framed
    }

    /// The signer takes a plain body, and gives its plain reply, if any.
    pub fn take(&mut self, plain: &[u8]) -> Result<Option<Vec<u8>>, Abort> {
        let framed = self.frame(plain);
        let reply = match self.signer.as_mut() {
            Some(signer) => signer.exchange(&framed)?,
            None => {
                let message = [&self.head[..], &framed[..]].concat();
                let (signer, reply) =
                    engine::open_second(&self.party.keys(), plan(), &N1, &N2, Vec::new(), &message)?;
                self.signer = Some(signer);
                if self.trusting {
                    self.trust();
                }
                Some(reply)
            }
        };
        Ok(reply.map(|framed| self.strip(&framed)))
    }

    /// Makes this signer the corrupt one: it passes over its own test of the other's proof, so that it never stops
    /// a batch that the honest signer would go on with.
    pub fn trust(&mut self) {
        self.trusting = true;
        if let Some(signer) = self.signer.as_mut() {
            signer.cheat(SignerLie { trusting: true, ..SignerLie::default() });
        }
    }

    /// Whether the signer has finished the batch.
    pub fn finished(&self) -> bool {
        self.signer.as_deref().is_some_and(Signer::finished)
    }
}

/// E1 and E2 behind their frames, on the dealer's two parts, and E1's first plain body.
pub fn start(all: &[Party], parts: &(Vec<u8>, Vec<u8>)) -> ([Side; 2], Vec<u8>) {
    let roles = plan().roles;
    let rq = engine::request(&all[0].tr, &plan(), &N1, &N2);
    let sid = hash::sid(&rq);
    // The transcript opens with the chain of digests, at the head of E1's part.
    let mut digests = parts.0[..parts.0.len() - 32].to_vec();
    xor(&all[roles.first].pair[roles.a()], &sid, "nunatak/dealer", 0, &mut digests);
    digests.truncate(64 * (LEVELS + 1));
    let (signer, message) = engine::open_first(&all[roles.first].keys(), &rq, Vec::new(), &parts.0, &parts.1)
        .expect("an honest dealer");
    let (head, framed) = message.split_at(4 + parts.1.len());
    let side = |first: bool, signer: Option<Box<Signer>>| Side {
        signer,
        last_sent: Vec::new(),
        last_taken: Vec::new(),
        party: all[if first { roles.first } else { roles.second }].clone(),
        first,
        trusting: false,
        sid,
        transcript: digests.clone(),
        counts: (0, 0),
        head: head.to_vec(),
    };
    let mut sides = [side(true, Some(signer)), side(false, None)];
    let body = sides[0].strip(framed);
    (sides, body)
}

/// A run: the plain bodies as their senders made them (E1's at even places), the two signers, and the number of the
/// body that was refused with the abort, if any.
pub struct Run {
    pub log: Vec<Vec<u8>>,
    pub sides: [Side; 2],
    pub stop: Option<(usize, Abort)>,
}

impl Run {
    /// Whether no body was refused and both signers have finished.
    pub fn passed(&self) -> bool {
        self.stop.is_none() && self.sides[0].finished() && self.sides[1].finished()
    }
}

/// The three parties of a test and the dealer's parts, which all its runs share.
pub struct Batch {
    pub all: Vec<Party>,
    pub parts: (Vec<u8>, Vec<u8>),
}

impl Batch {
    pub fn new(seeds: Seeds) -> Batch {
        let all = parties(seeds);
        let parts = dealt(&all);
        Batch { all, parts }
    }

    /// One exchange, in which change(k, body) may change body k, and the signer at place liar (0 for E1, 1 for E2)
    /// is the corrupt one.
    pub fn run(&self, liar: Option<usize>, mut change: impl FnMut(usize, &mut Vec<u8>)) -> Run {
        let (mut sides, mut body) = start(&self.all, &self.parts);
        if let Some(place) = liar {
            sides[place].trust();
        }
        let (mut log, mut stop) = (Vec::new(), None);
        loop {
            let k = log.len();
            log.push(body.clone());
            change(k, &mut body);
            match sides[(k + 1) % 2].take(&body) {
                Ok(Some(reply)) => body = reply,
                Ok(None) => break,
                Err(abort) => {
                    stop = Some((k, abort));
                    break;
                }
            }
        }
        Run { log, sides, stop }
    }

    /// The bodies of the honest run, which must pass, by their fields.
    pub fn honest(&self) -> Vec<Body> {
        let run = self.run(None, |_, _| {});
        assert!(run.passed(), "the honest run passes");
        Body::all(&run.log)
    }
}

/// A plain body by its fields, with the number of the opening of its first half.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Body {
    pub swap: Option<Vec<u8>>,
    pub opening: usize,
    pub halves: Vec<Vec<u8>>,
    pub coin: Option<Vec<u8>>,
    pub level: Option<Vec<u8>>,
    pub end: Option<Vec<u8>>,
}

impl Body {
    /// Reads a body that a signer made, whose first half is that of this opening.
    pub fn read(plain: &[u8], opening: usize) -> Body {
        let mut at = 0;
        let mut next = |n: usize| {
            at += n;
            plain[at - n..at].to_vec()
        };
        let swap = (next(1)[0] == 1).then(|| next(96));
        let count = next(1)[0] as usize;
        let halves = (opening..opening + count).map(|j| next(if j < 16 { 160 } else { 384 })).collect();
        let coin = (next(1)[0] == 1).then(|| next(64));
        let has_level = next(1)[0] == 1;
        let tail = if has_end(plain) { 33 } else { 1 };
        let level = has_level.then(|| plain[at..plain.len() - tail].to_vec());
        let body = Body { swap, opening, halves, coin, level, end: (tail == 33).then(|| vec![0; 32]) };
        assert_eq!(body.bytes(), plain);
        body
    }

    /// The bodies of a log.
    pub fn all(log: &[Vec<u8>]) -> Vec<Body> {
        let (mut next, mut out) = ([0, 0], Vec::new());
        for (k, plain) in log.iter().enumerate() {
            let body = Body::read(plain, next[k % 2]);
            next[k % 2] += body.halves.len();
            out.push(body);
        }
        out
    }

    /// The plain body.
    pub fn bytes(&self) -> Vec<u8> {
        let field = |value: &Option<Vec<u8>>| match value {
            Some(bytes) => [&[1u8][..], bytes].concat(),
            None => vec![0],
        };
        let halves = [vec![self.halves.len() as u8], self.halves.concat()].concat();
        [field(&self.swap), halves, field(&self.coin), field(&self.level), field(&self.end)].concat()
    }
}
