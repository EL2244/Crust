//! Drivers for the plays on key generation in rime-earned. Honest parties run the crate's calls. What a cheater computes
//! is written here from the specifications, on messages and on its own run or store.
#![allow(dead_code, unused_imports, clippy::vec_box)]
#[path = "earned_keys_math.rs"]
mod math;

use crate::common::steps::{DATE, HEAD, LEAD, ok};
use crate::common::world::ids;
use crate::common::{files, runs};
use attacks_earned::source;
pub use math::*;
use mldsa::ring::{self, challenge_times};
use mldsa::{Poly, SignedPoly};
use rime_earned::groups::run::{self, KeyGen, Next, Relay, probe};
use rime_earned::groups::{self, Use};
use rime_earned::{Abort, Answer, Coordinator, File, Group, Kind, Parties, Process, Row, Signer, plays};

/// The round, the party and the refusal at the first stop. Round 9 is the Load.
pub type Stop = (usize, usize, Abort);
/// A stop in words, which names no party. The drivers give Refused for a run in hand where its mark stands.
pub fn stopped(e: Stop) -> String {
    assert!([Abort::Coordinator, Abort::Nobody, Abort::Refused].contains(&e.2), "{e:?}");
    let at = if e.0 == 9 { "Load".to_string() } else { format!("round {}", e.0) };
    format!("party {} stops at {at}{}", e.1, if e.2 == Abort::Refused { " behind its mark" } else { "" })
}
/// The five rounds on small groups, with all messages as the network carried them.
pub struct Run {
    pub row: Row,
    pub own: Vec<[u8; 64]>,
    pub description: Vec<u8>,
    pub runs: Vec<Box<KeyGen>>,
    pub sent: Vec<Vec<u8>>,
    pub wire: Vec<Vec<Vec<u8>>>,
    pub got: Vec<Vec<Vec<u8>>>,
    relay: Relay,
}
impl Run {
    /// Round 1 of the first run on a description.
    pub fn first(row: u8, serial: u64) -> Run {
        Run::start(row, serial, |_| (1, 0))
    }
    /// Round 1, where party i takes a count and a numbered draw of its source.
    pub fn start(row: u8, serial: u64, takes: impl Fn(usize) -> (u32, u64)) -> Run {
        let n = Row::find(row).unwrap().parties();
        Run::on(row, serial, (0..n).map(|i| source("lasting", i, 0)).collect(), takes)
    }
    /// The same on these lasting seeds.
    pub fn on(row: u8, serial: u64, own: Vec<[u8; 64]>, takes: impl Fn(usize) -> (u32, u64)) -> Run {
        let row = Row::find(row).unwrap();
        let keys: Vec<_> = own.iter().map(|s| groups::enrol(s).unwrap()).collect();
        let description = groups::describe(&row, &Use::Runs, serial, &keys);
        let begin =
            |i| KeyGen::start(&own[i], &description, takes(i).0, &source("run", i, takes(i).1)).unwrap();
        let (runs, sent) = (0..own.len()).map(begin).unzip();
        let relay = Relay::new(&description).unwrap();
        Run { relay, row, own, description, runs, sent, wire: Vec::new(), got: Vec::new() }
    }
    pub fn n(&self) -> usize {
        self.own.len()
    }
    /// The replies of the relay to the messages in hand.
    pub fn relayed(&mut self) -> Vec<Vec<u8>> {
        self.wire.push(std::mem::take(&mut self.sent));
        self.got.push(self.relay.round(self.wire.last().unwrap()).unwrap());
        self.got.last().unwrap().clone()
    }
    /// Each party takes its reply to one of the rounds 1 to 3.
    pub fn take(&mut self, replies: &[Vec<u8>]) -> Result<(), Stop> {
        let all = std::mem::take(&mut self.runs).into_iter().zip(replies).collect();
        for (i, next) in spread(all, |(k, r)| k.reply(r)).into_iter().enumerate() {
            let Next::Round(k, out) = next.map_err(|e| (self.wire.len() + 1, i, e))? else {
                panic!("a round")
            };
            self.runs.push(k);
            self.sent.push(out);
        }
        Ok(())
    }
    /// All parties go on until the messages of this round are in hand.
    pub fn until(mut self, round: usize) -> Run {
        while self.wire.len() + 1 < round {
            let replies = self.relayed();
            self.take(&replies).unwrap();
        }
        self
    }
    /// rho, from the messages of rounds 1 and 2. Rows 201 to 206 take the one that fits the stored file.
    pub fn rho(&self) -> Vec<u8> {
        if self.row.number() < 211 { vec![1; 32] } else { self.toss()[..32].to_vec() }
    }
    pub fn heads(&self, round: usize) -> Vec<u8> {
        self.wire[round - 1].iter().flat_map(|m| m[..64].to_vec()).collect()
    }
    pub fn sid(&self) -> Vec<u8> {
        hk_bytes("view", &[&groups::description_id(&self.description), &self.heads(1)], 64)
    }
    /// rho and the salt as the coins give them.
    pub fn toss(&self) -> Vec<u8> {
        hk_bytes("toss", &[&self.sid(), &self.heads(2)], 96)
    }
    /// The place in the third message of i of the part for j, if i sends j a point.
    pub fn point(&self, i: usize, j: usize) -> Option<usize> {
        let sends = |l: usize| (l + self.n() - i) % self.n() >= self.row.threshold();
        let before = (0..j).filter(|&l| l != i).map(|l| 32 + if sends(l) { POINT } else { 0 });
        sends(j).then(|| 64 + before.sum::<usize>())
    }
    /// In round 3, party c adds k times x to the point that it sends to j, under a value agree that fits.
    pub fn shift_point(&mut self, c: usize, j: usize, k: i64, x: &[SignedPoly]) {
        let at = self.point(c, j).expect("a receiver");
        let moved = packed(&plus(&unpacked(&self.sent[c][at..], 20, 7), k, x, PRIME), 20);
        let tag = probe::agree(&self.runs[c], j, &moved);
        self.sent[c][at..at + POINT + 32].copy_from_slice(&[&moved[..], &tag].concat());
    }
    /// Rounds 3 and 4, where party c commits to this image and opens it. Its own run sees its true commitment.
    pub fn open_as(&mut self, c: usize, image: &[Poly]) -> Result<(), Stop> {
        let (opening, own) = ([packed(image, 23), vec![7; 32]].concat(), self.sent[c][..64].to_vec());
        self.sent[c][..64].copy_from_slice(&probe::commitment(&self.runs[c], &opening));
        let mut replies = self.relayed();
        replies[c][64 * c..64 * c + 64].copy_from_slice(&own);
        self.take(&replies)?;
        self.sent[c] = opening;
        Ok(())
    }
    /// The images in the messages of round 4.
    pub fn images(&self) -> Vec<Vec<Poly>> {
        self.sent.iter().map(|m| unpacked(m, 23, 8)).collect()
    }
    /// The string and the signature of a cheater, from its own run, under any record.
    fn by_hand(&self, c: usize, record: &[u8], kid: &[u8; 64]) -> (Vec<u8>, Vec<u8>) {
        let (k, name) = (&self.runs[c], probe::inner(&self.description, record).1);
        let of = |x: &str| {
            probe::secrets(k).into_iter().filter(|s| s.0 == x).flat_map(|s| s.1).collect::<Vec<_>>()
        };
        let share = packed(&probe::share(k), 20);
        let body =
            [probe::pair_keys(k, kid).concat(), of("own seed"), of("seed"), share, of("Drawn")].concat();
        let store = [&body[..], &hx("store", &[&name, &le2(c), &body], 32), &name[..14], &le2(c)].concat();
        let string = probe::seal(&host_key(c), 1, &probe::string(kid, c, record, &store));
        let (identity, text) = (probe::lasting(&self.own[c]).0, [&kid[..], &le2(c)].concat());
        (string, rime::parts::sign(&identity, b"glaze/certify", &text, &[0; 32]).unwrap())
    }
    /// Round 5 on these replies, with string and signature of each party.
    pub fn certify(&mut self, cheater: Option<usize>, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Stop> {
        let (record, kid) = self.relay.record().unwrap();
        let (mut made, mut strings) = (cheater.map(|c| self.by_hand(c, &record, &kid)), Vec::new());
        for (i, k) in std::mem::take(&mut self.runs).into_iter().enumerate() {
            let (string, signature) = if cheater == Some(i) {
                made.take().unwrap()
            } else {
                let Next::Certified(done) = k.reply(&replies[i]).map_err(|e| (5, i, e))? else {
                    panic!("the end")
                };
                (done.string(&host_key(i)).unwrap().bytes().to_vec(), done.release())
            };
            strings.push(string);
            self.sent.push(signature);
        }
        Ok(strings)
    }
    /// Round 5 and the Load of each party.
    pub fn end(&mut self, cheater: Option<usize>) -> Result<runs::Keys, Stop> {
        let replies = self.relayed();
        let strings = self.certify(cheater, &replies)?;
        let ((record, kid), certificate) = (self.relay.record().unwrap(), self.relayed().swap_remove(0));
        let load = |i: usize| {
            run::load(&self.description, &kid, i as u16, &strings[i], &host_key(i), &certificate).err()
        };
        for (i, failed) in spread((0..self.n()).collect(), load).into_iter().enumerate() {
            failed.map_or(Ok(()), |e| Err((9, i, e)))?;
        }
        let (description, host_keys) = (self.description.clone(), (0..self.n()).map(host_key).collect());
        Ok(runs::Keys { description, kid, record, certificate, strings, host_keys })
    }
}
pub fn host_key(i: usize) -> [u8; 32] {
    source("host", i, 0)
}
/// The share in the store of a loaded key on small groups.
pub fn share(s: &Signer) -> Vec<Poly> {
    (0..7).map(|l| std::array::from_fn(|c| groups::probe::share_value(s, l, c))).collect()
}

/// What a cheater adds to its response, over c': its place among all parties from 0, and a vector.
pub type Mend<'a> = &'a [(usize, Short)];
/// A process for each signer of a set and the crate's coordinator, on the rows' own numbers and the stored file. The
/// caller of each step approves set and message. Tables of one play differ in set or number, which the names of the
/// processes and the bytes of Commit read.
pub struct Table {
    c: Coordinator,
    set: Parties,
    name: String,
    nodes: Vec<(Process, File)>,
    sessions: u64,
    credit: u64,
    /// The times that the coordinator named a party.
    pub named: usize,
}
impl Table {
    pub fn new(group: Box<Group>, set: &[usize], number: u8, signer: impl Fn(usize) -> Signer) -> Table {
        let name = format!("table {number} of {set:?}");
        let file = || File::install(&group, &files::stored()).unwrap();
        let node = |&i: &usize| {
            let mut p = Process::new(&[i as u8; 32], &source(&name, i, 0));
            p.admit(&LEAD);
            assert!(p.take_up(signer(i), DATE));
            (p, file())
        };
        let (nodes, own) = (set.iter().map(node).collect(), file());
        Table {
            c: Coordinator::new(group, own).unwrap(),
            set: mask(set),
            name,
            nodes,
            sessions: 0,
            credit: 0,
            named: 0,
        }
    }
    /// The reply to Respond with c' x added, or one byte short if x is empty.
    fn mended(row: &Row, pick: &[u8], x: &[SignedPoly], reply: &mut Vec<u8>) {
        let c: Poly = std::array::from_fn(|i| ring::from_signed(i32::from(pick[pick.len() - 256 + i] as i8)));
        let (at, bits, m) = match row.kind() {
            Kind::Fixed => (17, 19, 1 << 19),
            Kind::Pieces => (16, 20, 1 << 20),
            Kind::Groups => (16, 20, PRIME),
        };
        if x.is_empty() {
            reply.pop();
        } else if reply.len() > at {
            let shift: Short = x.iter().map(|x| challenge_times(&c, x)).collect();
            let z = packed(&plus(&unpacked(&reply[at..], bits, x.len()), 1, &shift, m), bits);
            reply[at..].copy_from_slice(&z);
        }
    }
    /// Runs sessions on a message until so many responses were asked for, or until a signature if first is set. It
    /// gives the number of signatures, which the stock verifiers accept.
    pub fn signs(&mut self, msg: &[u8], asks: usize, first: bool, mend: Mend) -> usize {
        let (row, gid, set) = (self.c.group().row().clone(), *self.c.group().gid(), self.set);
        let (mut asked, mut signed) = (0, 0);
        while asked < asks && !(first && signed > 0) {
            self.sessions += 1;
            let (c, n) = (&self.c, self.sessions);
            let (s, r) = c.begin(set, &source(&self.name, 99, n)).unwrap();
            let commit = |(l, x): (usize, &mut (Process, File))| {
                x.0.commit(&LEAD, &source(&self.name, ids(set)[l], n), &r[l]).unwrap()
            };
            let (states, replies): (Vec<_>, Vec<_>) = self.nodes.iter_mut().enumerate().map(commit).unzip();
            let (s, r) = s.committed(c, &replies).unwrap();
            let all = states.into_iter().zip(&mut self.nodes).zip(&r);
            let (states, replies): (Vec<_>, Vec<_>) =
                all.map(|((x, p), r)| ok(x.open(&mut p.0, &LEAD, &p.1, set, r))).unzip();
            self.credit = row.ceiling().min(self.credit + row.attempts() as u64);
            let (s, r) = s.opened(c, &replies).unwrap();
            let all = states.into_iter().zip(&self.nodes).zip(&r);
            let (states, replies): (Vec<_>, Vec<_>) =
                all.map(|((x, p), r)| ok(x.refine(&p.0, &LEAD, &p.1, r))).unzip();
            let s = s.refined(c, &replies).unwrap();
            if s.in_play() == 0 || self.credit < row.price() {
                continue;
            }
            let (s, r) = s.reveal(c, b"", msg).unwrap();
            let all = states.into_iter().zip(&self.nodes).zip(&r);
            let (states, replies): (Vec<_>, Vec<_>) =
                all.map(|((x, p), r)| ok(x.reveal(&p.0, &LEAD, &gid, b"", msg, r))).unzip();
            let (s, r) = s.revealed(c, &replies).unwrap();
            let all = states.into_iter().zip(&self.nodes).zip(&r);
            let (states, mut replies): (Vec<_>, Vec<_>) =
                all.map(|((x, p), r)| ok(x.sign(&p.0, &LEAD, r))).unzip();
            let Some((s, r)) = s.flagged(c, &replies).unwrap().ask(c) else { continue };
            let j = usize::from(r[0][HEAD]);
            for (l, x) in states.into_iter().enumerate() {
                let add = mend.iter().find(|m| m.0 == ids(set)[l]).map(|m| (plays::picked(&x, &[j]), &m.1));
                replies[l] = ok(x.respond(&mut self.nodes[l].0, &LEAD, &r[l])).1;
                add.into_iter().for_each(|(pick, x)| Table::mended(&row, &pick, x, &mut replies[l]));
            }
            (asked, self.credit) = (asked + 1, self.credit - row.price());
            match s.responded(c, &replies) {
                Ok((_, Answer::Signed(sig))) => {
                    harness::stock::assert_verifies(c.group().public_key(), b"", msg, &sig);
                    signed += 1;
                }
                Err(Abort::Party(_)) => self.named += 1,
                other => assert!(matches!(other, Ok((_, Answer::Failed)))),
            }
        }
        signed
    }
}
