//! Serac: the records that a host keeps of dealt keys (proofs/second-committees-seeds.md, section 3). Names and approvals
//! are the caller's, so they stand in the plays. A false string has the head of the string of a corrupt holder, and zeros.
mod serac_rig;

use attacks_frazil::{each, outcome};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long};
use serac::coordinator::{Turn, Want};
use serac::dealer::{self, Known};
use serac::key::{GROUP_BYTES, Group, Share};
use serac::profile::Profile;
use serac::{Abort, Approval, Party};
use serac_rig::common::{World, keys};
use serac_rig::{Cell, name, row};

const DEALER: u8 = 1;
const IMPOSTOR: u8 = 2;

struct Dealt {
    p: Profile,
    stored: Vec<Keys>,
    strings: Vec<Vec<u8>>,
}

impl Dealt {
    fn new(cell: Cell) -> Dealt {
        let p = row(cell, 2);
        let stored = keys::set_up(&p, Long::Keccak, Seeds::Fixed("holders"));
        let (kems, names) = (keys::known(&p).kems, (&stored[0].name, &[DEALER; 64]));
        let deal = |i| dealer::deal(&p, &stored[0].terms, &kems, names, &fixed("bytes", i)).ok();
        let strings = (0..).find_map(deal).unwrap().iter().map(|x| x.to_vec()).collect();
        Dealt { p, stored, strings }
    }

    /// Holder j takes a string on the link of this dealer, beside these names.
    fn take(&self, j: usize, link: u8, string: &[u8], names: &[Digest]) -> Result<Share, Abort> {
        let known = Known { dealer: [link; 64], ..keys::known(&self.p) };
        dealer::take(&known, names, &self.stored[j], string, &fixed("own", j as u64))
    }

    /// The false string for j, from that of the corrupt holder c.
    fn zeros(&self, c: usize, j: usize) -> Vec<u8> {
        let mut b = [&self.strings[c][..GROUP_BYTES], &[j as u8]].concat();
        b.resize(self.strings[c].len() - 64, 0);
        hash::end("serac/string", &mut b);
        b
    }

    fn world(&self) -> World {
        let shares = (0..self.stored.len()).map(|j| self.take(j, DEALER, &self.strings[j], &[]).unwrap());
        World::of(shares.collect(), self.stored.iter().map(keys::again).collect(), Seeds::Fixed("true"))
    }
}

/// All holders have stored and reported. Then holder 0 loses its share, and the dealer falls. If the dealer has kept the
/// key of its links, which the specification has it erase, a false string comes on its link, and else on another one.
/// The last holder is corrupt.
#[test]
fn a_store_that_forgets_a_name() {
    let play = |&cell: &Cell| {
        let (d, n) = (Dealt::new(cell), cell.1);
        let kid = d.world().parties[0].group().kid;
        let one = |link: u8, names: &[Digest]| match d.take(0, link, &d.zeros(n - 1, 0), names) {
            Err(why) => format!("refused ({why:?})"),
            Ok(share) => {
                let (same, mut w) = (share.group().kid == kid, d.world());
                w.parties[0] = Party::new(share, keys::again(&d.stored[0])).unwrap();
                let joined = w.batch(&mut Meter::new(n), Want::Kits, 4);
                format!("taken, under the true kid {same}, and a batch under this kid ends in {joined:?}")
            }
        };
        format!(
            "{}, the dealer kept its key and the name is forgotten: {}; the name is kept: {}; the key was erased: {}",
            name(cell),
            one(DEALER, &[]),
            one(DEALER, &[kid]),
            one(IMPOSTOR, &[])
        )
    };
    outcome("serac-forgotten-name", &each(&[(2, 3, 1), (3, 4, 1), (3, 5, 2)], play));
}

/// Leads the signers to a signature, on an approval for each. None once a signer has none.
fn sign(w: &mut World, approval: impl Fn(usize) -> Option<Approval>, message: &[u8]) -> Option<Vec<u8>> {
    let mut m = Meter::new(w.all.len());
    let mut turn = w.coordinator.begin(b"", message).unwrap();
    loop {
        turn = match turn {
            Turn::Signed(sig) => return Some(sig),
            Turn::Empty(want) => {
                w.fill(&mut m, want, [16, 16, 32]).unwrap();
                w.coordinator.resume().unwrap()
            }
            Turn::Send(entries) => {
                let mut answers = Vec::new();
                for (&j, entry) in w.signers.iter().zip(&entries) {
                    answers.push(w.parties[j].sign(&approval(j)?, entry).ok()?);
                }
                w.coordinator.round(&answers).unwrap()
            }
        }
    }
}

/// The records and approvals of a host. It files approvals by kid or by tr, may keep two records of a public key, and
/// may let an approval outlast its record.
#[derive(Default)]
struct Host {
    by_tr: bool,
    two: bool,
    outlasts: bool,
    records: Vec<Group>,
    approved: Vec<Vec<u8>>,
}

impl Host {
    fn file(&self, g: &Group) -> Vec<u8> {
        if self.by_tr { g.tr().to_vec() } else { g.kid.to_vec() }
    }

    fn keep(&mut self, g: &Group) {
        if self.two || self.records.iter().all(|x| x.tr() != g.tr()) {
            self.records.push(g.clone());
        }
    }

    fn approve(&mut self, g: &Group) {
        if self.records.iter().any(|x| x.kid == g.kid) {
            self.approved.push(self.file(g));
        }
    }

    fn erase(&mut self, g: &Group) {
        self.records.retain(|x| x.kid != g.kid);
        let filed = self.file(g);
        self.approved.retain(|x| self.outlasts || *x != filed);
    }

    fn signs(&self, g: &Group) -> bool {
        self.records.iter().any(|x| x.kid == g.kid) && self.approved.contains(&self.file(g))
    }
}

/// The last f holders are corrupt. Each honest holder gets a false string from an impostor, under the same public key,
/// and its application approves a message for this record alone. The string comes beside the true one, or it comes
/// first and is erased on the word of the impostor.
#[test]
#[ignore = "over a minute of processor time"]
fn an_approval_filed_by_public_key() {
    let play = |&cell: &Cell| {
        let (d, n, message) = (Dealt::new(cell), cell.1, b"approved for the record of the impostor");
        let one = |by_tr: bool, two: bool, outlasts: bool, first: bool| {
            let mut w = d.world();
            let (key, signers) = (w.parties[0].group().clone(), w.signers.iter().fold(0, |s, j| s | 1 << j));
            let host = |j: usize| {
                let mut host = Host { by_tr, two, outlasts, ..Host::default() };
                let other = d.take(j, IMPOSTOR, &d.zeros(n - 1, j), &[]).unwrap().group().clone();
                host.keep(if first { &other } else { &key });
                host.keep(&other);
                host.approve(&other);
                if first {
                    host.erase(&other);
                    host.keep(&key);
                }
                host
            };
            let hosts = Vec::from_iter((0..n - cell.2).map(host));
            let approval = |j: usize| {
                let given = hosts.get(j).is_none_or(|host| host.signs(&key));
                given.then(|| Approval::new(&key, signers, b"", message).unwrap())
            };
            let sig = sign(&mut w, approval, message);
            sig.is_some_and(|sig| harness::stock::verifies(key.pk(), b"", message, &sig))
        };
        format!(
            "{}, a signature under the true key. Beside it, by tr with two records: {}; by tr with one: {}; by kid with \
             two: {}. First and erased, by tr if the approval outlasts its record: {}; by tr if not: {}; by kid if it \
             does: {}",
            name(cell),
            one(true, true, false, false),
            one(true, false, false, false),
            one(false, true, false, false),
            one(true, false, true, true),
            one(true, false, false, true),
            one(false, false, true, true)
        )
    };
    outcome("serac-approval-by-key", &each(&[(2, 3, 1), (3, 4, 1), (3, 5, 2)], play));
}
