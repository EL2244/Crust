//! A set-up and a key generation on a covering, with the record of the coordinator.
#![allow(dead_code)]
use crate::common::keys;
use attacks_frazil::forges;
use frazil::key::{CAPS, Group, Share};
use frazil::profile::{Form, Profile};
use frazil::{Abort, families};
use harness::{Meter, seed::Seeds};
use mldsa::ring;
use seed_engine::family::Family;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::name::Request;
use seed_engine::pieces::Pieces;
use seed_engine::program::members;
use seed_engine::setup::{self, Setup};
use seed_engine::{Set, fq, large};
use std::collections::BTreeMap;

pub const SEEDS: Seeds = Seeds::Fixed("coverings");

pub fn rounds(form: Form) -> &'static str {
    if form == Form::Three { "three rounds" } else { "two rounds" }
}

pub fn gain(key: bool) -> &'static str {
    if key { "key" } else { "no key" }
}

pub type Messages = Vec<Vec<u8>>;

/// The rounds of a set-up, with the replies that the coordinator records.
pub fn run(
    on: (&Terms, &Family),
    started: Vec<(Setup, Vec<u8>)>,
    rounds: &[usize],
) -> (Vec<Keys>, Vec<Messages>) {
    let ((mut all, mut sent), mut replies): ((Vec<_>, Vec<_>), _) = (started.into_iter().unzip(), Vec::new());
    for &round in rounds {
        replies.push(setup::relay_on(on, round, &sent).unwrap());
        let each = all.into_iter().zip(replies.last().unwrap());
        if round == setup::ROUNDS {
            return (each.map(|(x, reply)| x.finish(reply).unwrap()).collect(), replies);
        }
        (all, sent) = each.map(|(x, reply)| x.step(reply).unwrap()).unzip();
    }
    unreachable!()
}

/// A generated key on a covering, with what the coordinator has recorded of its generation: the name of the run and the
/// opened sums of key and mask.
pub struct Key {
    pub p: Profile,
    pub shares: Vec<Share>,
    pub first: Vec<Keys>,
    /// The padded keys that each holder got in the set-up.
    pub padded: Messages,
    pub rid: Digest,
    pub opened: Vec<u64>,
}

impl Key {
    pub fn new(p: Profile) -> Result<Key, String> {
        let (family, kems) =
            (families::covering(&p).ok_or("the family is not built")?, keys::kems(p.n, SEEDS));
        let terms = Terms {
            n: p.n,
            f: p.f,
            holders: setup::holders(&kems).unwrap(),
            long: Long::Aes,
            slots: p.slots,
        };
        let start =
            |j| Setup::on((&terms, &family), j, &kems, &SEEDS.get("kem", j, 0), &SEEDS.get("set-up", j, 0));
        let (first, mut replies) =
            run((&terms, &family), (0..p.n).map(|j| start(j).unwrap()).collect(), &[1, 2, 3, 4]);
        let (m, padded) = (&mut Meter::new(p.n), replies.remove(2));
        for run in 0..8 {
            let (mut rid, mut opened) = ([0; 64], Vec::new());
            let mut look = |host: &frazil::keygen::Host, round: usize, replies: &mut Vec<Vec<u8>>| {
                let (plan, layout) = host.layout();
                rid = if round == 0 { Request::decode(&replies[0]).unwrap().name(&[]) } else { rid };
                for (wire, place) in layout.moved.iter().map(|x| (x.0, plan.place_of_public(x.1))) {
                    if plan.round(place) + 1 == round {
                        opened.extend(
                            large::take(&replies[0][plan.reply_at(place, 0)], plan.count(wire)).unwrap(),
                        );
                    }
                }
            };
            let ends =
                keys::generate_with(m, &vec![p; p.n], (&first, &kems), (SEEDS, run), (0, CAPS), &mut look);
            match ends.and_then(|all| all.into_iter().collect()) {
                Err(Abort::Test) => {}
                Err(why) => return Err(format!("key generation ends with {why:?}")),
                Ok(shares) => return Ok(Key { p, shares, first, padded, rid, opened }),
            }
        }
        Err("no key passes its test".into())
    }

    pub fn group(&self) -> &Group {
        self.shares[0].group()
    }

    pub fn signs(&self, s: &[u32]) -> bool {
        forges(self.group().pk(), self.group().t(), s)
    }

    /// The pieces of the masks on s_1 from all seeds that these holders keep, and the opened sums modulo q.
    fn known(&self, holders: Set) -> (BTreeMap<Set, Vec<u32>>, Vec<u32>) {
        let (name, mut known) = (hash::digest("frazil/move", &[&self.rid]), BTreeMap::new());
        for j in members(holders) {
            let mut pieces = Pieces::new(&self.first[j], &name);
            for at in 0..pieces.sets().len() {
                let mut words = vec![0; 640];
                pieces.read(at, &[(0, 320)], &mut words);
                let piece = |i: usize| ring::reduce((words[i / 2] >> (32 * (i % 2))) & 0x3ff_ffff);
                known.insert(pieces.sets()[at], (0..1280).map(piece).collect());
            }
        }
        let whole = |x: &u64| if *x >= large::P - 4 { *x as i64 - large::P as i64 } else { *x as i64 };
        (known, self.opened[..1280].iter().map(|x| ring::reduce_signed(whole(x))).collect())
    }

    /// Whether the opened sums less these pieces are the key.
    pub fn read(&self, holders: Set) -> bool {
        let (known, mut s) = self.known(holders);
        known.values().for_each(|x| (0..1280).for_each(|i| s[i] = ring::sub(s[i], x[i])));
        self.signs(&s)
    }

    /// The points of holder j in a lane, as these holders form them.
    pub fn points(&self, holders: Set, j: usize, lane: usize) -> Vec<u32> {
        let (known, mut s) = self.known(holders);
        for (by, x) in known.iter().map(|x| (fq::phi_at(*x.0, j, lane + 1), x.1)) {
            (0..1280).for_each(|i| s[i] = ring::sub(s[i], ring::mul(by, x[i])));
        }
        s
    }

    /// The judge's s_1, from all shares of a key for fixed signers.
    pub fn secret(&self) -> Vec<u32> {
        let all = self.p.all();
        let term = |j: usize, i: usize| ring::mul(fq::lagrange(all, j), self.shares[j].points().0[0][i]);
        (0..1280).map(|i| (0..self.p.n).fold(0, |s, j| ring::add(s, term(j, i)))).collect()
    }
}
