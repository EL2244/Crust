//! A reader of recorded messages. It holds what it has read from disks, and runs the code of the crates on stores that
//! it forms itself. It lacks the bytes behind the salts of honest holders, so its processes leave out the test of the
//! own salt, and it forms the replies to Join and Verdict from its own keys.
#![allow(dead_code)]
use crate::kit::common::replay::{Record, divide, minus, recorded};
use crate::kit::common::{World, keys::BUILD};
use crate::kit::{Made, Rounds, SetUp, begun, signs};
use harness::Meter;
use mldsa::{Set::MlDsa65, ring};
use seed_engine::fq::F;
use seed_engine::hash::{self, Digest, Key};
use seed_engine::keys::{Keys, Terms, sets};
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Ring, members};
use seed_engine::rule::OWN_SALT;
use seed_engine::sealed::{Process, load};
use seed_engine::setup::makers;
use seed_engine::{Set, roots, wire};
use std::collections::BTreeMap;
use yedoma::Party;
use yedoma::batch::Batch;
use yedoma::ideal::open;
use yedoma::items::{Name, Named, Order, Part};
use yedoma::key::Group;
use yedoma::profile::Kind;

/// What a set-up shows to the network.
pub struct Shown {
    pub terms: Terms,
    pub name: Digest,
    pub sealed: bool,
    pub kems: Vec<Vec<u8>>,
    pub sent: Rounds,
}

impl Shown {
    pub fn of(up: &SetUp) -> Shown {
        let (terms, name, sealed) = (up.terms, up.keys[0].name, up.keys[0].sealed());
        Shown { terms, name, sealed, kems: up.kems.clone(), sent: up.sent.clone() }
    }

    /// The ciphertext from j to l.
    pub fn ciphertext(&self, j: usize, l: usize) -> &[u8] {
        &self.sent[1][j][1568 * (l - (l > j) as usize)..][..1568]
    }

    /// The digests of both ciphertexts of a pair, in its order.
    fn both(&self, a: usize, b: usize) -> Vec<u8> {
        [(a, b), (b, a)]
            .map(|x| hash::digest("seed-engine/ciphertext", &[self.ciphertext(x.0, x.1)]))
            .concat()
    }
}

/// The pair keys and seeds that the reader knows.
pub struct Known {
    pub terms: Terms,
    pub name: Digest,
    pub sealed: bool,
    pub pairs: BTreeMap<(usize, usize), Key>,
    pub seeds: BTreeMap<Set, Key>,
}

impl Known {
    /// After a read of these stores.
    pub fn stores(shown: &Shown, stores: &[&Keys]) -> Known {
        let (terms, name, sealed) = (shown.terms, shown.name, shown.sealed);
        let mut known = Known { terms, name, sealed, pairs: BTreeMap::new(), seeds: BTreeMap::new() };
        stores.iter().for_each(|k| known.read(k));
        known
    }

    /// With no record of the set-up.
    pub fn only(stores: &[&Keys]) -> Known {
        let (terms, name, sealed) = (stores[0].terms, stores[0].name, stores[0].sealed());
        let mut known = Known { terms, name, sealed, pairs: BTreeMap::new(), seeds: BTreeMap::new() };
        stores.iter().for_each(|k| known.read(k));
        known
    }

    pub fn read(&mut self, k: &Keys) {
        let others = (0..k.terms.n).filter(|&l| l != k.me);
        self.pairs.extend(others.map(|l| ((l.min(k.me), l.max(k.me)), k.pair_key(l))));
        self.seeds.extend(sets(k.terms.n, k.terms.f, 1 << k.me).into_iter().map(|u| (u, k.seed(u).unwrap())));
    }

    /// Steps 3 and 4 of the set-up, from the secrets of encapsulations that secret(from, to) gives.
    pub fn open(&mut self, shown: &Shown, secret: &dyn Fn(usize, usize) -> Option<Key>) {
        let (n, f) = (self.terms.n, self.terms.f);
        for (a, b) in (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b))) {
            let (Some(up), Some(down)) = (secret(a, b), secret(b, a)) else { continue };
            let (ends, mut key) = ([a as u8, b as u8], [0; 32]);
            if self.sealed {
                hash::oracle("seed-engine/sealed-pair", &[&self.name, &ends, &shown.both(a, b), &up, &down])
            } else {
                hash::oracle("seed-engine/setup-pair", &[&self.name, &ends, &up, &down])
            }
            .squeeze(&mut key);
            self.pairs.entry((a, b)).or_insert(key);
        }
        let stream = |j: usize, l: usize, label: &str, part: &[u8]| {
            let (a, b) = (j.min(l), j.max(l));
            let mark = hash::digest("seed-engine/ciphertexts", &[&shown.both(a, b)]);
            let mark = &mark[..64 * self.sealed as usize];
            Some(hash::prf(self.pairs.get(&(a, b))?, label, &[&self.name, &[a as u8, b as u8], mark, part]))
        };
        let mut found = Vec::new();
        for m in 0..n {
            let mut at = 0;
            for v in (0..n).filter(|&v| v != m) {
                let mut pads = stream(m, v, "seed-engine/setup-send", &[m as u8, v as u8]);
                for u in sets(n, f, 1 << m | 1 << v).into_iter().filter(|&u| makers(n, u).0 == m) {
                    let mut key = [0; 32];
                    if makers(n, u).1 != v {
                        if let Some(pads) = &mut pads {
                            pads.squeeze(&mut key);
                            found.push((u, core::array::from_fn(|i| key[i] ^ shown.sent[2][m][at + i])));
                        }
                        at += 32;
                    } else if let Some(mut s) = stream(m, v, "seed-engine/setup-key", &u.to_le_bytes()) {
                        s.squeeze(&mut key);
                        found.push((u, key));
                    }
                }
                // Keys for covers follow the seeds, and the reader needs none.
                let covers = self.terms.covers_of(m).into_iter().filter(|b| b >> v & 1 == 1);
                let sent =
                    |b: &Set| makers(n, !b & ((1 << n) - 1)).0 == m && makers(n, !b & ((1 << n) - 1)).1 != v;
                at += 32 * covers.filter(sent).count();
            }
        }
        for (u, key) in found {
            self.seeds.entry(u).or_insert(key);
        }
    }

    /// The same from seeds of ML-KEM keys.
    pub fn decapsulate(&mut self, shown: &Shown, own: &[(usize, [u8; 64])]) {
        let secret = |from, to| {
            let seed = own.iter().find(|x| x.0 == to)?.1;
            Some(*kem::decapsulate(kem::Set::MlKem1024, &seed, shown.ciphertext(from, to))?)
        };
        self.open(shown, &secret);
    }

    /// The judge: the seeds that it lacks or holds falsely.
    pub fn lacks(&self, stores: &[Keys]) -> usize {
        let truth = |u: Set| stores.iter().find_map(|k| k.seed(u));
        sets(self.terms.n, self.terms.f, 0)
            .into_iter()
            .filter(|u| self.seeds.get(u).copied() != truth(*u))
            .count()
    }

    /// A store for holder j, with zeros for the keys that it lacks.
    pub fn store(&self, j: usize) -> Keys {
        let (n, f) = (self.terms.n, self.terms.f);
        let mut b = [&self.terms.encode()[..], &[j as u8], &self.name].concat();
        let pair = |l: usize| self.pairs.get(&(l.min(j), l.max(j))).copied().unwrap_or_default();
        b.extend((0..n).filter(|&l| l != j).flat_map(pair));
        b.extend(sets(n, f, 1 << j).iter().flat_map(|u| self.seeds.get(u).copied().unwrap_or_default()));
        b.resize(b.len() + 32 * self.terms.covers_of(j).len() + 193, 0);
        let plain = Keys::forged(&b);
        if !self.sealed {
            return plain;
        }
        let (mut b, key, marks) = (plain.encode().to_vec(), [1; 32], vec![0; 64 * (n - 1)]);
        let mark = hash::short(&key, "seed-engine/print-mark", &[&[j as u8], &self.name]);
        let last = hash::digest("seed-engine/sealed-form", &[&plain.digest()[..], &mark, &marks]);
        let at = b.len() - 64;
        b[at..].iter_mut().for_each(|x| *x = !*x);
        load(&[&b[..], &key, &marks, &last].concat(), &mut Process::new(&BUILD)).unwrap()
    }

    /// The first f + 1 holders.
    fn panel(&self) -> Set {
        (1 << (self.terms.f + 1)) - 1
    }

    /// Whether a recorded key generation gives the key. The streams of the name give the residues under the cubes, and
    /// the recorded cubes and tops turn them into coefficients. It reads profile, record, plan and group.
    pub fn generated(&self, m: &Made) -> bool {
        let ((plan, l), request) = (m.host.layout(), &m.rec.request);
        let points = |j: usize| {
            let (mut keys, mut out) = (self.store(j), Vec::new());
            let mut own = begun(&m.p, &mut keys, &[1; 64]).unwrap().0;
            own.leave_out(OWN_SALT);
            own.step(&keys, request).unwrap();
            let join = join(&keys, &Request::decode(request).unwrap());
            let mut read = |l: &yedoma::keygen::Layout, run: &mut seed_engine::run::Run| {
                out = l.slots.iter().map(|s| run.residues(s.trits.0).to_vec()).collect::<Vec<_>>()
            };
            own.step_with(&keys, &join, &mut read).unwrap();
            out
        };
        let (all, mut s): (Vec<_>, _) = (members(self.panel()).into_iter().map(points).collect(), Vec::new());
        for (i, slot) in l.slots.iter().enumerate() {
            let a = open(self.panel(), i, &all.iter().map(|x| &x[i][..]).collect::<Vec<_>>());
            let (squares, n): (Vec<_>, _) =
                (a.iter().map(|&x| ring::mul(x, x)).collect(), slot.lines[1].count());
            let cubes = recorded(plan, &m.rec, slot.trits.2, a.len(), 23);
            let trits = roots::trits(&a, &squares, &cubes, 2 * n).unwrap();
            let tops: Vec<_> = slot.digits[6..].iter().map(|&p| recorded(plan, &m.rec, p, n, 1)).collect();
            let kept = (0..n).filter(|&i| tops.iter().any(|t| t[i] != 0)).take(slot.count);
            s.extend(kept.map(|i| ring::add(trits[i], ring::mul(3, trits[n + i]))));
        }
        signs(&m.group, &s[..1280])
    }

    /// A recorded first batch in the plain form, run again for holder j: its last digest, and the points of the nonces.
    pub fn nonces(&self, j: usize, g: &Group, rec: &Record) -> (Digest, Points) {
        let request = Request::decode(&rec.request).unwrap();
        let order = Order::decode(&g.profile, request.preparers, &request.body).unwrap();
        let keys = self.store(j);
        let salt = Salt::draw(&keys, &g.kid, &[1; 64]);
        let mut own = Batch::start_without(g, &keys, salt, &request, &order, &[], OWN_SALT).unwrap().0;
        own.step(g, &keys, &join(&keys, &request)).unwrap();
        rec.replies[1..rec.replies.len() - 1].iter().for_each(|r| drop(own.step(g, &keys, &r[j]).unwrap()));
        let run = own.parts().1;
        let verdict = negated(&run.plan().rings(), run.kept());
        let made = own.finish(&verdict).unwrap();
        let both = |x: &[Named; 2]| match *x {
            [Named::New(k), Named::New(f)] => Some(points(made.kept[k].as_ref()?, made.fresh[f].as_ref()?)),
            _ => None,
        };
        (made.digest, order.attempts.iter().map(both).collect())
    }

    /// Whether such a batch and a signature on one of its attempts give the key.
    pub fn signed(&self, g: &Group, rec: &Record, sig: &[u8]) -> bool {
        let all: Vec<_> = members(self.panel()).into_iter().map(|j| self.nonces(j, g, rec).1).collect();
        unmasks(g, self.panel(), &all, sig)
    }
}

/// For each attempt of a batch, the slot and the points of both parts of its nonce at one holder.
pub type Points = Vec<Option<[(usize, Vec<u32>); 2]>>;

fn points(kept: &Part, fresh: &Part) -> [(usize, Vec<u32>); 2] {
    [kept, fresh].map(|x| (x.new.slot, x.y.clone()))
}

/// The points that a read of the memory of a process gives.
pub fn held(process: &Party, batch: &Digest, rec: &Record) -> Points {
    let request = Request::decode(&rec.request).unwrap();
    let order = Order::decode(&process.group().profile, request.preparers, &request.body).unwrap();
    let one = |a| {
        let (_, kept, fresh) = process.attempt(&Name { batch: *batch, index: order.index(Kind::Low, a) })?;
        Some(points(process.part(&kept)?, fresh))
    };
    (0..order.attempts.len()).map(one).collect()
}

/// Whether z less a nonce behind the points of these holders, over c, signs.
pub fn unmasks(g: &Group, set: Set, all: &[Points], sig: &[u8]) -> bool {
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    assert!(mldsa::encode::sig_decode(MlDsa65, sig, &mut z, &mut h));
    let c = mldsa::sample::challenge(MlDsa65, &sig[..48]);
    let key = |a: usize| {
        let here: Vec<_> = all.iter().map(|x| x[a].as_ref()).collect::<Option<_>>()?;
        let part = |i: usize| open(set, here[0][i].0, &here.iter().map(|x| &x[i].1[..]).collect::<Vec<_>>());
        divide(&minus(z.as_flattened(), &[part(0), part(1)].concat()), &c)
    };
    (0..all[0].len()).filter_map(key).any(|s| signs(g, &s))
}

/// The reply to Join that a process on these keys expects.
fn join(keys: &Keys, request: &Request) -> Vec<u8> {
    let (rid, mut sum) = (request.name(&[]), vec![0; 32]);
    for l in members(request.preparers & !(1 << keys.me)) {
        let mut mac = [0; 32];
        keys.pair_stream(l, "seed-engine/join", &[&rid, &[l as u8, keys.me as u8]]).squeeze(&mut mac);
        sum.iter_mut().zip(mac).for_each(|(s, x)| *s ^= x);
    }
    sum
}

/// Minus one element of each ring of the check.
fn negated(rings: &[Ring], b: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for ring in rings {
        let part = &b[out.len()..out.len() + ring.bytes(1)];
        match ring {
            Ring::K => out.extend(part),
            Ring::F => wire::put_f(&mut out, &F::ZERO.minus(&wire::take_f(part).unwrap())),
            _ => {
                let all = wire::take_values(part, 26, 10).unwrap();
                wire::put_values(&mut out, &all.iter().map(|x| (1021 - x) % 1021).collect::<Vec<_>>(), 10)
            }
        }
    }
    out
}

/// A first batch through the coordinator with a record of its request and replies, and one signature on it.
pub fn one_signature(w: &mut World, attempts: usize) -> (Record, Vec<u8>) {
    let (mut m, n) = (Meter::new(w.terms.n), w.preparers.len());
    let salts = w.salts(&mut m).unwrap();
    let mut rec = Record { request: w.coordinator.request(attempts, &salts).unwrap(), ..Record::default() };
    let mut sent: Vec<_> = (0..n).map(|j| w.parties[j].join(&rec.request).unwrap()).collect();
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        rec.replies.push(replies.clone());
        if last {
            (0..n).for_each(|j| w.parties[j].verdict(&replies[j]).unwrap());
            return (rec, w.sign(&mut m, b"", b"approved", 0).unwrap());
        }
        sent = (0..n).map(|j| w.parties[j].step(&replies[j]).unwrap()).collect();
    }
}
