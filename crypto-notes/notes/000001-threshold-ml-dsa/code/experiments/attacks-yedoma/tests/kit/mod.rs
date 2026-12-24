//! What the plays share: set-ups, key generations and batches with a record of all messages, new processes on old
//! bytes, and the judge. An honest process is reached only through its calls on messages, but for the digest of its view,
//! which follows from the replies. The state of a cheater is open.
//! The judge also picks messages by how an attempt ends (pass, ending), which stands for retries on further attempts.
#![allow(dead_code, unused_imports)]
#[path = "../../../../yedoma/tests/common/mod.rs"]
pub mod common;

pub use attacks_yedoma::report;
use common::hand::{Ask, Replies};
use common::replay::{Record, started};
use common::standard::{End, Pass};
use common::{World, keys};
use harness::seed::Seeds;
use mldsa::encode::{SecretParts, sk_encode};
use mldsa::{MAX_K, MAX_L, Poly, Set::MlDsa65, ring};
use seed_engine::keys::{Keys, Long, Origin, Terms};
use seed_engine::name::Request;
use seed_engine::program::{Plan, members};
use seed_engine::relay::Relay;
use seed_engine::sealed::{Process, load};
use seed_engine::setup::{self, Setup};
use seed_engine::{Abort, Set};
use std::sync::Mutex;
use yedoma::Party;
use yedoma::batch::Watch;
use yedoma::ideal::open;
use yedoma::items::{Name, Named, New, Order};
use yedoma::key::{Group, Share};
use yedoma::keygen::{Host, Keygen};
use yedoma::layout::Layout;
use yedoma::party::digests;
use yedoma::profile::{Kind, Profile};
use yedoma::rule::Limits;
use yedoma::sign::{Script, Stage};

pub const ALL: Limits = Limits::ALL;

/// The messages of all holders, or the replies to them, round by round.
pub type Rounds = Vec<Vec<Vec<u8>>>;

/// The public keys of two dealers.
const DEALERS: [&[u8]; 2] = [&[5; 32], &[8; 32]];
/// The lists of ML-KEM keys that plays have named.
static LISTS: Mutex<Vec<Vec<Vec<u8>>>> = Mutex::new(Vec::new());

/// The digest of the key of the first or the second dealer.
pub fn dealer(i: usize) -> [u8; 64] {
    Origin::of(DEALERS[i]).encode()[1..].try_into().unwrap()
}

/// Terms for the holders of these ML-KEM keys.
pub fn terms_for(p: &Profile, kems: &[Vec<u8>]) -> Terms {
    LISTS.lock().unwrap().push(kems.to_vec());
    Terms { holders: setup::holders(kems).unwrap(), ..common::terms(p, Long::Aes) }
}

/// The record of a caller that trusts this origin and the holders whom these terms name.
pub fn record(terms: &Terms, from: Origin) -> keys::Record {
    let named = |x: &&Vec<Vec<u8>>| setup::holders(x) == Some(terms.holders);
    let kems = LISTS.lock().unwrap().iter().find(named).unwrap().clone();
    keys::Record { dealer: DEALERS.into_iter().find(|&key| Origin::of(key) == from), kems }
}

/// The judge: s_1 is short, t less A s_1 is short, and the key signs a new message under three stock verifiers.
pub fn signs(g: &Group, s1: &[u32]) -> bool {
    let short = |v: &[u32]| v.iter().all(|&x| ring::centre(x).abs() <= 4);
    if s1.len() != 1280 || !short(s1) {
        return false;
    }
    let (rho, zero) = (g.pk[..32].try_into().unwrap(), [0; 256]);
    let mut s =
        SecretParts { rho, key: [1; 32], tr: g.tr, s1: [zero; MAX_L], s2: [zero; MAX_K], t0: [zero; MAX_K] };
    s.s1[..5].as_flattened_mut().copy_from_slice(s1);
    let mut w = [zero; 6];
    g.a.times(&s.s1[..5], &mut w);
    for i in 0..6 {
        s.s2[i] = g.t[i];
        ring::sub_assign(&mut s.s2[i], &w[i]);
        s.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t[i]).1);
    }
    if !short(s.s2[..6].as_flattened()) {
        return false;
    }
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    sk_encode(MlDsa65, &s, &mut sk);
    mldsa::sign(MlDsa65, &sk, b"", b"never approved", &[0; 32], &mut sig)
        && harness::stock::verifies(&g.pk, b"", b"never approved", &sig)
}

/// A set-up among the holders on their ML-KEM keys.
pub struct SetUp {
    pub terms: Terms,
    /// The seeds of the ML-KEM keys, the 64 bytes of this set-up and, in the sealed form, the lasting keys.
    pub own: Vec<[u8; 64]>,
    pub fresh: Vec<[u8; 64]>,
    pub lasting: Vec<[u8; 32]>,
    pub kems: Vec<Vec<u8>>,
    pub sent: Rounds,
    pub replies: Rounds,
    /// The stores, as a new process of each holder reads them.
    pub keys: Vec<Keys>,
}

impl SetUp {
    pub fn new(p: &Profile, seeds: Seeds) -> SetUp {
        let own: Vec<_> = (0..p.n).map(|j| seeds.get("kem", j, 0)).collect();
        SetUp::among(p, own, (0..p.n).map(|j| seeds.get("set-up", j, 0)).collect(), seeds)
    }

    /// On these seeds of ML-KEM keys and these bytes.
    pub fn among(p: &Profile, own: Vec<[u8; 64]>, fresh: Vec<[u8; 64]>, seeds: Seeds) -> SetUp {
        let kems: Vec<_> = own.iter().map(setup::kem_key).collect();
        let terms = terms_for(p, &kems);
        let lasting: Vec<[u8; 32]> =
            (0..p.n * p.sealed() as usize).map(|j| seeds.get("lasting", j, 0)).collect();
        let (sent, replies, keys) = (Vec::new(), Vec::new(), Vec::new());
        let mut up = SetUp { terms, own, fresh, lasting, kems, sent, replies, keys };
        let (mut states, mut now): (Vec<_>, Vec<_>) = (0..p.n).map(|j| up.start(j).unwrap()).unzip();
        for round in 1..=setup::ROUNDS {
            let to = setup::relay(&terms, round, &now).unwrap();
            up.sent.push(now);
            up.replies.push(to.clone());
            if round == setup::ROUNDS {
                up.keys = states.into_iter().zip(&to).map(|(x, r)| started(&x.finish(r).unwrap())).collect();
                break;
            }
            (states, now) = states.into_iter().zip(&to).map(|(x, r)| x.step(r).unwrap()).unzip();
        }
        up
    }

    /// A new process of holder j starts this set-up on the old bytes.
    pub fn start(&self, j: usize) -> Result<(Setup, Vec<u8>), Abort> {
        let (t, kems, own, fresh) = (&self.terms, &self.kems, &self.own[j], &self.fresh[j]);
        match self.lasting.get(j) {
            Some(key) => Setup::sealed(t, j, kems, own, (key, &mut Process::new(&keys::BUILD)), fresh),
            None => Setup::new(t, j, kems, own, fresh),
        }
    }
}

/// A process starts key generation on these bytes, and gives its salt.
pub fn begun(p: &Profile, keys: &mut Keys, fresh: &[u8; 64]) -> Result<(Keygen, Vec<u8>), Abort> {
    let known = record(&keys.terms, keys.origin());
    if p.sealed() {
        Keygen::sealed(p, (keys, known.dealer, &known.kems), fresh)
    } else {
        Keygen::new(p, known.with(keys), fresh)
    }
}

/// Its next message, with the digest of the replies so far, which the coordinator can form too.
pub fn stepped(party: &mut Keygen, keys: &Keys, reply: &[u8]) -> Result<(Vec<u8>, [u8; 64]), Abort> {
    let mut view = [0; 64];
    Ok((party.step_with(keys, reply, &mut |_, run| view = run.digest())?, view))
}

/// A key generation.
pub struct Made {
    pub p: Profile,
    pub keys: Vec<Keys>,
    pub rec: Record,
    pub host: Host,
    pub group: Group,
    pub shares: Vec<Share>,
}

impl Made {
    /// On these stores.
    pub fn on(p: &Profile, stores: &[Keys], seeds: Seeds) -> Made {
        let mut keys: Vec<_> = stores.iter().map(started).collect();
        let mut host = Host::new(p, &keys[0].terms, &keys[0].name).unwrap();
        let fresh = (0..p.n).map(|j| seeds.get("keygen", j, 0)).collect();
        let mut rec = Record { fresh, ..Record::default() };
        let (mut parties, salts): (Vec<_>, Vec<_>) =
            (0..p.n).map(|j| begun(p, &mut keys[j], &rec.fresh[j]).unwrap()).unzip();
        rec.request = host.round(&salts).unwrap().remove(0);
        let (mut sent, mut view): (Vec<_>, _) =
            ((0..p.n).map(|j| parties[j].step(&keys[j], &rec.request).unwrap()).collect(), [0; 64]);
        loop {
            let replies = host.round(&sent).unwrap();
            rec.sent.push(sent);
            rec.replies.push(replies.clone());
            rec.views.push(view);
            if parties[0].waits_for_verdict() {
                let shares: Vec<_> =
                    parties.into_iter().zip(&replies).map(|(x, r)| x.finish(r).unwrap()).collect();
                return Made { p: *p, keys, rec, host, group: shares[0].group().clone(), shares };
            }
            let next: Vec<_> =
                (0..p.n).map(|j| stepped(&mut parties[j], &keys[j], &replies[j]).unwrap()).collect();
            view = next[0].1;
            sent = next.into_iter().map(|x| x.0).collect();
        }
    }

    /// After a set-up of its own.
    pub fn new(p: &Profile, seed: u64) -> (SetUp, Made) {
        let up = SetUp::new(p, Seeds::Run(seed));
        let made = Made::on(p, &up.keys, Seeds::Run(seed));
        (up, made)
    }

    /// A new process of holder j on its store.
    pub fn party(&self, j: usize) -> Party {
        let mut x =
            Party::new(Share::decode(&self.shares[j].encode()).unwrap(), started(&self.keys[j])).unwrap();
        x.admit_guards(&[(1 << if self.p.fixed { self.p.t } else { self.p.m }) - 1]);
        x
    }

    /// New processes of all holders. A second start on one seed is a copy of each.
    pub fn world(&self, seed: u64) -> World {
        let shares = self.shares.iter().map(|x| Share::decode(&x.encode()).unwrap()).collect();
        World::of(shares, self.keys.iter().map(started).collect(), Seeds::Run(seed))
    }

    /// The same after one batch among them. The nonces behind the points are kept for judges, and to pick messages.
    pub fn ready(&self, seed: u64, limits: Limits, attempts: usize) -> World {
        let mut w = self.world(seed);
        w.parties.iter_mut().for_each(|x| x.set_limits(limits));
        w.batch(&mut harness::Meter::new(w.terms.n), attempts).unwrap();
        note_nonces(&mut w);
        w
    }

    /// The true key, for judges.
    pub fn secret(&self) -> SecretParts {
        let points: Vec<_> = self.shares.iter().map(|x| x.opened().0).collect();
        let (g, s) = (&self.group, open((1 << points.len()) - 1, 0, &points));
        let (s1, s2, t0) = ([[0; 256]; MAX_L], [[0; 256]; MAX_K], [[0; 256]; MAX_K]);
        let mut key = SecretParts { rho: g.pk[..32].try_into().unwrap(), key: [0; 32], tr: g.tr, s1, s2, t0 };
        key.s1.as_flattened_mut()[..1280].copy_from_slice(&s[..1280]);
        key.s2.as_flattened_mut()[..1536].copy_from_slice(&s[1280..]);
        (0..6).for_each(|i| key.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t[i]).1));
        assert!(signs(g, &s[..1280]));
        key
    }
}

/// Keeps the nonces behind the points of all ready attempts.
pub fn note_nonces(w: &mut World) {
    let (who, set) = (&w.parties[..w.preparers.len()], (1 << w.preparers.len()) - 1);
    for name in w.coordinator.ready().0 {
        let held: Vec<_> = who.iter().map(|x| x.attempt(&name).unwrap()).collect();
        let kept: Vec<_> = who.iter().map(|x| x.part(&held[0].1).unwrap()).collect();
        let mut y = open(set, kept[0].new.slot, &kept.iter().map(|x| &x.y[..]).collect::<Vec<_>>());
        y.extend(open(set, held[0].2.new.slot, &held.iter().map(|x| &x.2.y[..]).collect::<Vec<_>>()));
        w.clear.nonces.push((name, y));
    }
}

/// The standard's pass on the first attempt of a request, for judges and to pick messages.
pub fn pass(w: &World, key: &SecretParts, ask: &Ask) -> Pass {
    let mu = digests(w.parties[0].group(), b"", &ask.message).unwrap().0;
    common::standard::pass(key, &mu, w.clear.nonce(&ask.attempts[0]), 55)
}

/// The request with a message from number from on, on which this pass ends as asked.
pub fn ending(w: &World, key: &SecretParts, ask: &Ask, from: u32, good: fn(&End) -> bool) -> Option<Ask> {
    let with = |i: u32| Ask { message: i.to_le_bytes().to_vec(), ..ask.clone() };
    (from..from + 60).map(with).find(|x| w.whole(&x.attempts[0]) && good(&pass(w, key, x).end))
}

/// Requests on each ready attempt, with the first gate.
pub fn asks(w: &World) -> impl Iterator<Item = Ask> {
    (0..w.coordinator.ready().0.len()).map(|a| w.ask(a, 0))
}

pub fn signed(e: &End) -> bool {
    matches!(e, End::Signed(_))
}

/// A coordinator that does not lie.
pub fn honest(_: &Script, _: &Relay, _: &mut Replies) {}

/// The copies take the places of the parties of set.
pub fn swap(w: &mut World, copy: &mut World, set: Set) {
    members(set).into_iter().for_each(|j| std::mem::swap(&mut w.parties[j], &mut copy.parties[j]));
}

/// The difference of two challenges.
pub fn gap(a: &Poly, b: &Poly) -> Poly {
    core::array::from_fn(|i| ring::sub(a[i], b[i]))
}

/// An order of this many attempts on new parts, all of one turn and slot.
pub fn order(count: usize, gates: usize, new: New, online: Set) -> Order {
    let attempts = (0..count).map(|i| [Named::New(i), Named::New(i)]).collect();
    Order { online, kept: vec![new; count], fresh: vec![new; count], attempts, gates }
}

/// A batch.
pub struct Done {
    pub rec: Record,
    pub request: Request,
    pub order: Order,
    pub layout: Layout,
    pub plan: Plan,
    pub digest: [u8; 64],
}

impl Done {
    /// A batch with no carried part among the first preparers, on the salts of this number. All pass.
    pub fn new(w: &mut World, order: &Order, number: u64) -> Done {
        let (n, g) = (w.preparers.len(), w.parties[0].group().clone());
        let fresh: Vec<[u8; 64]> = (0..n).map(|j| w.seeds.get("salt", j, number)).collect();
        let salts = (0..n).map(|j| w.parties[j].salt(&fresh[j], &[]).unwrap().try_into().unwrap()).collect();
        let (preparers, body) = ((1 << n) - 1, order.encode());
        let request = Request { kid: g.kid, setup: w.setup, preparers, outsiders: 0, body, salts };
        let mut watch = Watch::new(&g, &w.terms, &request, order, &[]).unwrap();
        let mut rec = Record { request: request.encode(), fresh, ..Record::default() };
        let mut sent: Vec<_> = (0..n).map(|j| w.parties[j].join(&rec.request).unwrap()).collect();
        loop {
            rec.views.push(watch.parts().1.digest());
            let replies = watch.round(&sent).unwrap();
            rec.sent.push(sent);
            rec.replies.push(replies.clone());
            if w.parties[0].waits_for_verdict() {
                (0..n).for_each(|j| w.parties[j].verdict(&replies[j]).unwrap());
                let (layout, plan) = Layout::new(&g.profile, &w.terms, preparers, order, &[], 0).unwrap();
                let digest = watch.seen().unwrap().digest;
                return Done { rec, request, order: order.clone(), layout, plan, digest };
            }
            sent = (0..n).map(|j| w.parties[j].step(&replies[j]).unwrap()).collect();
        }
    }

    /// The name of attempt a, and of gate g.
    pub fn attempt(&self, a: usize) -> Name {
        Name { batch: self.digest, index: self.order.index(Kind::Low, a) }
    }

    pub fn gate(&self, g: usize) -> Name {
        Name { batch: self.digest, index: self.order.gate(g) }
    }

    /// A new process draws the old salt and joins the recorded request.
    pub fn joined(&self, mut process: Party, j: usize) -> Result<Party, Abort> {
        process.salt(&self.rec.fresh[j], &[])?;
        process.join(&self.rec.request)?;
        Ok(process)
    }

    /// Honest runs on one message, attempt by attempt, until one releases: the attempt, z and c.
    pub fn release(
        &self,
        w: &mut World,
        attempts: std::ops::Range<usize>,
    ) -> Option<(usize, Vec<u32>, Poly)> {
        let (online, approvers) = w.coordinator.sets();
        for a in attempts {
            let gates =
                vec![(0..self.order.gates).map(|g| self.gate(g)).find(|g| w.parties[0].gate(g).is_some())?];
            let (message, attempts, approve, rounds) =
                (b"approved".to_vec(), vec![self.attempt(a)], Set::MAX, usize::MAX);
            let (approved, absent, late) = (None, 0, (0, 0));
            let ask =
                Ask { online, approvers, message, attempts, gates, approved, approve, absent, late, rounds };
            let seen = w.run(&ask, ALL, &mut honest);
            w.parties.iter_mut().for_each(|x| x.withdraw());
            if let Some(z) = seen.first(Stage::Release) {
                return Some((a, z.to_vec(), seen.script.as_ref().unwrap().tries[0].c));
            }
        }
        None
    }
}
