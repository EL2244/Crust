//! Batches of Serac with the record of the coordinator, changed stores, and releases of the second kind.
#![allow(dead_code)]
#[path = "../../../../serac/tests/common/mod.rs"]
pub mod common;
pub mod open;

use common::{World, copies, hand};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::{Poly, ring};
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::Long;
use seed_engine::name::Request;
use seed_engine::prime::{self, Six};
use seed_engine::wire;
use serac::coordinator::{Turn, Want};
use serac::key::Share;
use serac::profile::Profile;
use serac::view::FIRST;
use serac::{Abort, Approval, Coordinator, kits};

pub type Cell = (usize, usize, usize);
pub type Messages = Vec<Vec<u8>>;
type Fill<'a> = &'a mut dyn FnMut(&mut World, Want);
type Step<'a> = &'a dyn Fn(usize, &mut serac::Party) -> Result<Vec<u8>, Abort>;

pub fn row((t, n, f): Cell, stages: usize) -> Profile {
    Profile::row(t, n, f, stages).unwrap()
}

pub fn name((t, n, _): Cell) -> String {
    format!("{t} of {n}")
}

pub fn gain(key: bool) -> &'static str {
    if key { "the key" } else { "no key" }
}

/// A set-up on ML-KEM keys and a key with no dealer.
pub fn generated(p: &Profile, label: &'static str) -> World {
    let mut w = World::generated(&mut Meter::new(p.cores.n), p, Long::Aes, Seeds::Fixed(label)).unwrap();
    w.coordinator.look_ahead = false;
    w
}

/// New processes on the stores, after some shares have changed under a digest that fits. A fault before the digest is
/// formed does this, or a writer that reads the store. The coordinator takes the group of the last holder.
pub fn rewritten(w: &World, change: impl Fn(usize, &mut Vec<u8>)) -> World {
    let load = |j: usize| {
        let (share, keys) = copies::store(w, j);
        let mut b = share.encode().to_vec();
        change(j, &mut b);
        let mut share = Share::decode(&b).unwrap();
        share.forge(&keys);
        (share, keys)
    };
    let (shares, keys) = (0..w.terms.n).map(load).unzip();
    let mut out = World::of(shares, keys, w.seeds);
    out.coordinator =
        Coordinator::new(out.parties[w.terms.n - 1].group(), &w.terms, hand::set(&w.signers)).unwrap();
    out.coordinator.look_ahead = false;
    out
}

/// What the coordinator holds of a batch. Round 0 is Join.
pub struct Record {
    pub request: Request,
    pub number: u64,
    pub sent: Vec<Messages>,
    pub replies: Vec<Messages>,
    /// The answers to Verdict.
    pub ends: Messages,
}

/// How a changed share ends under its old digest.
pub fn stale(w: &World, j: usize, change: impl Fn(usize, &mut Vec<u8>)) -> Abort {
    let (share, keys) = copies::store(w, j);
    let mut b = share.encode().to_vec();
    change(j, &mut b);
    serac::Party::new(Share::decode(&b).unwrap(), keys).err().unwrap()
}

/// The signers run a recorded batch again, with the 48 bytes of this number. If there are helpers, the record stands in
/// for them and the coordinator sends the old replies.
pub fn again(w: &mut World, order: (Want, usize), noise: u64, old: &Record) -> Result<(), Abort> {
    let (seeds, helpers, asks) = (w.seeds, w.terms.n - w.signers.len(), w.coordinator.ask());
    let with = |old: &Messages, new: Messages| [&old[..helpers], &new].concat();
    let signers = &mut w.parties[helpers..];
    let each = |all: &mut [serac::Party], step: Step| {
        all.iter_mut().enumerate().map(|(k, x)| step(helpers + k, x)).collect::<Result<Messages, _>>()
    };
    let salts = each(signers, &|j, x| x.salt(&seeds.get("salt", j, old.number), &asks[j]))?;
    let salts = with(&old.request.salts.iter().map(|x| x.to_vec()).collect(), salts);
    let request = w.coordinator.request(order.0, order.1, &salts)?;
    let mut now = each(signers, &|j, x| x.join(&seeds.get("noise", j, noise), &request))?;
    for sent in &old.sent {
        let (replies, last) = w.coordinator.batch(if helpers > 0 { sent } else { &now })?;
        now = each(signers, &|j, x| if last { x.verdict(&replies[j]) } else { x.step(&replies[j]) })?;
    }
    w.coordinator.passed(&with(&old.ends, now))
}

/// A batch on new salts, with the 48 bytes of this number. bend changes the messages of cheaters in a round, and in the
/// round usize::MAX their answers to Verdict.
pub fn record(
    w: &mut World,
    (want, count): (Want, usize),
    noise: u64,
    bend: &dyn Fn(usize, &mut Messages),
) -> Result<Record, Abort> {
    let (seeds, number) = (w.seeds, w.batches.iter().sum());
    let salts = w.salts(&mut Meter::new(w.terms.n), want).unwrap();
    let request = w.coordinator.request(want, count, &salts)?;
    let mut out = Record {
        request: Request::decode(&request)?,
        number,
        sent: Vec::new(),
        replies: Vec::new(),
        ends: Vec::new(),
    };
    let join = |(j, x): (usize, &mut serac::Party)| x.join(&seeds.get("noise", j, noise), &request);
    let mut now: Messages = w.parties.iter_mut().enumerate().map(join).collect::<Result<_, _>>()?;
    loop {
        bend(out.sent.len(), &mut now);
        let (replies, last) = w.coordinator.batch(&now)?;
        let next = |(x, r): (&mut serac::Party, &Vec<u8>)| if last { x.verdict(r) } else { x.step(r) };
        let ends: Vec<_> = w.parties.iter_mut().zip(&replies).map(next).collect();
        out.sent.push(now);
        out.replies.push(replies);
        now = ends.into_iter().collect::<Result<_, _>>()?;
        if last {
            bend(usize::MAX, &mut now);
            w.coordinator.passed(&now)?;
            return Ok(Record { ends: now, ..out });
        }
    }
}

/// A batch in which a cheater may change its deposits.
pub fn deposits(w: &mut World, order: (Want, usize), change: &dyn Fn(&mut Messages)) {
    let bend =
        |round: usize, sent: &mut Messages| (0..(round == usize::MAX) as usize).for_each(|_| change(sent));
    record(w, order, w.batches.iter().sum(), &bend).unwrap();
}

/// The answers of all signers, each on an approval for the group in its store.
pub fn answers(w: &mut World, message: &[u8], entries: &[Vec<u8>]) -> Messages {
    let s = hand::set(&w.signers);
    let one = |(&j, e): (&usize, &Vec<u8>)| {
        let a = Approval::new(w.parties[j].group(), s, b"", message).unwrap();
        w.parties[j].sign(&a, e).unwrap()
    };
    w.signers.clone().iter().zip(entries).map(one).collect()
}

/// Signs until the coordinator is about to send this step of some attempt. fill runs the batches that it wants. With no
/// fill it ends with no entries.
pub fn until(w: &mut World, message: &[u8], step: usize, mut fill: Option<Fill>) -> Messages {
    w.parties.iter_mut().for_each(|x| x.withdraw());
    let mut turn = w.coordinator.begin(b"", message).unwrap();
    loop {
        turn = match turn {
            Turn::Send(entries) if w.coordinator.current().unwrap().1 == step => return entries,
            Turn::Send(entries) => {
                let sent = answers(w, message, &entries);
                w.coordinator.round(&sent).unwrap()
            }
            Turn::Signed(_) => w.coordinator.begin(b"", message).unwrap(),
            Turn::Empty(want) => {
                let Some(fill) = &mut fill else { return Vec::new() };
                fill(w, want);
                w.coordinator.resume().unwrap()
            }
        }
    }
}

pub fn honest(w: &mut World, want: Want) {
    w.fill(&mut Meter::new(w.terms.n), want, [24, 24, 64]).unwrap();
}

/// The sum of the responses in the release of the second kind, with wraps and locks taken off. None if it is not short.
pub fn opened(w: &World, view: &Digest, sent: &Messages) -> Option<Vec<u32>> {
    let (count, mut keys, mut z) = (w.terms.f + 1, Vec::new(), vec![0; 1280]);
    let mut last = vec![0u8; 32 * count];
    for (i, &keeper) in w.signers[..count].iter().enumerate() {
        let parts: Vec<_> = sent.iter().map(|m| &m[FIRST * i..FIRST * (i + 1)]).collect();
        let (mut own, mut wrap) = (Vec::new(), vec![0; last.len()]);
        parts.iter().fold(K::ZERO, |s, x| s.plus(&K::decode(x))).encode(&mut own);
        let second = parts.iter().map(|x| wire::take_f(&x[32..64]).unwrap()).reduce(|s, x| s.plus(&x));
        wire::put_f(&mut own, &second.unwrap());
        parts.iter().fold(Six::default(), |s, x| s.plus(&Six::decode(&x[64..]).unwrap())).encode(&mut own);
        hash::oracle("serac/wrap", &[view, &[keeper as u8], &own]).squeeze(&mut wrap);
        last.iter_mut().zip(wrap).for_each(|(x, y)| *x ^= y);
        keys.push(own);
    }
    for m in sent {
        last.iter_mut().zip(&m[FIRST * count..]).for_each(|(x, y)| *x ^= y);
        let part = wire::take_residues(&m[(FIRST + 32) * count..], 1280).unwrap();
        z.iter_mut().zip(part).for_each(|(x, y)| *x = ring::add(*x, y));
    }
    for (i, &keeper) in w.signers[..count].iter().enumerate() {
        let (own, mut lock) = ([&keys[i][..], &last[32 * i..32 * (i + 1)]].concat(), vec![0; 1280]);
        hash::residues(&mut hash::oracle("serac/lock", &[view, &[keeper as u8], &own]), &mut lock);
        z.iter_mut().zip(lock).for_each(|(x, y)| *x = ring::sub(*x, y));
    }
    Some(z).filter(|z| short(z))
}

pub fn short(z: &[u32]) -> bool {
    z.iter().all(|x| ring::centre(*x).abs() < 1 << 20)
}

/// For the judge: whether the kit of the attempt in flight passes on this number.
pub fn passes(w: &World, number: u64) -> bool {
    let (e, of, s) = (w.terms.small(), w.coordinator.current().unwrap().0, hand::set(&w.signers));
    let kit = |j: usize| w.parties[j].attempt(of).unwrap().1.unwrap().0;
    let bit = |a: usize| {
        let term = |j: usize| e.mul(e.lagrange_at(s, j, w.terms.slot(kit(j).slot)), kit(j).products[a]);
        w.signers.iter().fold(0, |x, &j| x ^ term(j))
    };
    ((0..64).map(|a| (bit(a) as u64) << a).sum::<u64>() & kits::verdict(number)).count_ones() % 2 == 1
}

/// Adds a number to D at the end of a reply.
pub fn move_d(reply: &mut [u8], by: u64) {
    let (at, mut out) = (reply.len() - 7, Vec::new());
    wire::put_wide(&mut out, &[prime::add(prime::take(&reply[at..], 1).unwrap()[0], by)], 49);
    reply[at..].copy_from_slice(&out);
}

/// c times each polynomial.
pub fn times(c: &Poly, v: &[Poly]) -> Vec<u32> {
    v.iter().flat_map(|x| ring::multiply(c, x)).collect()
}

pub fn minus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(x, y)| ring::sub(*x, *y)).collect()
}

/// s_1 from five nonces x and their products u = sum of x_l(X) s_l(1 / X), both as small integers.
pub fn from_products(x: &[i64], u: &[i64]) -> Option<Vec<u32>> {
    let hat = |v: &[i64]| {
        let mut out: Poly = core::array::from_fn(|i| ring::reduce_signed(v[i]));
        ring::ntt(&mut out);
        out
    };
    let (x, u): (Vec<_>, Vec<_>) = (x.chunks(256).map(hat).collect(), u.chunks(256).map(hat).collect());
    let mut s = vec![[0; 256]; 5];
    for i in 0..256 {
        let rows = (0..5).map(|k| (0..5).map(|l| x[5 * k + l][i]).collect()).collect();
        let column = attacks_frazil::solve(rows, (0..5).map(|k| u[k][i]).collect())?;
        (0..5).for_each(|l| s[l][i] = column[l]);
    }
    ring::vector_intt(&mut s, 5);
    Some(
        s.iter()
            .flat_map(|p| (0..256).map(|i| if i == 0 { p[0] } else { ring::sub(0, p[256 - i]) }))
            .collect(),
    )
}
