//! Recorded runs, and processes that run them again. Honest processes are driven by the calls that a caller has. The
//! state of an honest holder is read only to build its copy and by judges.
#![allow(dead_code)]
pub mod masks;
pub mod open;
pub mod slots;

use crate::common::{World, keys};
use frazil::batch::Layout;
use frazil::items::Order;
use frazil::key::Share;
use frazil::profile::{Form, Profile};
use frazil::{Abort, Party};
use harness::{Meter, seed::Seeds};
use mldsa::keccak::Stream;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long};
use seed_engine::name::Request;
use seed_engine::program::{Place, Plan, Public, members};
use seed_engine::run::Run;
use seed_engine::{Set, gr, wire};
use std::sync::{Arc, Mutex, OnceLock};

pub type Messages = Vec<Vec<u8>>;
pub type Cell = (usize, usize, usize);

pub fn row(form: Form, (t, n, f): Cell) -> Profile {
    Profile::row(form, t, n, f).unwrap()
}

pub fn name(p: &Profile) -> String {
    let rounds = if p.form == Form::Three { "three" } else { "two" };
    format!("{} of {}, f = {}, {rounds} rounds", p.t, p.n, p.cheaters)
}

/// New processes on the stored forms of a key from key generation, on a set-up with ML-KEM keys. One key serves all
/// plays on a profile.
pub fn generated(p: &Profile) -> World {
    type Made = Arc<OnceLock<World>>;
    static ALL: Mutex<Vec<(Profile, Made)>> = Mutex::new(Vec::new());
    let seeds = Seeds::Fixed("replay");
    let made = {
        let mut all = ALL.lock().unwrap();
        if all.iter().all(|x| x.0 != *p) {
            all.push((*p, Made::default()));
        }
        all.iter().find(|x| x.0 == *p).unwrap().1.clone()
    };
    let made = made.get_or_init(|| World::with_no_dealer(&mut Meter::new(p.n), p, Long::Aes, seeds));
    let (shares, keys) = (0..p.n).map(|j| stored(made, j)).unzip();
    World::of(shares, keys, seeds, (0, 0))
}

/// The stored forms of holder j, read again.
fn stored(w: &World, j: usize) -> (Share, Keys) {
    let (share, own, _) = w.parties[j].secrets();
    (Share::decode(&share.encode()).unwrap(), keys::again(own))
}

/// A new process on the stored forms of holder j, with these rules of the engine left out.
pub fn copy(w: &World, j: usize, rules: u64) -> Party {
    let (share, own) = stored(w, j);
    Party::without(share, own, (0, rules)).unwrap()
}

/// Who is corrupt, and which honest holders run once more.
#[derive(Clone, Copy)]
pub struct Roles {
    pub cheaters: Set,
    pub hit: Set,
}

impl Roles {
    pub fn both(&self) -> Set {
        self.cheaters | self.hit
    }
}

pub fn set(holders: &[usize]) -> Set {
    holders.iter().fold(0, |s, j| s | 1 << j)
}

/// Values of any bytes.
pub fn values(b: &[u8], count: usize, bits: usize) -> Vec<u64> {
    let mut out = vec![0; count];
    wire::add_wide(&mut out, b, bits, true);
    out
}

pub fn packed(v: &[u64], bits: usize) -> Vec<u8> {
    let mut out = Vec::new();
    wire::put_wide(&mut out, &v.iter().map(|x| x & gr::mask(bits)).collect::<Vec<_>>(), bits);
    out
}

/// Writes values into the reply to holder j.
pub fn put(reply: &mut [u8], plan: &Plan, (x, j): (Public, usize), v: &[u64], bits: usize) {
    reply[plan.reply_at(plan.place_of_public(x), j)].copy_from_slice(&packed(v, bits));
}

/// The digest after the reply to round r. Join is round 0.
pub fn chain(g: &Digest, r: usize, reply: &[u8]) -> Digest {
    if r == 0 { *g } else { hash::close(hash::chain(r, g).with(reply)).0 }
}

pub fn even_root(y: u64, bits: usize) -> u64 {
    (1..bits).fold(0u64, |x, b| x | (x.wrapping_mul(x).wrapping_add(x) ^ y) & 1 << b)
}

pub fn odd_inverse(a: u64) -> u64 {
    (0..6).fold(a, |x, _| x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x))))
}

/// A square under whose root a lifted bit b becomes c + (1 - 2 c) b, for an even c.
pub fn moved_square(square: u64, c: u64, bits: usize) -> u64 {
    let by = odd_inverse(1u64.wrapping_sub(c.wrapping_mul(2)));
    let other = even_root(square, bits).wrapping_add(c).wrapping_mul(by);
    other.wrapping_mul(other.wrapping_add(1)) & gr::mask(bits)
}

pub fn senders(plan: &Plan, at: Place, n: usize) -> Set {
    (0..n).filter(|&j| !plan.sent_at(at, j).is_empty()).fold(0, |s, j| s | 1 << j)
}

/// The pad between a cheater and holder j at a place, on the view g. draw takes the pad of a part of this many bytes.
pub fn pad<T>(
    plan: &Plan,
    (at, g): (Place, &Digest),
    (cheater, j): (&Keys, usize),
    draw: impl Fn(&mut Stream, usize) -> T,
) -> T {
    let (r, l) = (plan.round(at), cheater.me);
    let parts: [&[u8]; 4] = [&cheater.name, &[j.min(l) as u8, j.max(l) as u8], &(r as u16).to_le_bytes(), g];
    let mut stream = hash::prf(&cheater.pair_key(j), "seed-engine/pad", &parts);
    let both = |x: &Place| !plan.sent_at(*x, l).is_empty() && !plan.sent_at(*x, j).is_empty();
    let before = plan.places_in(r).into_iter().take_while(|&x| x != at).filter(both);
    before.for_each(|x| drop(draw(&mut stream, plan.sent_at(x, j).len())));
    draw(&mut stream, plan.sent_at(at, j).len())
}

/// What the coordinator holds of a batch. Round 0 is Join, and the last round is Verdict.
pub struct Record {
    pub layout: Layout,
    pub plan: Plan,
    pub request: Vec<u8>,
    pub rid: Digest,
    /// The number under which the callers drew the bytes of the salts.
    pub number: u64,
    pub sent: Vec<Messages>,
    pub replies: Vec<Messages>,
    /// The commitments, after a pass.
    pub shown: Vec<u8>,
    /// The rules of the engine that all processes leave out.
    pub rules: u64,
}

/// The salts, the request and the messages of Join.
pub fn begin(w: &mut World, order: Order, rules: u64) -> Record {
    w.batches += 1;
    w.parties.iter_mut().for_each(|x| x.leave_out((0, rules)));
    let (seeds, number, asks) = (w.seeds, w.batches, w.coordinator.ask());
    let salt = |(j, x): (usize, &mut Party)| x.salt(&seeds.get("salt", j, number), &asks[j]).unwrap();
    let salts: Vec<_> = w.parties.iter_mut().enumerate().map(salt).collect();
    let request = w.coordinator.request(&order, &salts).unwrap();
    assert!(!w.p.fixed(), "fixed signers name their batches otherwise");
    let (rid, (layout, plan)) =
        (Request::decode(&request).unwrap().name(&[]), Layout::new(&w.p, &w.terms, &order, 0).unwrap());
    let sent = vec![w.parties.iter_mut().map(|x| x.join(&request).unwrap()).collect()];
    Record { layout, plan, request, rid, number, sent, replies: Vec::new(), shown: Vec::new(), rules }
}

/// An honest batch with Commit, after which all hold its items.
pub fn record(w: &mut World, order: Order, rules: u64) -> Record {
    let mut out = begin(w, order, rules);
    loop {
        let (replies, last) = w.coordinator.batch(out.sent.last().unwrap()).unwrap();
        let (seeds, number) = (w.seeds, out.number);
        let next = |(j, x): (usize, &mut Party)| {
            if last { x.verdict(&seeds.get("noise", j, number), &replies[j]) } else { x.step(&replies[j]) }
        };
        let sent: Messages = std::thread::scope(|s| {
            let all: Vec<_> =
                w.parties.iter_mut().enumerate().map(|x| s.spawn(|| next(x).unwrap())).collect();
            all.into_iter().map(|x| x.join().unwrap()).collect()
        });
        out.replies.push(replies);
        if last {
            out.shown = w.coordinator.committed(&sent).unwrap();
            w.parties.iter_mut().for_each(|x| x.take(&out.shown).unwrap_or(()));
            return out;
        }
        out.sent.push(sent);
    }
}

impl Record {
    pub fn round(&self, x: Public) -> usize {
        self.plan.round(self.plan.place_of_public(x))
    }

    /// A public vector modulo 2^bits.
    pub fn public(&self, x: Public, bits: usize) -> Vec<u64> {
        let b = &self.replies[self.round(x)][0][self.plan.reply_at(self.plan.place_of_public(x), 0)];
        values(b, 8 * b.len() / bits, bits)
    }

    /// The digest that the messages of round r read, after these replies to one holder.
    pub fn view(&self, replies: &[Vec<u8>], r: usize) -> Digest {
        if self.rules & seed_engine::rule::ROUND_VIEW != 0 {
            return self.rid;
        }
        (0..r).fold(self.rid, |g, k| chain(&g, k, &replies[k]))
    }

    /// The recorded replies to holder j before round r.
    pub fn to(&self, j: usize, r: usize) -> Messages {
        self.replies[..r].iter().map(|x| x[j].clone()).collect()
    }

    /// The last digest, which names the items.
    pub fn last(&self) -> Digest {
        (0..=self.plan.rounds()).fold(self.rid, |g, k| chain(&g, k, &self.replies[k][0]))
    }

    /// Holder j draws its salt from the old bytes and joins the old request.
    pub fn join(&self, w: &World, x: &mut Party, j: usize) -> Result<Vec<u8>, Abort> {
        x.salt(&w.seeds.get("salt", j, self.number), &[])?;
        x.join(&self.request)
    }

    /// One resumption of honest holder j on these replies. It gives its next message.
    pub fn resume(&self, w: &World, j: usize, replies: &[Vec<u8>]) -> Vec<u8> {
        let mut x = copy(w, j, self.rules);
        let first = self.join(w, &mut x, j).unwrap();
        replies.iter().fold(first, |_, reply| x.step(reply).unwrap())
    }

    /// A copy of holder j after the pass, with these bytes for Commit.
    pub fn passed(&self, w: &World, j: usize, noise: &[u8; 48]) -> Party {
        let (mut x, replies) = (copy(w, j, self.rules), self.to(j, self.replies.len()));
        let (last, rest) = replies.split_last().unwrap();
        self.join(w, &mut x, j).unwrap();
        rest.iter().for_each(|reply| drop(x.step(reply).unwrap()));
        x.verdict(noise, last).unwrap();
        x.take(&self.shown).unwrap();
        x
    }

    /// A resumption of a cheater or a judge, which reads the run after the last of these replies.
    pub fn inside<T>(
        &self,
        w: &World,
        j: usize,
        replies: &[Vec<u8>],
        read: impl Fn(&mut Run, &Keys) -> T,
    ) -> T {
        let (mut x, (share, keys, _), mut out) = (copy(w, j, self.rules), w.parties[j].secrets(), None);
        self.join(w, &mut x, j).unwrap();
        let (last, rest) = replies.split_last().unwrap();
        rest.iter().for_each(|reply| drop(x.step(reply).unwrap()));
        let mut hook = |_: &Layout, run: &mut Run| out = Some(read(run, keys));
        drop(x.batch().unwrap().step_with(share, (keys, keys), last, &mut hook));
        out.unwrap()
    }

    /// The values that holder j sends at a place after these replies, less its pads with the cheaters.
    pub fn unpadded(
        &self,
        w: &World,
        (at, j): (Place, usize),
        (message, replies): (&[u8], &[Vec<u8>]),
        cheaters: Set,
        bits: usize,
    ) -> Vec<u64> {
        let (plan, part) = (&self.plan, &message[self.plan.sent_at(at, j)]);
        let (mut out, g) = (values(part, 8 * part.len() / bits, bits), self.view(replies, plan.round(at)));
        for l in members(cheaters & senders(plan, at, w.p.n)) {
            let draw = |s: &mut Stream, len| {
                let mut b = vec![0; len];
                s.squeeze(&mut b);
                b
            };
            wire::add_wide(&mut out, &pad(plan, (at, &g), (w.parties[l].secrets().1, j), draw), bits, j > l);
        }
        out
    }
}

/// A value opens from a panel as a sum of weighted points. The weighted points of the hit members sum to a multiple of
/// the value and multiples of the points of f cheaters. It gives the first factor and then one for each cheater. With no
/// cheater the hit members must fill the panel, and with no hit member the cheaters interpolate on their own points.
pub fn factors(p: &Profile, panel: Set, roles: Roles) -> (gr::Element, Vec<gr::Element>) {
    let (e, at, zero) = (p.small(), |j: usize| j as u8 + 1, gr::lift(0));
    let (hit, cheaters) = (members(roles.hit & panel), members(roles.cheaters));
    if hit.is_empty() {
        let own = |&c: &usize| gr::sub(&zero, &gr::lagrange(e, roles.cheaters, c, 0));
        return (gr::ONE, cheaters.iter().map(own).collect());
    }
    let sum = |of: &dyn Fn(usize) -> gr::Element| {
        let term = |&j: &usize| gr::mul(e, &gr::lagrange(e, panel, j, 0), &of(j));
        gr::sub(&zero, &hit.iter().map(term).fold(zero, |s, x| gr::sub(&s, &x)))
    };
    (
        sum(&|j| gr::phi(e, roles.cheaters, at(j), 0)),
        cheaters.iter().map(|&c| sum(&|j| toward(p, roles, c, j))).collect(),
    )
}

/// The weight of the point of cheater c in the point of holder j, among the points of the cheaters and the value.
pub fn toward(p: &Profile, roles: Roles, c: usize, j: usize) -> gr::Element {
    let (e, at) = (p.small(), |j: usize| j as u8 + 1);
    let scale = gr::mul(e, &gr::lift(at(j)), &gr::inverse(e, &gr::lift(at(c))));
    gr::mul(e, &gr::lagrange(e, roles.cheaters, c, at(j)), &scale)
}

/// The values of a wire modulo 2^bits in slot 0, from the points of these holders. Judges call this.
pub fn value(p: &Profile, points: &[(usize, Vec<u64>)], bits: usize) -> Vec<u64> {
    let (e, panel) = (p.small(), points.iter().fold(0, |s, x| s | 1 << x.0));
    let mut out = vec![0; points[0].1.len()];
    points.iter().for_each(|(j, x)| gr::add_scaled(e, &mut out, x, &gr::lagrange(e, panel, *j, 0), bits));
    out.truncate(out.len() / e.m);
    out.iter().map(|x| x & gr::mask(bits)).collect()
}
