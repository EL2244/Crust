//! Plays by copies in batches and in key generation, each beside a twin that lacks one rule of the sealed form. A copy is
//! a new process on the stored forms and the old bytes. The first f holders cheat.
mod common;
mod copies;

use common::{World, keys, listed};
use frazil::batch::{Layout, Lift};
use frazil::items::Order;
use frazil::key::{CAPS, GROUP_BYTES, Group, Share};
use frazil::keygen::{Host, Keygen};
use frazil::profile::{Form, Profile};
use frazil::sealed::Guards;
use frazil::view::Name;
use frazil::{Abort, Party, rule};
use harness::seed::{Seeds, fixed};
use mldsa::{Poly, Q, Set::MlDsa65, ring};
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long};
use seed_engine::lab::Lam;
use seed_engine::large::{self, P};
use seed_engine::name::Request;
use seed_engine::program::{Place, Plan, Public, Ring, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::rule::ROUND_VIEW;
use seed_engine::run::Run;
use seed_engine::sealed::{self, rule::TAGS};
use seed_engine::{Set, fq, gr, wire};

type Messages = Vec<Vec<u8>>;
/// A message with the view that its pads read.
type Sent = (Vec<u8>, Digest);

fn row(form: Form, (t, n, f): (usize, usize, usize), guards: Guards) -> Profile {
    Profile::row(form, t, n, f).unwrap().with_guards(guards)
}

/// Whether these coefficients of s_1 sign a new message under the stock verifiers.
fn forges(g: &Group, s: &[u32]) -> bool {
    let (s1, mut t, mut s2) = (s.as_chunks::<256>().0, [[0; 256]; 6], *g.t());
    g.matrix().times(s1, &mut t);
    (0..6).for_each(|i| ring::sub_assign(&mut s2[i], &t[i]));
    let (rho, key, tr) = (g.pk()[..32].try_into().unwrap(), [1; 32], *g.tr());
    let mut parts =
        mldsa::encode::SecretParts { rho, key, tr, s1: [[0; 256]; 7], s2: [[0; 256]; 8], t0: [[0; 256]; 8] };
    parts.s1[..5].copy_from_slice(s1);
    parts.s2[..6].copy_from_slice(&s2);
    (0..6).for_each(|i| parts.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t()[i]).1));
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    s1.iter().chain(&s2).flatten().all(|&x| ring::centre(x).abs() <= 4) && {
        mldsa::encode::sk_encode(MlDsa65, &parts, &mut sk);
        mldsa::sign(MlDsa65, &sk, b"", b"new", &[0; 32], &mut sig)
            && harness::stock::verifies(g.pk(), b"", b"new", &sig)
    }
}

/// A solution modulo q of rows whose last entry is the right side.
fn solve(mut m: Vec<Vec<u32>>) -> Option<Vec<u32>> {
    let n = m.first()?.len() - 1;
    for col in 0..n {
        let at = (col..m.len()).find(|&r| m[r][col] != 0)?;
        m.swap(col, at);
        let (top, rest) = m.split_at_mut(col + 1);
        let inverse = fq::inverse(top[col][col]);
        top[col][col..].iter_mut().for_each(|x| *x = ring::mul(*x, inverse));
        for line in rest.iter_mut().filter(|x| x[col] != 0) {
            let by = (Q - line[col]) as u64;
            let both = line[col..].iter_mut().zip(&top[col][col..]);
            both.for_each(|(x, y)| *x = ring::reduce(*x as u64 + by * *y as u64));
        }
    }
    let mut x = vec![0; n];
    for r in (0..n).rev() {
        x[r] = (r + 1..n).fold(m[r][n], |s, c| ring::sub(s, ring::mul(m[r][c], x[c])));
    }
    Some(x)
}

/// Values of any bytes.
fn values(b: &[u8], count: usize, bits: usize) -> Vec<u64> {
    let mut out = vec![0; count];
    wire::add_wide(&mut out, b, bits, true);
    out
}

fn put(reply: &mut [u8], plan: &Plan, (x, j): (Public, usize), v: &[u64], bits: usize) {
    let mut b = Vec::new();
    wire::put_wide(&mut b, v, bits);
    reply[plan.reply_at(plan.place_of_public(x), j)].copy_from_slice(&b);
}

/// The digest after the reply to round r.
fn chain(g: &Digest, r: usize, reply: &[u8]) -> Digest {
    if r == 0 { *g } else { hash::close(hash::chain(r, g).with(reply)).0 }
}

/// The messages of round r on the view g with tags cut off and streams taken off. A tag comes from a cheater's keys, or
/// from the message of its guard on this view. Zeros stand for all others.
fn open(
    plan: &Plan,
    (r, g): (usize, &Digest),
    on: &[(usize, &Vec<u8>)],
    cheats: &[Keys],
    rules: u64,
) -> Messages {
    let (guards, sealers) = (plan.guards(), plan.sealers(r.max(1)).0 * (r > 0) as Set);
    let to = |l: usize| members(sealers & !(1 << l) & (guards >> l & 1).wrapping_neg());
    let tag = |l: usize, j: usize| {
        let mut out = vec![0; 32];
        if let Some(k) = cheats.iter().find(|k| k.me == l || k.me == j) {
            let parts: [&[u8]; 3] = [&(r as u16).to_le_bytes(), g, &[l as u8, j as u8]];
            k.pair_stream(l + j - k.me, "seed-engine/seal-tag", &parts).squeeze(&mut out);
        } else if let Some((_, m)) = on.iter().find(|x| x.0 == l) {
            let at = m.len() - 32 * (to(l).len() - to(l).iter().position(|&x| x == j).unwrap());
            out.copy_from_slice(&m[at..at + 32]);
        }
        out
    };
    let one = |&(j, m): &(usize, &Vec<u8>)| {
        let mut out = m[..m.len() - 32 * to(j).len()].to_vec();
        if sealers >> j & 1 == 1 {
            let from = members(guards & !(1 << j) & ((rules & TAGS == 0) as Set).wrapping_neg());
            let tags: Vec<u8> = from.into_iter().flat_map(|l| tag(l, j)).collect();
            sealed::open(guards, r, g, j, &tags, &mut out);
        }
        out
    };
    on.iter().map(one).collect()
}

/// A request for a generated key, on which processes start.
struct Rig {
    w: World,
    rules: (u64, u64),
    /// The set that the callers admit.
    admitted: Set,
    layout: Layout,
    plan: Plan,
    /// The plan with no guards, for the coordinator's own sums.
    bare: Plan,
    request: Request,
}

impl Rig {
    fn new(p: Profile, order: Order, rules: (u64, u64)) -> Rig {
        let (stored, mut body) = (Profile::decode(&p.encode()).unwrap(), order.encode());
        let w = copies::generated(&stored);
        let admitted = if let Guards::Signers(signers) = p.guards { signers } else { 0 };
        body.extend(&admitted.to_le_bytes()[..4 * (admitted != 0) as usize]);
        let (g, (layout, plan)) = (w.parties[0].group(), Layout::new(&p, &w.terms, &order, rules.0).unwrap());
        let bare = Layout::new(&p.with_guards(Guards::None), &w.terms, &order, 0).unwrap().1;
        let request =
            Request { kid: g.kid, setup: g.setup, preparers: p.all(), outsiders: 0, body, salts: Vec::new() };
        let mut out = Rig { w, rules, admitted, layout, plan, bare, request };
        let salt = |j| out.process(j).salt(&[7; 64], &[]).unwrap().try_into().unwrap();
        out.request.salts = (0..p.n).map(salt).collect();
        out
    }

    fn process(&self, j: usize) -> Party {
        let (share, keys, _) = self.w.parties[j].secrets();
        let share = Share::decode(&share.encode()).unwrap();
        let mut out = Party::without(share, keys::again(keys), self.rules).unwrap();
        out.admit(&[self.admitted]);
        out
    }

    fn join(&self, x: &mut Party) -> Result<Vec<u8>, Abort> {
        x.salt(&[7; 64], &[])?;
        x.join(&self.request.encode())
    }

    fn start(&self, who: &[usize]) -> (Vec<Party>, Messages) {
        let mut all: Vec<_> = who.iter().map(|&j| self.process(j)).collect();
        let sent = all.iter_mut().map(|x| self.join(x).unwrap()).collect();
        (all, sent)
    }

    /// A step of holder j, with the view on which it sends. It also reads its points of a given wire once they stand.
    fn step(&self, x: &mut Party, j: usize, reply: &[u8], (w, points): (Wire, &mut Vec<u64>)) -> Sent {
        let ((share, keys, _), mut view) = (self.w.parties[j].secrets(), [0; 64]);
        let mut read = |_: &Layout, run: &mut Run| {
            view = if self.rules.1 & ROUND_VIEW == 0 { run.digest() } else { run.rid() };
            if run.done() == self.plan.ready(w) {
                *points = run.wide(w).to_vec();
            }
        };
        let out = x.batch().unwrap().step_with(share, (keys, keys), reply, &mut read).unwrap();
        (out, view)
    }

    /// The values that holder j sends at a place, less each pad under a pair key of these known holders.
    fn unpadded(&self, (at, j): (Place, usize), sent: &Sent, known: Set, bits: usize) -> Vec<u64> {
        let (plan, r, len) = (&self.plan, self.plan.round(at), self.plan.sent_at(at, j).len());
        let mut out = values(&sent.0[plan.sent_at(at, j)], 8 * len / bits, bits);
        let sends = |x: Place, l: usize| !plan.sent_at(x, l).is_empty();
        for l in (0..self.w.p.n).filter(|&l| l != j && sends(at, l) && (known >> j | known >> l) & 1 == 1) {
            let before = plan.places_in(r).into_iter().take_while(|&x| x != at).filter(|&x| sends(x, l));
            let mut pad = vec![0; before.map(|x| plan.sent_at(x, j).len()).sum::<usize>() + len];
            let keys = self.w.parties[if known >> j & 1 == 1 { j } else { l }].secrets().1;
            let parts: [&[u8]; 4] =
                [&keys.name, &[j.min(l) as u8, j.max(l) as u8], &(r as u16).to_le_bytes(), &sent.1];
            hash::prf(&keys.pair_key(j + l - keys.me), "seed-engine/pad", &parts).squeeze(&mut pad);
            wire::add_wide(&mut out, &pad[pad.len() - len..], bits, j > l);
        }
        out
    }

    fn round(&self, x: Public) -> usize {
        self.plan.round(self.plan.place_of_public(x))
    }

    /// The message at the point of holder l, from those of 2f + 1 others. One slot is filled, so they fix all bundles.
    fn complete(&self, r: usize, on: &[(usize, &Vec<u8>)], l: usize) -> Vec<u8> {
        let (e, rings, at) = (self.w.terms.small(), self.plan.ring_bundles(r), l as u8 + 1);
        let panel = on.iter().fold(0, |s, x| s | 1 << x.0);
        let weight = |j: usize| {
            (1..self.w.p.slots).fold(gr::lagrange(e, panel, j, at), |x, slot| {
                let gap = |y: u8| gr::sub(&gr::lift(y), &gr::lift(self.w.terms.slot(slot)));
                gr::mul(e, &x, &gr::mul(e, &gap(at), &gr::inverse(e, &gap(j as u8 + 1))))
            })
        };
        let mut from = on[0].1.len() - rings.iter().map(|x| wire::bytes(e.m * x.1, x.0)).sum::<usize>();
        let (mut out, each) = (vec![0; from], from / e.m);
        for (j, m) in on {
            let by = gr::columns(e, &weight(*j));
            for (c, d) in (0..e.m * e.m).map(|i| (i / e.m, i % e.m)).filter(|x| by[x.1][x.0] & 1 == 1) {
                (0..each).for_each(|i| out[c * each + i] ^= m[d * each + i]);
            }
        }
        for (bits, points) in rings {
            let (mut sum, len) = (vec![0; e.m * points], wire::bytes(e.m * points, bits));
            for (j, m) in on {
                let x = values(&m[from..from + len], e.m * points, bits);
                gr::add_scaled(e, &mut sum, &x, &weight(*j), bits);
            }
            sum.iter_mut().for_each(|x| *x &= gr::mask(bits));
            wire::put_wide(&mut out, &sum, bits);
            from += len;
        }
        out
    }

    /// The plain messages of all holders for a round, from the processes on one view.
    fn all(&self, (r, g): (usize, &Digest), who: &[usize], sent: &Messages, cheats: &[Keys]) -> Messages {
        let on: Vec<_> = who.iter().copied().zip(sent).collect();
        let plain = open(&self.plan, (r, g), &on, cheats, self.rules.1);
        let on: Vec<_> = who.iter().copied().zip(&plain).collect();
        let one = |l| match on.iter().find(|x| x.0 == l) {
            Some(x) => x.1.clone(),
            None => self.complete(r, &on[..2 * self.w.p.f + 1], l),
        };
        (0..self.w.p.n).map(one).collect()
    }

    /// Five false squares in the replies to round 1, which move place 0 of polynomial y by a multiple of 2 9^y.
    fn bend(&self, relay: &Relay, replies: &mut Messages) {
        let (square, bits) = (self.layout.nonces[0].lifts[0][0].square.unwrap(), self.w.p.ring(0));
        let mut v = relay.public_wide(square).to_vec();
        for y in 0..5 {
            let (root, c) = (even_root(v[256 * y], bits), 2 * 9u64.pow(y as u32));
            let other = root.wrapping_add(c).wrapping_mul(inverse(1u64.wrapping_sub(2 * c)));
            v[256 * y] = other.wrapping_mul(other.wrapping_add(1)) & gr::mask(bits);
        }
        (0..replies.len()).for_each(|j| put(&mut replies[j], &self.plan, (square, j), &v, bits));
    }

    /// Whether e_u on both views gives the key.
    fn key(&self, first: &Relay, second: &Relay) -> bool {
        let (shown, bits) = (self.layout.nonces[0].shown, self.w.p.ring(0));
        let gap = |i: usize| first.public_wide(shown)[i].wrapping_sub(second.public_wide(shown)[i]);
        let mut rest: Vec<i64> =
            (0..256).map(|i| ((gap(i) as i64) << (64 - bits) >> (64 - bits)) / 2).collect();
        let mut digits = Vec::new();
        for _ in 0..5 {
            let digit: Vec<i64> = rest.iter().map(|x| (x + 4).rem_euclid(9) - 4).collect();
            rest.iter_mut().zip(&digit).for_each(|(x, d)| *x = (*x - d) / 9);
            digits.extend((0..256).map(|i| if i == 0 { digit[0] } else { -digit[256 - i] }));
        }
        (0..32).any(|signs: i64| {
            let signed = |(i, x): (usize, &i64)| ring::reduce_signed(x * (1 - 2 * (signs >> (i / 256) & 1)));
            forges(self.w.parties[0].group(), &digits.iter().enumerate().map(signed).collect::<Vec<_>>())
        })
    }
}

fn even_root(y: u64, bits: usize) -> u64 {
    (1..bits).fold(0u64, |x, b| x | (x.wrapping_mul(x).wrapping_add(x) ^ y) & 1 << b)
}

fn inverse(a: u64) -> u64 {
    (0..6).fold(a, |x, _| x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x))))
}

const NONCE: Order = Order { attempts: 1, kits: 0, coins: 0, short: true, turn: 0 };

fn steps(all: &mut [Party], who: &[usize], replies: &Messages) -> Option<Messages> {
    all.iter_mut().zip(who).map(|(x, &j)| x.step(&replies[j]).ok()).collect()
}

/// One batch of one nonce on slots. Cheaters and copied holders run on the true view and on a false one, and the good
/// holders of astray on the false one alone.
fn split(p: Profile, copied: Set, astray: Set, rules: u64) -> Option<bool> {
    let (x, both) = (Rig::new(p, NONCE, (0, rules)), ((1 << p.f) - 1) | copied);
    let cheats: Vec<_> = (0..p.f).map(|j| keys::again(x.w.parties[j].secrets().1)).collect();
    let (who, rid) = ([members(p.all()), members(both)], x.request.name(&[]));
    let [(mut first, mut sent), (mut second, mut again)] = [x.start(&who[0]), x.start(&who[1])];
    let (mut relay, mut other) = (Relay::new(x.bare.clone(), &rid), Relay::new(x.bare.clone(), &rid));
    let (mut g, last) = ([rid; 2], x.round(x.layout.nonces[0].shown));
    let mut honest = Relay::new(x.plan.clone(), &rid);
    for r in 0..=last {
        let stay = members(p.all() & !(astray * (r > 1) as Set));
        let true_view = x.all((r, &g[0]), &stay, &stay.iter().map(|&j| sent[j].clone()).collect(), &cheats);
        let replies = relay.round(&true_view).ok()?;
        // With all holders on the true view, the play reads what an honest coordinator reads.
        assert!(astray != 0 || rules != 0 || honest.round(&sent).unwrap() == replies);
        if r == last {
            let there = members(both | astray);
            let mut next = again.into_iter();
            let one = |&j: &usize| if both >> j & 1 == 1 { next.next().unwrap() } else { sent[j].clone() };
            other.round(&x.all((r, &g[1]), &there, &there.iter().map(one).collect(), &cheats)).ok()?;
            return Some(x.key(&relay, &other));
        }
        let mut bent = other.round(&true_view).ok()?;
        if r == 1 {
            x.bend(&relay, &mut bent);
        }
        g = [chain(&g[0], r, &replies[0]), chain(&g[1], r, &bent[0])];
        let mixed = (0..p.n).map(|j| if astray >> j & 1 == 1 { &bent[j] } else { &replies[j] }.clone());
        (sent, again) = (steps(&mut first, &who[0], &mixed.collect())?, steps(&mut second, &who[1], &bent)?);
    }
    None
}

#[test]
fn on_slots_tags_keep_e_u_from_opening_twice() {
    for (form, f) in [(Form::Three, 1), (Form::Two, 1), (Form::Three, 2), (Form::Two, 2)] {
        let (cell, from) = ((2 * f + 1, 3 * f + 1, f), |a: usize, b: usize| -> Set { (1 << b) - (1 << a) });
        let (low, high) = (from(0, 2 * f + 1), from(2 * f + 1, 3 * f + 1));
        // One copy under all guards, a copied signer, a copied helper, all helpers, and all but one signer beside them.
        for (guards, copied, astray) in [
            (Guards::All, 1 << f, high),
            (Guards::Signers(low), 1 << f, high),
            (Guards::Signers(from(0, 2 * f + 2) & !(1 << f)), 1 << f, high),
            (Guards::Signers(low), high, 1 << f),
            (Guards::Signers(low), high | from(f, 2 * f), 0),
        ] {
            let p = row(form, cell, guards);
            assert_eq!(split(p, copied, astray, TAGS), Some(true), "{form:?} {f} {guards:?} {copied}");
            assert_eq!(split(p, copied, astray, 0), Some(false), "{form:?} {f} {guards:?} {copied}");
        }
        // With no good guard the tags open on both views, beside good helpers. So callers admit the sets.
        let p = row(form, cell, Guards::Signers(low));
        assert_eq!(split(p, from(f, 2 * f + 1), 0, 0), Some(true));
        let x = Rig { admitted: low << 1, ..Rig::new(p, NONCE, (0, 0)) };
        assert!((0..p.n).all(|j| x.join(&mut x.process(j)) == Err(Abort::Order)));
    }
}

#[test]
fn a_process_on_a_constant_source_joins_a_batch_once() {
    for (form, cell) in [(Form::Three, (3, 3, 1)), (Form::Two, (3, 4, 1)), (Form::Three, (5, 5, 2))] {
        let x = Rig::new(row(form, cell, Guards::All), NONCE, (0, 0));
        let (who, last) = (members(x.w.p.all()), x.round(x.layout.nonces[0].shown));
        for mut party in x.start(&who).0 {
            party.abandon();
            assert_eq!(x.join(&mut party), Err(Abort::Order));
        }
        let x = Rig::new(row(form, cell, Guards::None), NONCE, (0, 0));
        let ((mut all, mut sent), rid) = (x.start(&who), x.request.name(&[]));
        let (mut relay, mut other) = (Relay::new(x.plan.clone(), &rid), Relay::new(x.plan.clone(), &rid));
        let mut bent = Vec::new();
        for r in 0..last {
            bent.push(other.round(&sent).unwrap());
            let replies = relay.round(&sent).unwrap();
            if r == 1 {
                x.bend(&relay, &mut bent[1]);
            }
            sent = steps(&mut all, &who, &replies).unwrap();
        }
        relay.round(&sent).unwrap();
        all.iter_mut().for_each(Party::abandon);
        // The plain form refuses the bytes of its newest salt, and takes them after other bytes.
        for party in &mut all {
            assert_eq!(x.join(party), Err(Abort::Used));
            party.salt(&[8; 64], &[]).unwrap();
            x.join(party).unwrap();
        }
        bent.iter().for_each(|replies| sent = steps(&mut all, &who, replies).unwrap());
        other.round(&sent).unwrap();
        assert!(x.key(&relay, &other));
    }
}

/// One slot. The first holders, as many as hit, run twice more, on false squares of o and on flipped bits of the low coin.
/// The changes of their messages and of the points of the cheaters give e_o on these views, unless pads between a copy
/// and a good sender have changed too. The play takes off the pads of the cheaters and of the holders that are read. It
/// counts the kits whose mask shows modulo P / 4.
fn masks(cell: (usize, usize, usize), (hit, read): (usize, Set), rules: (u64, u64)) -> usize {
    let (p, count, all) = (row(Form::Three, cell, Guards::All), 64, (1u64 << 22) - 1);
    let x = Rig::new(p, Order { attempts: 0, kits: count, coins: 0, short: true, turn: 0 }, rules);
    let (plan, l, who) = (&x.plan, &x.layout.kits[0], members(p.all()));
    let ((mut parties, mut now), mut relay) = (x.start(&who), Relay::new(plan.clone(), &x.request.name(&[])));
    let (mut sent, mut replies) = (Vec::new(), Vec::new());
    while !relay.ended() {
        replies.push(relay.round(&now).unwrap());
        let (end, to) = (relay.ended(), replies.last().unwrap());
        let next =
            |j: usize| if end { parties[j].verdict(&[0; 48], &to[j]) } else { parties[j].step(&to[j]) };
        sent.push(core::mem::replace(&mut now, (0..p.n).map(next).map(Result::unwrap).collect()));
    }
    let (last, lows, place) = (x.round(l.shown), l.low.len(), plan.place_of_public(l.shown));
    let roots = |x: &Lift, bits| match x.square {
        Some(s) => relay.public_wide(s).iter().map(|&y| even_root(y, bits)).collect(),
        None => vec![0; count],
    };
    let (high, low): (Vec<_>, _) =
        ((0..22).map(|i| roots(&l.circle[i], 22 - i)).collect(), roots(&l.low[0], 22));
    let bend = |x: u64, step: u64, bits: usize| (x + step).wrapping_mul(x + step + 1) & gr::mask(bits);
    let bent = |v: &[u64], step, bits| v.iter().map(|&x| bend(x, step, bits)).collect::<Vec<_>>();
    let (mut again, mut points) = ([vec![0u64; count], vec![0u64; count]], vec![vec![Vec::new(); hit]; 3]);
    // The third mode is the true view, on which the cheaters read their points.
    let mut true_view = [0; 64];
    for (mode, j) in (0..2 * hit + p.f).rev().map(|i| (i / hit, i % hit)) {
        let (mut out, mut party) = ((Vec::new(), [0; 64]), x.start(&[j]).0.remove(0));
        for r in 0..last {
            let mut y = replies[r][j].clone();
            for i in 0..21 * (r == 1 && mode == 0) as usize {
                put(&mut y, plan, (l.circle[i].square.unwrap(), j), &bent(&high[i], 2, 22 - i), 22 - i);
            }
            if r == 1 && mode == 1 {
                put(&mut y, plan, (l.low[0].square.unwrap(), j), &bent(&low, 1 << 16, 22), 22);
            }
            for kept in l.low[1..].iter().map(|x| x.kept.unwrap()).filter(|&k| mode == 1 && x.round(k) == r) {
                y[plan.reply_at(plan.place_of_public(kept), j)].iter_mut().for_each(|b| *b ^= 255);
            }
            out = x.step(&mut party, j, &y, (l.covered, &mut points[mode][j]));
        }
        if mode == 2 {
            true_view = out.1;
        } else if !plan.sent_at(place, j).is_empty() {
            let [new, old] = [out, (sent[last][j].clone(), true_view)]
                .map(|y| x.unpadded((place, j), &y, p.arc(0, p.f) | read, 22));
            (0..count)
                .for_each(|i| again[mode][i] = again[mode][i].wrapping_add(new[i].wrapping_sub(old[i])));
        }
    }
    // The change at a copy follows from the change of the value and those at the f cheaters.
    let (e, cheaters, at) = (x.w.terms.small(), p.arc(0, p.f), |j: usize| j as u8 + 1);
    let panel = who.iter().filter(|&&j| !plan.sent_at(place, j).is_empty()).fold(0, |s, j| s | 1 << j);
    let weight = |j: usize| gr::lagrange(e, panel, j, 0);
    let of_value = |j: usize| gr::mul(e, &weight(j), &gr::phi(e, cheaters, at(j), 0))[0];
    let copies = members(p.arc(0, hit) & panel & !cheaters);
    let unit = copies.iter().map(|&j| of_value(j)).fold(0, u64::wrapping_add);
    assert_eq!(unit & 1, 1);
    for (mode, c) in (0..2 * p.f).map(|i| (i / p.f, i % p.f)) {
        let change: Vec<_> =
            points[mode][c].iter().zip(&points[2][c]).map(|(a, b)| a.wrapping_sub(*b)).collect();
        let scale = |j: usize| gr::mul(e, &gr::lift(at(j)), &gr::inverse(e, &gr::lift(at(c))));
        let by =
            |j: usize| gr::mul(e, &weight(j), &gr::mul(e, &gr::lagrange(e, cheaters, c, at(j)), &scale(j)));
        for known in [c].iter().chain(&copies).map(|&j| gr::first(e, &change, &by(j))) {
            again[mode].iter_mut().zip(known).for_each(|(s, k)| *s = s.wrapping_sub(k));
        }
    }
    for (s, first) in again.iter_mut().flat_map(|v| v.iter_mut().zip(relay.public_wide(l.shown))) {
        *s = s.wrapping_mul(inverse(unit)).wrapping_add(*first);
    }
    let lift = |x: u64, step: u64, bits: usize, beta: u64| {
        let (other, rho) = (even_root(bend(x, step, bits), bits), if beta == 0 { x } else { !x });
        rho.wrapping_sub(other).wrapping_mul(inverse((2 * other + 1).wrapping_neg())).wrapping_sub(beta)
    };
    let shows = |&y: &usize| {
        let (first, of) = (relay.public_wide(l.shown)[y], |i: usize, b| lift(high[i][y], 2, 22 - i, b) << i);
        let (mut rest, mut o) =
            ((0..21).fold(again[0][y].wrapping_sub(first), |s, i| s.wrapping_sub(of(i, 0))), 0);
        for i in 0..20 {
            if rest >> (i + 2) & 1 == 1 {
                (rest, o) = (rest.wrapping_sub(of(i, 1).wrapping_sub(of(i, 0))), o + (1u64 << i));
            }
        }
        let coin = (0..2).fold(u64::MAX, |old, beta| {
            let d = first.wrapping_sub(again[1][y]).wrapping_sub(lift(low[y], 1 << 16, 22, beta));
            let twice = ((1u64 << lows) - 2).wrapping_sub(d) & all;
            if twice < 1 << (lows + 1) && twice & 3 == 0 { twice / 2 + beta } else { old }
        });
        let guess = (((o.wrapping_sub(coin) & gr::mask(20)) as u128 * P as u128) >> 22) as i64;
        let (name, panel) = (Name { batch: relay.digest(), index: y }, p.arc(0, p.f + 1));
        let term = |j: usize| large::mul(parties[j].kit(&name).unwrap().1.mask, large::lagrange(panel, j));
        let gap = ((0..=p.f).map(term).fold(0, large::add) as i64 - guess).rem_euclid(P as i64 / 4);
        gap.min(P as i64 / 4 - gap) < (P >> 18) as i64
    };
    (0..count).filter(shows).count()
}

#[test]
fn on_one_slot_all_guards_keep_the_masks_of_kits() {
    for cell in [(3, 3, 1), (5, 5, 2)] {
        let (n, f) = (cell.1, cell.2);
        assert_eq!(masks(cell, (f + 1, 0), (rule::GUARDS, 0)), 64);
        assert_eq!([masks(cell, (n - 1, 0), (0, 0)), masks(cell, (n, 0), (0, 0))], [0, 64]);
        // A good guard protects by its pads with the copies, which read the view.
        assert_eq!(masks(cell, (n - 1, 1 << (n - 1)), (0, 0)), 64);
        assert_eq!(masks(cell, (n - 1, 0), (0, ROUND_VIEW)), 64);
    }
}

/// An element of the check ring, cut to 16 bits. Lifted bits enter at the six lowest powers of two.
type Big = [u16; 256];

fn times(a: &Big, b: &Big) -> Big {
    let mut w = [0u16; 512];
    for i in (0..256).filter(|&i| a[i] != 0) {
        let row: &mut Big = w[i..].first_chunk_mut().unwrap();
        *row = plus(row, b, a[i] as i64);
    }
    for i in (256..512).rev() {
        [0, 2, 5, 10].iter().for_each(|s| w[i - 256 + s] = w[i - 256 + s].wrapping_sub(w[i]));
    }
    w[..256].try_into().unwrap()
}

/// a + k b.
fn plus(a: &Big, b: &Big, k: i64) -> Big {
    let mut out = *a;
    for i in 0..256 {
        out[i] = out[i].wrapping_add(b[i].wrapping_mul(k as u16));
    }
    out
}

/// a modulo 2.
fn low(a: &Big) -> K {
    K::decode(&a.chunks(8).map(|c| c.iter().rev().fold(0, |s, x| s << 1 | (x & 1) as u8)).collect::<Vec<_>>())
}

/// x a.
fn up(a: &Big) -> Big {
    let mut out = [0u16; 256];
    out[1..].copy_from_slice(&a[..255]);
    [0, 2, 5, 10].iter().for_each(|&s| out[s] = out[s].wrapping_sub(a[255]));
    out
}

/// The element with the bits of m as coefficients.
fn node(m: usize) -> Big {
    core::array::from_fn(|i| (i < 16 && m >> i & 1 == 1) as u16)
}

/// The product of the gaps between at and the nodes under b, but node i.
fn gaps(at: &Big, b: usize, i: usize) -> Big {
    (0..b).filter(|&m| m != i).fold(node(1), |x, m| times(&x, &plus(at, &node(m), -1)))
}

/// One over the gaps between each node under b and the others.
fn denominators(b: usize) -> Vec<Big> {
    let inverse = |a: Big| {
        let low = (0..255).map(|_| &a).fold(node(1), |y, a| times(&times(&y, a), &times(&y, a)));
        (0..4).fold(low, |y, _| times(&y, &plus(&plus(&[0; 256], &node(1), 2), &times(&a, &y), -1)))
    };
    (0..b).map(|i| inverse(gaps(&node(i), b, i))).collect()
}

/// The one solution modulo 2 of rows of bits whose bit n is the right side.
fn solve_bits(mut rows: Vec<Vec<u64>>, n: usize) -> Option<Vec<bool>> {
    let bit = |row: &Vec<u64>, c: usize| row[c / 64] >> (c % 64) & 1 == 1;
    for c in 0..n {
        let at = (c..rows.len()).find(|&r| bit(&rows[r], c))?;
        rows.swap(c, at);
        let pivot = rows[c].clone();
        for row in rows.iter_mut().enumerate().filter(|x| x.0 != c && bit(x.1, c)) {
            row.1[c / 64..].iter_mut().zip(&pivot[c / 64..]).for_each(|(x, y)| *x ^= y);
        }
    }
    rows[n..].iter().all(|row| !bit(row, n)).then(|| rows[..n].iter().map(|row| bit(row, n)).collect())
}

/// What Open sums on one view: the factors of the 61 groups of squares, of their lanes, of the places of the nonce and
/// of the mask, and the sum less all that is known so far.
#[derive(Clone)]
struct Opened {
    groups: Vec<Big>,
    lanes: Vec<Big>,
    places: Vec<Big>,
    mask: Big,
    rest: Big,
}

impl Opened {
    /// From the digest before the round of the weights and the replies from this round on.
    fn new(plan: &Plan, under: &[Vec<Big>], mut g: Digest, replies: &[Vec<u8>], rest: Big) -> Opened {
        let mut coins = |i: usize, skip: usize, count: usize| -> Vec<Big> {
            let mut stream;
            (g, stream) = hash::close(hash::chain(plan.weighed() + i, &g).with(&replies[i]));
            stream.squeeze(&mut vec![0; 32 * skip]);
            (0..count).map(|_| Lam::draw(&mut stream, 17).0.map(|x| x as u16)).collect()
        };
        let (weights, in_k) = (coins(0, plan.rows().0 / 256, 62), plan.levels(Ring::K).0.len());
        let mut near = Vec::new();
        for (i, all) in under.iter().enumerate() {
            let at = coins(i + 1, (i < in_k) as usize, 1)[0];
            near.push((0..all.len()).map(|m| times(&all[m], &gaps(&at, all.len(), m))).collect::<Vec<_>>());
        }
        // The first level leaves eight groups of 256 lanes and 353 whole entries.
        let (mut lengths, mut left) = (vec![2048 + 353usize], vec![node(1)]);
        near[1..].iter().for_each(|x| lengths.push(lengths.last().unwrap().div_ceil(x.len())));
        for i in (1..near.len()).rev() {
            left =
                (0..lengths[i - 1]).map(|k| times(&near[i][k / lengths[i]], &left[k % lengths[i]])).collect();
        }
        let star: Vec<_> = near[0].iter().map(|x| times(x, &weights[61])).collect();
        let (mut places, turn) = (Vec::new(), node(1 << 10 | 1 << 5 | 1 << 2));
        for l in 0..11 {
            let all: Vec<_> =
                (256 * l..256 * (l + 1)).map(|k| times(&star[k / 353], &left[2048 + k % 353])).collect();
            let mut sum = all.iter().fold([0; 256], |s, x| plus(&up(&s), x, -1));
            for x in &all {
                sum = plus(&up(&sum), &times(&turn, x), -1);
                places.push(sum);
            }
        }
        let groups = (0..61).map(|k| times(&near[0][k / 8], &weights[k])).collect();
        let mask = times(&near[0][7], &left[2048 + 2816 % 353]);
        let lanes = (0..2048).map(|k| (0..k % 256).fold(left[k], |x, _| up(&x))).collect();
        Opened { groups, lanes, places, mask, rest }
    }

    /// Takes values off the sum: one for each lane of a group of squares, and one for each of its places of the nonce.
    fn take(&mut self, (group, place): (usize, usize), values: &[(i64, i64)]) {
        let mut sum = [0; 256];
        for (a, x) in values.iter().enumerate() {
            sum = plus(&sum, &self.lanes[256 * (group % 8) + a], x.0);
            self.rest = plus(&self.rest, &self.places[place + a], -x.1);
        }
        self.rest = plus(&self.rest, &times(&self.groups[group], &sum), -1);
    }

    /// The factors modulo 2 of the bits in the lanes of a group.
    fn factors(&self, (group, place): (usize, usize)) -> impl Iterator<Item = K> {
        let (by, lanes) = (low(&self.groups[group]), &self.lanes[256 * (group % 8)..][..256]);
        lanes.iter().zip(&self.places[place..]).map(move |(x, y)| by.times(&low(x)).plus(&low(y)))
    }
}

/// One slot and a batch of one nonce. The first holders run 18 times more, each time on another false e_u. The changes
/// of their messages give Open on this view, unless pads between a copy and a good sender have changed too. For each
/// number of such holders, with the further holders whose pads are taken off, it tells whether the whole nonce shows.
fn nonce_shows<const N: usize>(
    cell: (usize, usize, usize),
    hits: [(usize, Set); N],
    rules: (u64, u64),
) -> [bool; N] {
    let p = row(Form::Three, cell, Guards::All);
    let x = Rig::new(p, NONCE, rules);
    let (plan, l, rid) = (&x.plan, &x.layout.nonces[0], x.request.name(&[]));
    let (_, blocks, open) = plan.levels(Ring::L(17));
    let (open, weighed, e) = (open.unwrap().1, plan.weighed(), x.w.terms.small());
    let ((mut parties, mut sent), mut relay) = (x.start(&members(p.all())), Relay::new(plan.clone(), &rid));
    // Only the replies to Join differ among the holders.
    let (mut joins, mut replies, mut points) = (Vec::new(), Vec::new(), vec![Vec::new(); p.n]);
    let mut true_view = rid;
    for _ in 0..plan.round(open) {
        let to = relay.round(&sent).unwrap();
        for j in 0..p.n {
            (sent[j], true_view) = x.step(&mut parties[j], j, &to[j], (l.x, &mut points[j]));
        }
        joins = if replies.is_empty() { to.clone() } else { joins };
        replies.push(to[0].clone());
    }
    let before = (1..weighed).fold(rid, |g, r| chain(&g, r, &replies[r]));
    let under: Vec<_> = blocks.iter().map(|&b| denominators(b)).collect();
    let panel = (0..p.n).filter(|&j| !plan.sent_at(open, j).is_empty()).fold(0, |s, j| s | 1 << j);
    let term = |y: &Sent, j, known| Lam(x.unpadded((open, j), y, known, 17).try_into().unwrap());
    let old = |j: usize, known| term(&(sent[j].clone(), true_view), j, known);
    let shown = members(panel).iter().fold(Lam::ZERO, |s, &j| s.plus(&old(j, 0), 17));
    // The copies take one weight, so their pads with each other cancel. Their sum holds the change of the value, times a
    // unit, and the changes at the f cheaters. With no copy the cheaters interpolate on their own points.
    let (cheaters, at, zero) = (p.arc(0, p.f), |j: usize| j as u8 + 1, gr::lift(0));
    let by = |hit, j: usize| {
        let less = |of: &dyn Fn(usize) -> gr::Element| {
            let term = |k| gr::mul(e, &gr::lagrange(e, panel, k, 0), &of(k));
            members(p.arc(0, hit) & panel & !cheaters).into_iter().fold(zero, |s, k| gr::sub(&s, &term(k)))
        };
        let unit = gr::sub(&zero, &less(&|k| gr::phi(e, cheaters, at(k), 0)));
        let scale = |k| gr::mul(e, &gr::lift(at(k)), &gr::inverse(e, &gr::lift(at(j))));
        let known = || less(&|k| gr::mul(e, &gr::lagrange(e, cheaters, j, at(k)), &scale(k)));
        let over = || gr::inverse(e, &gr::lagrange(e, panel, j, 0));
        let own = if j < p.f { gr::mul(e, &known(), &over()) } else { gr::ONE };
        let alone = || gr::mul(e, &gr::lagrange(e, cheaters, j, 0), &over());
        let weight = if hit > p.f { gr::mul(e, &own, &gr::inverse(e, &unit)) } else { alone() };
        Lam::embed(&Lam::powers(e, 17), &weight, 17)
    };
    let most = hits.iter().map(|x| x.0).max().unwrap();
    let view = |number: u8| {
        let (mut bent, mut sums) = (replies.clone(), [shown; N]);
        bent[weighed][plan.reply_at(plan.place_of_public(l.shown), 0).start] ^= number;
        for j in members(p.arc(0, most) & panel) {
            let (mut copy, mut out) = (x.start(&[j]).0.remove(0), (Vec::new(), rid));
            for reply in [&joins[j]].into_iter().chain(&bent[1..]) {
                out = x.step(&mut copy, j, reply, (l.x, &mut Vec::new()));
            }
            assert!(number > 0 || out.0 == sent[j]);
            for (sum, (hit, read)) in sums.iter_mut().zip(hits).filter(|x| j < x.1.0) {
                let change = term(&out, j, cheaters | read).minus(&old(j, cheaters | read), 17);
                *sum = sum.plus(&change.times(&by(hit, j), 17), 17);
            }
        }
        let opened = Opened::new(plan, &under, before, &bent[weighed..], [0; 256]);
        sums.map(|sum| Opened { rest: sum.0.map(|x| x as u16), ..opened.clone() })
    };
    let views: Vec<_> = std::thread::scope(|s| {
        let all: Vec<_> = (0..19).map(|number| s.spawn(move || view(number))).collect();
        all.into_iter().map(|x| x.join().unwrap()).collect()
    });
    let mut nonce = vec![0; e.m * 2816];
    (0..p.n).for_each(|j| gr::add_scaled(e, &mut nonce, &points[j], &gr::lagrange(e, p.all(), j, 0), 17));
    let same = |found: Vec<i64>| (0..2816).all(|i| (found[i] as u64 ^ nonce[i]) & gr::mask(17) == 0);
    let of = |i: usize| views.iter().map(|all| all[i].clone()).collect();
    core::array::from_fn(|i| places(&x, &relay, &replies, of(i)).is_some_and(same))
}

/// The places of the nonce, from the lowest power of two up. None if a power has no single solution.
fn places(x: &Rig, relay: &Relay, replies: &Messages, mut views: Vec<Opened>) -> Option<Vec<i64>> {
    let (plan, l) = (&x.plan, &x.layout.nonces[0]);
    // Each lift with its part, its first group, its power of two and the weight of its bit above this power.
    let of = |a: usize, i: usize| {
        let (power, weight) = if i < 4 + a { (a + i, 1) } else { (a, 1 - (16 << a)) };
        (&l.lifts[a][i], a, 25 * a + (5 + a) * i, power, weight)
    };
    let lifts: Vec<_> = (0..5).map(|i| of(0, i)).chain((0..6).map(|i| of(1, i))).collect();
    let mut found = vec![0i64; 2816];
    for at in 0..6 {
        // For each group the values of drawn number and place under the bit 0, and what the bit 1 adds.
        let (mut groups, mut known, mut added) = (Vec::new(), Vec::new(), Vec::new());
        for &(lift, a, first, _, weight) in lifts.iter().filter(|x| x.3 == at) {
            let place = lift.kept.map(|k| plan.place_of_public(k));
            let reply = place.map(|k| &replies[plan.round(k)][plan.reply_at(k, 0)]);
            for (y, &square) in relay.public_wide(lift.square.unwrap()).iter().enumerate() {
                let kept = reply.map_or(0, |bits| bits[y / 8] >> (y % 8) & 1) as i64;
                let root = even_root(square, 17 - at) as i64;
                known.push((root << at, (kept * weight) << at));
                added.push(((-1 - 2 * root) << at, (weight * (1 - 2 * kept)) << at));
            }
            groups.extend((0..5 + a).map(|g| (first + g, 1280 * a + 256 * g)));
        }
        let mut take = |views: &mut [Opened], values: &[(i64, i64)]| {
            for (&g, part) in groups.iter().zip(values.chunks(256)) {
                views.iter_mut().for_each(|v| v.take(g, part));
                part.iter().enumerate().for_each(|(a, x)| found[g.1 + a] += x.1);
            }
        };
        take(&mut views, &known);
        let (n, mut rows) = (known.len() + 256, Vec::new());
        for v in &views {
            let (mut bytes, masks) = (Vec::new(), core::iter::successors(Some(v.mask), |x| Some(up(x))));
            let all = groups.iter().flat_map(|&g| v.factors(g)).chain(masks.take(256).map(|x| low(&x)));
            all.chain([low(&v.rest.map(|x| x >> at))]).for_each(|x| x.encode(&mut bytes));
            let word = |i: usize, c: &[u8]| {
                c.chunks(32).rev().fold(0u64, |s, x| s << 1 | (x[i / 8] >> (i % 8) & 1) as u64)
            };
            rows.extend((0..256).map(|i| bytes.chunks(2048).map(|c| word(i, c)).collect()));
        }
        let bits = solve_bits(rows, n)?;
        added.iter_mut().zip(&bits).filter(|x| !x.1).for_each(|x| *x.0 = (0, 0));
        take(&mut views, &added);
        let digit: Big = core::array::from_fn(|a| bits[n - 256 + a] as u16);
        views.iter_mut().for_each(|v| v.rest = plus(&v.rest, &times(&digit, &v.mask), -1 << at));
    }
    Some(found)
}

/// One copy beside f cheaters reads the nonce on the plain panel, and on pads that read no view. Under all rules one good
/// guard protects it, by its pads with the copies.
fn guards_keep_the_nonce(cell: (usize, usize, usize)) {
    let (n, f) = (cell.1, cell.2);
    assert_eq!(nonce_shows(cell, [(f, 0), (f + 1, 0)], (rule::GUARDS, 0)), [false, true]);
    assert_eq!(nonce_shows(cell, [(f, 0), (f + 1, 0)], (0, ROUND_VIEW)), [false, true]);
    let hits = [(n - 1, 0), (n - 1, 1 << (n - 1)), (n, 0)];
    assert_eq!(nonce_shows(cell, hits, (0, 0)), [false, true, true]);
}

#[test]
fn on_one_slot_all_guards_keep_open_from_showing_the_nonce() {
    guards_keep_the_nonce((3, 3, 1));
}

#[test]
#[ignore = "over a minute of processor time"]
fn among_five_all_guards_keep_open_from_showing_the_nonce() {
    guards_keep_the_nonce((5, 5, 2));
}

/// Row i of A as a matrix over the integers modulo q.
fn rows_of(rho: &[u8; 32]) -> impl Fn(usize) -> Vec<u32> + use<> {
    let a = mldsa::sample::expand_a(MlDsa65, rho);
    let column = |l: usize| {
        let (mut e, mut t) = ([[0; 256]; 5], [[0; 256]; 6]);
        e[l][0] = 1;
        a.times(&e, &mut t);
        t
    };
    let all: [[Poly; 6]; 5] = core::array::from_fn(column);
    move |i| {
        let entry = |v: &Poly, x, r| if x <= r { v[r - x] } else { ring::sub(0, v[256 + r - x]) };
        (0..1280).map(|c| entry(&all[c / 256][i / 256], c % 256, i % 256)).collect()
    }
}

/// For each of the three values that a trit may have, this value and its change if the cube is eight times as large.
fn changes(cube: u64) -> Vec<(i64, u64)> {
    let (third, w, scale) =
        (112_470_112_651_307, large::power(31, (P - 1) / 3), large::inverse(142_677_775_827_555));
    let (c, moved) = (large::power(cube, third), large::power(large::mul(cube, 8), third));
    let one = |root: u64| {
        let trit = |by| {
            let u = large::mul(large::mul(c, root), large::inverse(by));
            large::mul(large::sub(u, large::mul(u, u)), scale)
        };
        ((large::add(trit(c), 1)) as i64 - 1, large::sub(trit(moved), trit(c)))
    };
    [1, w, large::mul(w, w)].map(one).to_vec()
}

fn begin(p: &Profile, keys: &mut Keys, run: u64, rules: u64) -> (Keygen, Vec<u8>) {
    let (bytes, kems) = (fixed("keygen", run), keys::kems(p.n, Seeds::Fixed("copies")));
    let started =
        if p.sealed() { Keygen::sealed(p, keys, &kems, &bytes) } else { Keygen::new(p, keys, &kems, &bytes) };
    let (mut party, salt) = started.unwrap();
    party.leave_out(rules, CAPS);
    (party, salt)
}

/// A recorded key generation. The holders of who run again, first on false cubes and each time on a false rho, as copies
/// or, if same is set, as the old processes.
fn replays(p: Profile, who: Set, times: u64, rules: u64, same: bool) -> Result<bool, Abort> {
    let mut keys = listed(&p, Long::Aes, Seeds::Fixed("copies")).0;
    let record = |run| {
        keys = keys.iter().map(keys::again).collect();
        let (mut host, mut replies) = (Host::new(&p, &keys[0].terms, &keys[0].name).unwrap(), Vec::new());
        let (mut all, mut sent): (Vec<_>, Messages) =
            keys.iter_mut().map(|k| begin(&p, k, run, rules)).unzip();
        while !all[0].waits_for_verdict() {
            replies.push(host.round(&sent).unwrap());
            if rules & TAGS != 0 {
                host.relay().without_tags();
            }
            let next = (0..p.n).map(|j| all[j].step(&keys[j], &replies.last().unwrap()[j]).ok());
            sent = next.collect::<Option<_>>()?;
        }
        host.round(&sent).unwrap();
        Some((host, replies, run))
    };
    let (host, replies, run) = (0..8).find_map(record).unwrap();
    let ((plan, l), g, who) = (host.layout(), host.group().unwrap(), members(who));
    let cheats: Vec<_> = who[..p.f * !same as usize].iter().map(|&j| keys::again(&keys[j])).collect();
    let shown =
        |x, r: usize, count| values(&replies[r + 1][0][plan.reply_at(plan.place_of_public(x), 0)], count, 49);
    let cubes: Vec<u64> = l.trits.iter().flat_map(|x| shown(x.2, 2, plan.count(x.0))).collect();
    let (a, mut m, rid) =
        (rows_of(g.pk()[..32].try_into().unwrap()), Vec::new(), Request::decode(&replies[0][0])?.name(&[]));
    for again in 0..times {
        let (rho, mut sent, mut views) = (fixed::<32>("rho", again), vec![Vec::new(); 16], vec![rid; 16]);
        for &j in &who {
            let mut party = if same {
                begin(&p, &mut keys[j], run, rules)
            } else {
                begin(&p, &mut keys::again(&keys[j]), run, rules)
            }
            .0;
            for r in 0..16 {
                let mut reply = replies[r][j].clone();
                for x in l.trits.iter().filter(|_| r == 3 && again == 0) {
                    let v: Vec<_> =
                        shown(x.2, 2, plan.count(x.0)).iter().map(|&y| large::mul(y, 8)).collect();
                    put(&mut reply, plan, (x.2, j), &v, 49);
                }
                if r == 15 {
                    reply[plan.reply_at(plan.place_of_public(l.rho), j)].copy_from_slice(&rho);
                }
                sent[r].push(party.step(&keys[j], &reply)?);
                views[r] = chain(&views[r.max(1) - 1], r.max(1) - 1, &reply);
            }
        }
        let sum = |r: usize, x, count, bits, modulus| {
            let on: Vec<_> = who.iter().copied().zip(&sent[r]).collect();
            let (plain, mut out) = (open(plan, (r, &views[r]), &on, &cheats, rules), vec![0; count]);
            for (&j, b) in who.iter().zip(&plain) {
                let at = plan.sent_at(plan.place_of_public(x), j);
                let terms = if at.is_empty() { Vec::new() } else { values(&b[at], count, bits) };
                out.iter_mut().zip(terms).for_each(|(s, v)| *s = (*s + v) % modulus);
            }
            out
        };
        let (other, t) = (rows_of(&rho), g.t().as_flattened());
        for k in (0..p.n).filter(|&k| members(p.arc(k, p.f + 1)).iter().all(|j| who.contains(j))) {
            let (count, first) = (plan.count(l.moved[k].0) * (again == 0) as usize, 2816 * k / p.n);
            let (now, before) = (sum(3, l.moved[k].1, count, 49, P), shown(l.moved[k].1, 3, count));
            for (i, c) in (first..first + count).enumerate() {
                let (x, y, gap) =
                    (changes(cubes[c]), changes(cubes[2816 + c]), large::sub(now[i], before[i]));
                let fits = |i: &usize| large::add(large::mul(3, x[i / 3].1), y[i % 3].1) == gap;
                if let Some(i) = (0..9).find(fits) {
                    let s = ring::reduce_signed(3 * x[i / 3].0 + y[i % 3].0);
                    let unit = || (0..1280).map(|at| (at == c) as u32).chain([s]).collect();
                    m.push(if c < 1280 {
                        unit()
                    } else {
                        [a(c - 1280), vec![ring::sub(t[c - 1280], s)]].concat()
                    });
                }
            }
            let (first, now) = (1536 * k / p.n, sum(15, l.t[k].1, plan.count(l.t[k].0), 23, Q as u64));
            for (i, v) in (first..).zip(now) {
                let gaps = other(i).into_iter().zip(a(i)).map(|(x, y)| ring::sub(x, y));
                m.push(gaps.chain([ring::sub(v as u32, t[i])]).collect());
            }
        }
    }
    m.truncate(1536);
    Ok(solve(m).is_some_and(|s| forges(&g, &s)))
}

#[test]
fn tags_keep_replays_of_key_generation_shut() {
    for (cell, times) in [((3, 3, 1), 1), ((3, 4, 1), 2), ((5, 5, 2), 3)] {
        let p = row(Form::Three, cell, Guards::All);
        let who = p.arc(0, p.f + 1);
        assert_eq!(replays(p, who, times, TAGS, false), Ok(true));
        assert_eq!(replays(p, who, 5, 0, false), Ok(false));
        assert_eq!(replays(p, p.arc(0, p.n - 1), 5, 0, false), Ok(false));
        // With no good guard the tags open.
        assert_eq!(replays(p, p.all(), 1, 0, false), Ok(true));
    }
}

#[test]
fn a_process_on_a_constant_source_joins_a_key_generation_once() {
    for cell in [(3, 3, 1), (3, 4, 1)] {
        let [plain, sealed] = [Guards::None, Guards::All].map(|guards| row(Form::Three, cell, guards));
        assert_eq!(replays(plain, plain.all(), 1, 0, true), Ok(true));
        assert_eq!(replays(sealed, plain.all(), 1, 0, true), Err(Abort::Order));
    }
}

/// The same share on other keys, as a writer of the store binds it.
fn bound_to(share: &Share, keys: &Keys) -> Share {
    let (mut b, at) = (share.encode(), GROUP_BYTES + 33);
    let stored = if keys.sealed() { keys.digest().to_vec() } else { keys.encode().to_vec() };
    let digest = hash::digest("frazil/keys", &[&b[..at], &b[at + 64..], &stored]);
    b[at..at + 64].copy_from_slice(&digest);
    Share::decode(&b).unwrap()
}

/// The last holder has two stores under one name, and its share on each.
#[test]
fn a_salt_names_its_store() {
    for guards in [Guards::None, Guards::All] {
        let x = Rig::new(row(Form::Three, (3, 3, 1), guards), NONCE, (0, 0));
        let (p, (share, store, _)) = (x.w.p, x.w.parties[2].secrets());
        let mut own = listed(&p, Long::Aes, x.w.seeds).0.remove(2);
        let salt = begin(&p, &mut keys::second_store(&own), 0, 0).1;
        assert_eq!(begin(&p, &mut own, 0, 0).1 == salt, !p.sealed());
        let store = keys::second_store(store);
        let mut other = Party::new(bound_to(share, &store), store).unwrap();
        let ((mut all, sent), joined) = (x.start(&[0, 1, 2]), x.join(&mut other));
        assert_eq!(joined, if p.sealed() { Err(Abort::Order) } else { Ok(sent[2].clone()) });
        let replies = Relay::new(x.plan.clone(), &x.request.name(&[])).round(&sent).unwrap();
        let (first, second) = (all[2].step(&replies[2]).unwrap(), other.step(&replies[2]));
        assert!(second.is_ok_and(|m| m != first) != p.sealed());
    }
}
