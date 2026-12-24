//! Witnesses of the merger (re, id 12) and the link (rl, id 11), in the numbering of RecursiveNode/HeadGates.lean and
//! LayoutGlue.lean.
use crate::statement::*;
use crate::Setting;
use key_proof::{joint, signer, verify};
use ledger::chain::Anchor;
use ledger::keys::Policy;
use ledger::net::{tag, C, SEAT_BITS};
use ledger::witness::{self as wt, Book, Kid, Vars, Witness};
use ledger::{bundle::Plan, num2, W, Z};

pub const MERGER: usize = 12;
pub const LINK_ID: usize = 11;
pub const MERGER_SLOTS: usize = 10;
pub const LINK_SLOTS: usize = 4;
pub const LEAVES: usize = 32;

impl Setting {
    /// The public key proof that fills idle slots: all inputs are zero.
    pub fn filler(&self) -> KeyProof {
        let x = signer::Input { alpha: Z, omega: Z, f: Z, code: Z, noise: Z };
        let (u, bytes) = signer::sign(&self.fmt, &Z, &signer::Account { shared: false, alg: 0, label: Z }, &x).unwrap();
        KeyProof { f: Z, u, bytes }
    }

    /// Chk on the slots, and the chain over those that are listed.
    fn slots(&self, book: &mut Book, wit: &mut Witness, slots: &[(bool, &KeyProof)]) -> Option<W> {
        let parsed: Vec<_> = slots.iter().map(|s| verify::parse(&self.fmt, &s.1.f, &s.1.u, &s.1.bytes)).collect::<Option<_>>()?;
        wit.sigs.push(joint::assignment(&parsed, &joint::advice(&self.fmt, &parsed)?));
        let (mut v, mut y) = (Vars::default(), Z);
        for (i, (listed, k)) in slots.iter().enumerate() {
            v.w(1 + 2 * i, k.f);
            v.w(2 + 2 * i, k.u);
            v.b(1 + 2 * i, *listed);
            y = if *listed { book.ls(&self.net, y, self.pi(&k.f, &k.u)) } else { y };
        }
        wit.parts.push(("list".into(), v));
        Some(y)
    }

    /// The merger on up to ten key proofs. Its anchor is 0.
    pub fn merger(&self, book: &mut Book, listed: &[&KeyProof], filler: &KeyProof) -> Option<(Witness, W)> {
        let slots: Vec<_> = (0..MERGER_SLOTS).map(|i| listed.get(i).map_or((false, filler), |k| (true, *k))).collect();
        let mut wit = Witness::new(MERGER, Z, vec![]);
        let y = self.slots(book, &mut wit, &slots)?;
        wit.out = self.net.item(&y, &Z);
        Some((wit, y))
    }
}

/// How a link starts.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Start {
    Fresh,
    /// from the tally (approvals still needed, seats counted)
    Resume(u64, u64),
    Done,
}

/// The opening of a group word.
#[derive(Clone, Copy, Default)]
pub struct Opening {
    pub zeta: W,
    pub rest: W,
    pub blinds: [W; C],
}
impl Opening {
    pub fn new(s: &Setting, plan: &Plan, j: usize) -> Opening {
        let g = &plan.groups[j];
        Opening { zeta: g.zeta, rest: g.link.rest(&s.net), blinds: std::array::from_fn(|i| g.pos[i].beta) }
    }
}

/// The link's inputs beside its object.
#[derive(Clone)]
pub struct Link<'a> {
    pub policy: &'a Policy,
    pub f: W,
    pub u: W,
    pub c: u64,
    pub start: Start,
    /// seat, blinder and key proof
    pub inlined: Vec<(usize, W, &'a KeyProof)>,
    /// seat and blinder of u
    pub linked: Option<(usize, W)>,
    /// the leaves of the second pick, each with the group whose link word joins it
    pub leaves: Vec<(W, Option<Opening>)>,
    /// the first link word replaces its leaf
    pub replace: bool,
    /// pair the output with the tally or fin
    pub keep: bool,
}

/// Offsets of the link's variables.
pub struct At;
impl At {
    pub const PICK: usize = 21;
    pub const HEAD: usize = 55;
    pub const fn seat(i: usize) -> usize {
        At::HEAD + 5 + (1 << SEAT_BITS) + (3 + SEAT_BITS) * i
    }
    pub const fn leaf(i: usize) -> usize {
        At::seat(LINK_SLOTS + 1) + (3 + C) * i
    }
}

impl Link<'_> {
    /// The state after the step: where the next link starts, and the word that says so.
    pub fn next(&self, s: &Setting) -> (Start, W) {
        let (need, seats) = if let Start::Resume(n, j) = self.start { (n, j) } else { (self.policy.t.max(1), 0) };
        let need = need.wrapping_sub(self.inlined.len() as u64);
        let seats = self.inlined.iter().fold(seats, |j, x| j | 1 << x.0);
        let account = self.policy.avk(&s.net);
        if self.start == Start::Done || need == self.linked.is_some() as u64 {
            (Start::Done, s.fin(&account, &s.v(&self.u, &self.f, self.c)))
        } else {
            (Start::Resume(need, seats), s.ok(need, seats, &account, &self.f))
        }
    }

    /// The witness and the output's tree word. None if a pick is deeper than five joins. Nothing else is tested here.
    pub fn witness(&self, s: &Setting, book: &mut Book, a: &Anchor, k: &Kid, filler: &KeyProof) -> Option<(Witness, W)> {
        let (net, p, h) = (&s.net, self.policy, At::HEAD);
        assert!(net.lg_e + 9 == At::PICK && self.inlined.len() <= LINK_SLOTS && (1..=LEAVES).contains(&self.leaves.len()));
        let (mut wit, mut v) = (Witness::new(LINK_ID, Z, vec![]), Vars::default());
        wt::anchor(&mut v, a);
        wt::kid(&mut v, 5, k);
        let (account, word_v) = (p.avk(net), s.v(&self.u, &self.f, self.c));
        let first = match self.start {
            Start::Fresh => k.y,
            Start::Resume(n, j) => s.ok(n, j, &account, &self.f),
            Start::Done => s.fin(&account, &word_v),
        };
        let second = book.join(net, &self.leaves.iter().map(|l| l.0).collect::<Vec<_>>());
        let find = book.picks(k.y, 5);
        wt::slot(&mut v, At::PICK, first, false, &find(&first)?);
        wt::slot(&mut v, At::PICK + 17, second, false, &find(&second)?);

        // an idle slot holds the filler
        let slots: Vec<_> = (0..LINK_SLOTS).map(|i| self.inlined.get(i).map_or((false, filler), |x| (true, x.2))).collect();
        let listed = s.slots(book, &mut wit, &slots)?;
        let (next, state) = self.next(s);
        for (i, x) in [self.f, p.root(net), p.hv, listed, self.u].into_iter().enumerate() {
            v.w(h + i, x);
        }
        if let Start::Resume(n, j) = self.start {
            v.b(h, true);
            v.n(h, n);
            v.n(h + 1, j);
            (0..1 << SEAT_BITS).for_each(|i| v.b(h + 5 + i, j >> i & 1 == 1));
        }
        v.n(h + 2, p.t);
        v.n(h + 3, self.c);
        v.b(h + 1, self.keep);
        v.b(h + 2, self.start == Start::Done);
        v.b(h + 3, self.start != Start::Done && next == Start::Done);
        let seats = self.inlined.iter().map(|x| (x.0, x.1)).enumerate().chain(self.linked.map(|x| (LINK_SLOTS, x)));
        for (i, (seat, alpha)) in seats {
            let (o, keys) = (At::seat(i), p.seats[seat]);
            v.b(o, true);
            v.w(o, keys.1);
            v.w(o + 1, alpha);
            v.w(o + 2, keys.0);
            v.path(o + 3, &p.path(net, seat));
        }

        v.b(0, self.replace);
        let mut out = vec![];
        for (i, (leaf, group)) in self.leaves.iter().enumerate() {
            let o = At::leaf(i);
            v.w(o, *leaf);
            out.push(*leaf);
            if let Some(g) = group {
                v.b(o, true);
                v.w(o + 1, g.zeta);
                v.w(o + 2, g.rest);
                g.blinds.iter().enumerate().for_each(|(j, b)| v.w(o + 3 + j, *b));
                let keys = g.blinds.iter().map(|b| net.h2(tag::OW, &account, b));
                let rk =
                    net.h(tag::RK, &[net.h2(tag::RANGE, &g.zeta, &num2(0, self.c))].into_iter().chain(keys).collect::<Vec<_>>());
                let l = net.h2(LINK, &net.h2(tag::CELL, &rk, &g.rest), &word_v);
                out[i] = if i == 0 && self.replace { l } else { book.sn(net, *leaf, l) };
            }
        }
        wt::join_bits(LEAVES, self.leaves.len()).into_iter().enumerate().for_each(|(i, b)| v.b(At::leaf(i) + 1, b));
        let tree = book.join(net, &out);
        let y = if self.keep { book.sn(net, state, tree) } else { tree };
        wit.out = net.item(&y, &a.word);
        wit.parts.push(("app".into(), v));
        Some((wit, y))
    }
}
