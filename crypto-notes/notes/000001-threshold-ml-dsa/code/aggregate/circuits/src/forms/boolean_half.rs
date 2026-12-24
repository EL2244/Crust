//! The Boolean half of the inner verifier (aggregate-inner-proof.md, sections 4, 8 and 9), generic over the
//! context: in a circuit it records rows, and on native values it checks a proof.
//!
//! Session::start reads the start of the transcript: the statement, the digest words, the salt, the cap of O1
//! and O1's sample. The ring check, the arithmetic table and the link then run on the session's transcript
//! (forms::inner) and push their links. The rounds after them are those of section 8 (the links' absorption,
//! the zerocheck, the linear check and the closing rounds) and the opening of section 9, and they return the
//! claims that section 10 lists on the slot table and on the message table.

mod closing;
pub mod opening;
pub(crate) mod row_weights;
mod skip;
pub use closing::MessageClaim;
pub use closing::TableClaim;
pub(crate) use closing::close_bits;
pub(crate) use closing::msg_at;
pub(crate) use closing::signer_selector;
pub(crate) use skip::lagrange_from;
use skip::skip_eval;
use skip::what_at;

use crate::boolean::opening::Claim;
use crate::boolean::opening::GroupClaims;
use crate::boolean::opening::Weights;
use crate::boolean::setup::Setup;
use crate::outer::context::Ctx;
use crate::outer::field::*;
use crate::outer::transcript::Verifier;

/// An element of the Boolean half's field as an element of the outer field E, which has the same limbs.
pub fn e(x: crate::boolean::field::E) -> E {
    E(x.0)
}
/// An element of the outer field E as one of the Boolean half's field.
pub fn b(x: E) -> crate::boolean::field::E {
    crate::boolean::field::E(x.0)
}

/// A claim that the zerocheck carries beside O1's sample: the weighted sum of the 2^log_len words from base
/// on, in the slots at the point tau, is value. The weights are those that link_eval gives.
pub struct Link<V> {
    /// The point over the slots.
    pub tau: Vec<V>,
    /// The first word of the run, a multiple of its length.
    pub base: usize,
    /// log2 of the number of words in the run.
    pub log_len: usize,
    /// The claimed value.
    pub value: V,
}
/// O1's sample, which the start reads: the extension of O1's words at the slot point tau and the word point
/// p_j is value.
struct SlotSample<V> {
    tau: Vec<V>,
    p_j: Vec<V>,
    value: V,
}
/// The weights of a link at the linear check's point: link_eval(c, q, p_s, p_j) is the extension of link q's
/// weights at the bit point p_s and the link's own word coordinates p_j.
pub type LinkEval<'f, C> =
    &'f mut dyn FnMut(&mut C, usize, &[<C as Ctx>::V], &[<C as Ctx>::V]) -> <C as Ctx>::V;
/// What the rounds return: the count of proof words read, the claims on the slot table, and the claim on the
/// message table where each slot has a message of its own.
type Finished<T, V> = (usize, T, Option<MessageClaim<V>>);
/// An inner proof whose Boolean half is being verified. The lattice half reads from tr between start and the
/// rounds, and pushes its links.
pub struct Session<'a, C: Ctx> {
    /// The class: its slot circuit, its opening and its key vk.
    setup: &'a Setup,
    /// The transcript.
    pub tr: Verifier<'a, C>,
    /// The cap of O1.
    cap: Vec<C::V>,
    /// O1's sample.
    bind: SlotSample<C::V>,
    /// The message words that all slots share, or none where each slot has a message of its own.
    public: Vec<C::V>,
    /// The links that the lattice half adds, in their order.
    pub links: Vec<Link<C::V>>,
}

/// The cap of the first oracle of group k, as words.
fn read_cap<C: Ctx>(s: &Setup, k: usize, c: &mut C, tr: &mut Verifier<C>) -> Vec<C::V> {
    let g = &s.params.groups[k];
    let words = s.params.com_words(&g.shape(0), g.queries);
    assert!(words.is_multiple_of(crate::outer::keccak::HW));
    tr.read_digests(c, words / crate::outer::keccak::HW).into_iter().flatten().collect()
}
/// The next claim h0 + r (claim + h2 + r h2) of a round of degree 2 that sends h0 and h2.
fn interp<C: Ctx>(c: &mut C, claim: &C::V, h0: &C::V, h2: &C::V, r: &C::V) -> C::V {
    let t = c.mul(r, h2);
    let t = c.mul(r, &c.sum(&[claim.clone(), h2.clone(), t]));
    c.add(h0, &t)
}
/// The next claim of a zerocheck round, claim + rd + x (d + b + x b), where rd is d times the round's point
/// coordinate (aggregate-inner-proof.md, section 8).
fn gruen<C: Ctx>(c: &mut C, claim: &C::V, rd: &C::V, d: &C::V, b: &C::V, x: &C::V) -> C::V {
    let h0 = c.add(claim, rd);
    interp(c, d, &h0, b, x)
}
/// Absorbs an element's limbs, one word each.
fn absorb_e<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, x: &C::V) {
    for w in c.split(x) {
        tr.absorb(c, &w)
    }
}

impl<'a, C: Ctx> Session<'a, C> {
    /// Reads the start of the transcript (aggregate-inner-proof.md, section 4). It absorbs vk, the message
    /// words that all slots share, the length of the statement and of the digest words, and the statement,
    /// then reads and absorbs the more digest words, which it returns. Then it reads the salt, the cap of O1
    /// and O1's sample.
    /// more is a positive multiple of 16, so that the digest words fill whole calls of the inner hash.
    pub fn start(
        c: &mut C,
        setup: &'a Setup,
        proof: &'a [u64],
        public: &[C::V],
        statement: &[C::V],
        more: usize,
    ) -> (Self, Vec<C::V>) {
        let mut tr = Verifier::new_const(c, proof, setup.cfg.level as u64);
        assert!(more > 0 && more.is_multiple_of(16));
        assert!(public.is_empty() || public.len() == setup.prep.public.len());
        assert!(
            setup.prep.public.iter().enumerate().all(|(i, p)| !setup.prep.public[..i].contains(p)),
            "repeated public lane"
        );
        let (vk, len) = (setup.vk.map(|x| c.ck(x)), c.ck((statement.len() + more) as u64));
        c.scope("inner statement", |c| {
            for w in vk.iter().chain(public).chain([&len]).chain(statement) {
                tr.absorb(c, w)
            }
        });
        let words = tr.read_calls(c, "digest words", more / 16);
        let public = public.to_vec();
        tr.read_ks(c, crate::boolean::setup::SALT);
        let cap = read_cap(setup, 0, c, &mut tr);
        let (tau, p_j) = (tr.chals(c, setup.n), tr.chals(c, setup.prep.circuit.log_words()));
        let bind = SlotSample { tau, p_j, value: tr.read_e(c) };
        (Session { setup, tr, cap, bind, public, links: vec![] }, words)
    }
    /// The rounds after the lattice half, for a slot of one circuit. count is the statement's word s, which
    /// the closing rounds hold to 1 <= s <= 2^n. It returns the count of proof words read, the claim on the
    /// slot table and, with mv, the claim on the message table.
    /// mv gives the messages' part of the constants at the point (slot, row) as a hint. The session must then
    /// have started with no message word.
    pub(crate) fn finish_in(
        self,
        c: &mut C,
        count: C::V,
        link_eval: LinkEval<C>,
        extra: Vec<GroupClaims<C::V, Vec<C::V>>>,
        mv: Option<impl FnOnce(&[E], &[E]) -> E>,
    ) -> Finished<TableClaim<C::V>, C::V> {
        assert!(self.setup.prep.wide.is_none());
        let (used, mut tables, message) = self.rounds(c, count, link_eval, extra, mv);
        (used, tables.remove(0), message)
    }
    /// The rounds after the lattice half, for a wide slot (unregistered-keys.md, section 5). Two claims
    /// leave: on the signature circuit's slot table, then on the block circuit's.
    #[cfg(not(feature = "module"))]
    pub(crate) fn finish_wide(
        self,
        c: &mut C,
        count: C::V,
        link_eval: LinkEval<C>,
        extra: Vec<GroupClaims<C::V, Vec<C::V>>>,
    ) -> (usize, [TableClaim<C::V>; 2]) {
        assert!(self.setup.prep.wide.is_some());
        let (used, tables, _) = self.rounds(c, count, link_eval, extra, None::<fn(&[E], &[E]) -> E>);
        (used, tables.try_into().ok().expect("a wide slot leaves two claims"))
    }
    /// Sections 8 and 9 of aggregate-inner-proof.md in order: the links' absorption, the zerocheck, the
    /// linear check, the closing rounds and the opening.
    fn rounds(
        mut self,
        c: &mut C,
        count: C::V,
        link_eval: LinkEval<C>,
        extra: Vec<GroupClaims<C::V, Vec<C::V>>>,
        mv: Option<impl FnOnce(&[E], &[E]) -> E>,
    ) -> Finished<Vec<TableClaim<C::V>>, C::V> {
        assert_eq!(self.public.len(), if mv.is_some() { 0 } else { self.setup.prep.public.len() });
        assert!(
            extra.iter().all(|g| g.claims.len() == 1 || (!g.aligned && g.shared == 0)),
            "several claims cannot share weights on trust"
        );
        let (s, tr) = (self.setup, &mut self.tr);
        let (cir, n) = (&s.prep.circuit, s.n);
        let (tl, lj) = (cir.tl, cir.log_words());
        for l in &self.links {
            assert!(
                l.tau.len() == n && l.base % (1 << l.log_len) == 0 && l.base + (1 << l.log_len) <= 1 << lj
            )
        }
        // Each link's base, length, value and point, the limbs one word each.
        let links = &self.links;
        c.each("link absorb", links.len(), |c, q| {
            let l = &links[q];
            for k in [l.base, l.log_len] {
                let k = c.ck(k as u64);
                tr.absorb(c, &k)
            }
            for x in [&l.value].into_iter().chain(&l.tau) {
                absorb_e(c, tr, x)
            }
        });
        let carried: Vec<(&Vec<C::V>, &C::V)> = self
            .links
            .iter()
            .map(|l| (&l.tau, &l.value))
            .chain([(&self.bind.tau, &self.bind.value)])
            .collect();
        // The zerocheck: its points, the skip's 63 values, the skip challenge z and the claim G(z). ub
        // batches the carried claims into h.
        let r_out = tr.chals(c, n);
        let r0 = e(crate::boolean::zerocheck::r_t0());
        let r_t: Vec<_> = [c.c(r0)].into_iter().chain(tr.chals(c, tl - 1)).collect();
        let gs = tr.read_list(c, crate::boolean::zerocheck::SKIP_POINTS);
        let z = tr.chal(c);
        let what = what_at(c, &z, 6);
        let mut claim = skip_eval(c, &gs, &what);
        let ub = tr.chals(c, carried.len());
        let mut h = c.dot(&ub, &carried.iter().map(|x| x.1.clone()).collect::<Vec<_>>());
        // The rounds over the slots, highest bit first, which also move the carried claims.
        let mut zo = c.each("zerocheck slot round", n, |c, i| {
            let m = tr.read_es(c, 4);
            let x = tr.chal(c);
            let rd = c.mul(&r_out[n - 1 - i], &m[0]);
            claim = gruen(c, &claim, &rd, &m[0], &m[1], &x);
            h = interp(c, &h, &m[2], &m[3], &x);
            x
        });
        zo.reverse();
        // The carried claims' values at zo, tested against h.
        let cb = tr.read_e(c);
        claim = c.add(&claim, &cb);
        let moved = tr.read_es(c, carried.len());
        let t = c.each("carried", carried.len(), |c, j| {
            let q = c.eq_eval(carried[j].0, &zo);
            c.mul(&q, &ub[j])
        });
        let t = c.dot(&t, &moved);
        c.assert_eq(&h, &t, "carried claims");
        // The rounds over the row, then the cubic rounds over the lanes, highest first.
        let mut zt = c.each("zerocheck row round", tl, |c, i| {
            let m = tr.read_es(c, 2);
            let x = tr.chal(c);
            let rd = c.mul(&r_t[tl - 1 - i], &m[0]);
            claim = gruen(c, &claim, &rd, &m[0], &m[1], &x);
            x
        });
        zt.reverse();
        let mut zy = c.each("zerocheck cubic round", 5, |c, _| {
            let m = tr.read_es(c, 3);
            let x = tr.chal(c);
            let t = c.mul(&x, &m[2]);
            let t = c.mul(&x, &c.add(&m[1], &t));
            let t = c.mul(&x, &c.sum(&[claim.clone(), m[1].clone(), m[2].clone(), t]));
            claim = c.add(&m[0], &t);
            x
        });
        zy.reverse();
        // The zerocheck's final test against zk at zy.
        let p = tr.read_es(c, 4);
        let zk = crate::boolean::zerocheck::kappa().map(e);
        let mut zk_at: Vec<_> =
            zk.chunks(2).map(|k| c.add(&c.c(k[0]), &c.scale(&zy[0], k[0] + k[1]))).collect();
        for r in &zy[1..] {
            let p = core::mem::take(&mut zk_at);
            zk_at = c.each("kappa lerp", p.len() / 2, |c, h| c.lerp(&p[2 * h], &p[2 * h + 1], r))
        }
        let (a, b) = (c.mul(&p[0], &p[1]), c.mul(&p[2], &p[3]));
        c.assert_mul(&zk_at[0], &c.add(&a, &b), &claim, "zerocheck final");
        // The linear check: the Lagrange weights at z, the batching challenges, then plain rounds to p =
        // (p_j, p_s) and O1's value v there.
        let lag = lagrange_from(c, &what);
        let fixed = c.each("lag fix", lag.len() / 2, |c, h| c.fix(&lag[2 * h + 1]));
        let lag: Vec<_> = lag
            .iter()
            .enumerate()
            .map(|(i, x)| if i & 1 == 0 { x.clone() } else { fixed[i / 2].clone() })
            .collect();
        let (al, lw) = (tr.chals(c, 6), tr.chals(c, self.links.len()));
        let mut rows = row_weights::Rows::new(c, lag, &al, &r_t, &zt, &zy);
        let vals: Vec<_> = p.iter().chain([&cb, moved.last().unwrap()]).cloned().collect();
        let t = vec![c.dot(&al[..vals.len()], &vals), c.dot(&lw, &moved[..lw.len()])];
        let mut claim = c.sum(&t);
        let mut pt = crate::outer::rounds::plain(c, tr, "plain", &mut claim, lj + 6);
        pt.reverse();
        let (p_j, p_s) = pt.split_at(lj);
        let v = tr.read_e(c);
        // known: the weights of the links and of O1's sample at p.
        let mut w = vec![];
        for (q, l) in self.links.iter().enumerate() {
            let mut f: Vec<_> = (l.log_len..lj)
                .map(|k| if l.base >> k & 1 == 1 { p_j[k].clone() } else { c.add(&p_j[k], &c.one()) })
                .collect();
            f.extend([lw[q].clone(), link_eval(c, q, p_s, &p_j[..l.log_len])]);
            w.push(c.prod(&f));
        }
        {
            let b = &self.bind;
            let mut f: Vec<_> = p_s
                .iter()
                .enumerate()
                .map(|(k, r)| c.add(&c.one(), &c.scale(r, E::from_k(1 ^ 1 << (1 << k)))))
                .collect();
            f.extend(b.p_j.iter().zip(p_j).map(|(x, y)| c.eq1(x, y)));
            f.push(al[5].clone());
            let mut p = f[0].clone();
            c.each("bind weight", f.len() - 1, |c, i| p = c.mul(&p, &f[i + 1]));
            w.push(p);
        }
        // The closing rounds: the selector of the first s slots, RR and Kr, then the rounds over the slot
        // table's rows.
        let (table, message) = c.scope("closing rounds", |c| {
            let sel = signer_selector(c, &zo, &count);
            let wide = s.prep.wide.as_ref().map(|w| (w, rows.blocks(c, p_j)));
            let (rr, kr) = match &wide {
                Some((w, b)) => rows.closed_wide(c, w, p_s, p_j, b),
                None => rows.closed(c, cir, p_s, p_j),
            };
            let e0 = {
                let f: Vec<_> = pt.iter().map(|x| c.add(x, &c.one())).collect();
                row_weights::prod_loop(c, &f)
            };
            let se = c.mul(&sel, &e0);
            let k = c.add(&rr, &c.sum(&w));
            let (known_v, sel_kr) = (c.mul(&k, &v), c.mul(&se, &kr));
            let mut claim = c.sum(&[claim.clone(), known_v, sel_kr]);
            let bits = if wide.is_some() { crate::boolean::wide::IDX } else { close_bits(cir) };
            let mut zc = crate::outer::rounds::plain(c, tr, "plain", &mut claim, 7 + bits);
            zc.reverse();
            if let Some((_, b)) = &wide {
                return (closing::close_wide(c, tr, &mut rows, b, &claim, [&v, &se], zc, p_j, p_s), None);
            }
            // Tv and Kv, and the test claim = wrow (v Tv + e0 (sel Kv + Mv)).
            let (tv, kv) = (tr.read_e(c), tr.read_e(c));
            let values = |c: &C, x: &[C::V]| x.iter().map(|y| c.val(y)).collect::<Vec<_>>();
            let mv =
                mv.map(|f| f(&values(c, &zo), &values(c, &zc))).map(|x| c.hint_e_as(x, "messages' value"));
            let wr = rows.w_row(c, cir, &zc);
            let (a, b) = if let Some(mv) = &mv {
                let k = c.mul(&sel, &kv);
                (c.mul(&v, &tv), c.mul(&e0, &c.add(&k, mv)))
            } else {
                let msg = msg_at(c, cir, &s.prep.public, &self.public, &zc);
                (c.mul(&v, &tv), c.mul(&se, &c.add(&kv, &msg)))
            };
            c.assert_mul(&wr, &c.add(&a, &b), &claim, "closing rounds");
            // The claims that leave: on the slot table at (zc, p, lambda), and on the message table at (zo,
            // zc).
            let lambda = tr.chal(c);
            let ek = c.mul(&e0, &kv);
            let (x, y) = (c.mul(&c.add(&lambda, &c.one()), &tv), c.mul(&lambda, &ek));
            let message = mv.map(|value| MessageClaim { slot: zo.clone(), row: zc.clone(), value });
            let table = TableClaim { row: zc, col: pt.clone(), lambda, value: c.add(&x, &y) };
            (vec![table], message)
        });
        // The opening (section 9): O1's claim at (zo, p) as group 0, then the caller's groups.
        let a = s.cfg.log_row;
        let main = [Claim {
            w_col: Weights::Eq(p_j[a..].to_vec()),
            w_bit: Weights::Eq(p_s.to_vec()),
            p_row: [&zo[..], &p_j[..a]].concat(),
            value: v,
        }];
        let groups: Vec<_> =
            [GroupClaims { coms: vec![self.cap], claims: &main[..], aligned: true, shared: n + a }]
                .into_iter()
                .chain(extra)
                .collect();
        c.scope("opening", |c| opening::verify(c, tr, &s.params, &groups));
        tr.boundary(c);
        (tr.consumed(), table, message)
    }
}
