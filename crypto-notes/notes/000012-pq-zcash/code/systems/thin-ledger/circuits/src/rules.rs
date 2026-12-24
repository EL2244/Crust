//! Facts and their rules (B.5), as circuit steps.
use crate::{gadget::*, hash::*, path::*, *};
use prover::circuit::*;

pub struct Account {
    pub a: Dv,
    pub first: Kv,
    pub asset: Kv,
    /// for each opened key: kappa, then 16 I
    pub keys: Vec<Vec<Kv>>,
}
/// Index 1 of debit and credit, and the range q, serve the swap's second asset and leg claims. They stay zero without it.
#[derive(Clone)]
pub struct Fact {
    pub from: Kv,
    pub e: Kv,
    pub n: Kv,
    pub he: Kv,
    pub hn: Kv,
    pub k: Kv,
    pub budget: Kv,
    pub done: Kv,
    pub debit: [Kv; 2],
    pub credit: [Kv; 2],
    pub p: [Kv; 2],
    pub q: [Kv; 2],
}
pub fn slot(e: &Kv, n: &Kv) -> Kv {
    e.scale(1 << 48).xor(n)
}
fn split(x: &mut Gx, s: &Kv) -> (Kv, Kv) {
    let n = x.and(s, LOW48);
    (shr(&s.xor(&n), 48), n)
}
/// Epochs stay below 2^15 and counters below 2^47 between proofs, so a slot fits in one word.
fn small(x: &mut Gx, s: &Kv) {
    let h = x.and(s, 1 << 63 | 1 << 47);
    x.eq("slot.range", &[h], &[zero()]);
}
impl Fact {
    pub fn init(x: &mut Gx, p: &Params, at: u64, p0: u64, q0: u64) -> Fact {
        let (s, p0, z) = (x.word(at), x.word(p0), zero);
        let q0 = if p.swap { x.word(q0) } else { z() };
        small(x, &s);
        let (e, n) = split(x, &s);
        Fact {
            from: s,
            e,
            n,
            he: z(),
            hn: z(),
            k: z(),
            budget: z(),
            done: z(),
            debit: [z(), z()],
            credit: [z(), z()],
            p: [p0.clone(), p0],
            q: [q0.clone(), q0],
        }
    }
    /// H_F of the fact
    pub fn digest(&self, x: &mut Gx, a: &Dv) -> Dv {
        let (fr, hold) = (slot(&self.e, &self.n), self.budget.xor(&self.k.scale(1 << 48)).xor(&self.done.scale(1 << 56)));
        small(x, &fr);
        x.chain_of(
            FACT,
            &[a, &[self.from.clone(), fr, slot(&self.he, &self.hn), hold], &self.debit, &self.credit, &self.p, &self.q],
        )
    }
    fn parse(x: &mut Gx, w: &[Kv]) -> Fact {
        let ((e, n), (he, hn), budget, k) = (split(x, &w[1]), split(x, &w[2]), x.and(&w[3], LOW48), x.and(&w[3], 255 << 48));
        let two = |i: usize| [w[i].clone(), w[i + 1].clone()];
        Fact {
            from: w[0].clone(),
            e,
            n,
            he,
            hn,
            done: shr(&sum(&[&w[3], &budget, &k]), 56),
            k: shr(&k, 48),
            budget,
            debit: two(4),
            credit: two(6),
            p: two(8),
            q: two(10),
        }
    }
    fn hold(&self) -> Vec<Kv> {
        [&self.he, &self.hn, &self.k, &self.budget, &self.done].map(|w| w.clone()).to_vec()
    }
    pub fn set_hold(&mut self, x: &mut Gx, g: &Kv, h: &[Kv]) {
        let h = x.sel(g, &self.hold(), h);
        [self.he, self.hn, self.k, self.budget, self.done] = std::array::from_fn(|i| h[i].clone());
    }
}

pub struct Reading {
    pub amount: Kv,
    pub bit: Kv,
    pub fee: Kv,
    pub cost: [Kv; 2],
    pub k: Kv,
    pub budget: Kv,
    pub reserved: Kv,
    pub filed: Kv,
    pub plain: Kv,
}
/// Reads the word y | lv << 48 | filed << 54 with a pad and a fee unit.
pub fn decode_entry(x: &mut Gx, p: &Params, rec: &Kv, pad: &Kv, unit: &Kv) -> Reading {
    let t = rec.xor(pad);
    let (mantissa, mid, top) = (x.and(&t, (1 << 36) - 1), x.and(&t, 0xfff << 36), x.and(rec, !LOW48));
    let (b, l) = (x.bits(&shr(&mid, 36), 12), x.bits(&shr(&top, 48), 7));
    let scale = x.pow2(&b[..4]);
    let amount = x.mul(&mantissa, &scale);
    let both = x.mul(&b[5], &b[6]);
    let k = sum(&[&b[5].scale(4), &b[6].scale(16), &both.scale(4 ^ 16 ^ 64)]);
    let budget = x.pow2(&b[7..]).scale(1 << 13);
    let reserved = x.mul(&k, &budget);
    // fee = phi(lv) * unit, by two additions of shifted copies of the unit
    let none = l[3..6].iter().fold(x.not(&l[2]), |s, b| {
        let n = x.not(b);
        x.mul(&s, &n)
    });
    let power = x.pow2(&l[2..6]);
    let one = x.k(1);
    let power = x.sel1(&none, &shr(&power, 1), &one);
    let u = x.mul(unit, &power);
    let lead = x.not(&none);
    let (a0, a1, a2) = (x.mul(&l[0], &u), x.mul(&l[1], &u).scale(2), x.mul(&lead, &u).scale(4));
    let fee = x.add(&a0, &a1, &zero());
    let fee = x.add(&fee, &a2, &zero());
    let second = if p.swap { x.mul(&b[4], &amount) } else { zero() };
    let cost = [x.add(&fee, &amount.xor(&second), &zero()), second];
    Reading { amount, bit: b[4].clone(), fee, cost, k, budget, reserved, filed: l[6].clone(), plain: mantissa.xor(&mid) }
}
/// If g, the chosen key is the one for the interval of epoch e. Returns kappa.
pub fn key_for(x: &mut Gx, acct: &Account, g: &Kv, e: &Kv, which: usize) -> Dv {
    let sel = x.choice(Some(which), acct.keys.len());
    x.implies("key.chosen", g, &sel.iter().fold(zero(), |s, b| s.xor(b)));
    let key = x.pick(&sel, &acct.keys);
    let interval = x.and(e, !15);
    x.eq_if("key.interval", g, &[interval], &key[4..]);
    dv(&key)
}
/// Adds s to the count of settled children, and returns the child's code for its tag.
fn next_child(x: &mut Gx, f: &mut Fact, s: &Kv) -> Kv {
    f.done = x.add(&f.done, &zero(), s);
    x.le_if("settle.range", s, &f.done, &f.k);
    x.mul(s, &f.done)
}

#[derive(Clone, Default)]
pub struct ShortWit {
    pub miss: bool,
    pub settle: bool,
    pub record: usize,
    pub upper: bool,
    pub leaf: [u64; 12],
    pub path: base::Path,
}
#[derive(Clone, Default)]
pub struct RunWit {
    pub start: Dg,
    /// epoch, root, beacon, key
    pub records: [(u64, Dg, Dg, Option<usize>); 7],
    pub path: base::Path,
    pub steps: [ShortWit; 7],
}
/// Seven short steps under one directory path.
pub fn short_run(x: &mut Gx, p: &Params, acct: &Account, roots: &Roots, f: &mut Fact, w: &RunWit) {
    let (mut chain, mut rows) = (dv(&x.words(&w.start)), vec![]);
    for (r, (e, root, beta, key)) in w.records.iter().enumerate() {
        let (e, ok) = (x.word(*e), x.bit(key.is_some()));
        x.below("tweak.range", &e, 16);
        let t = x.k(dir_link(r)).xor(&e);
        let (input, out) = x.call(&t, &[some(&[&chain]), free(8)].concat(), &cat(&[root, beta]));
        let kappa = key_for(x, acct, &ok, &e, key.unwrap_or(0));
        let mk = x.hash(app(MK, 0), &[&kappa, &input[8..], &[e.clone()]]);
        rows.push([&input[4..8], &mk[..], &[e, ok]].concat());
        chain = out;
    }
    let used = x.hinted("run", w.steps.iter().any(|s| s.miss || s.settle));
    let used = x.bit(used);
    let root = x.climb(DIRTREE, &chain, &w.path, DIR).1;
    x.eq_if("absent.root", &used, &root, &roots.dir);
    for s in &w.steps {
        let op = x.choice(
            if s.miss {
                Some(0)
            } else if s.settle {
                Some(1)
            } else {
                None
            },
            2,
        );
        let on = op[0].xor(&op[1]);
        let sel = x.choice(Some(s.record), 7);
        let rec = x.pick(&sel, &rows);
        let at = x.sel(&op[1], &[f.e.clone(), f.n.clone()], &[f.he.clone(), f.hn.clone()]);
        let one = x.k(1);
        x.eq_if("absent.record", &on, &[at[0].clone(), used.clone(), rec[9].clone()], &[rec[8].clone(), one.clone(), one]);
        let child = next_child(x, f, &op[1]);
        let tag = x.hash(app(TAG, 0), &[&rec[4..8], &at, &[child]]);
        let t = x.k(app(K, 0));
        let (leaf, out) = x.call(&t, &free(12), &s.leaf);
        x.between(&on, &leaf, s.upper, &tag);
        let root = x.climb(K, &out, &s.path, p.absent).1;
        x.eq_if("absent.tree", &on, &root, &rec[..4]);
        f.e = x.add(&f.e, &zero(), &op[0]);
        let refund = x.mul(&op[1], &f.budget);
        let (d, ok) = x.sub(&f.debit[0], &refund);
        x.eq("underflow", &[ok], &[x.k(1)]);
        f.debit[0] = d;
    }
}

#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub enum Op {
    #[default]
    Skip,
    Hit,
    Settle,
    Claim,
    LoadState,
    LoadCredit,
    LoadPort,
    Miss,
    SettleAbsent,
    LegClaim,
}
/// How a Join treats one half: keep our own, take the loaded one, or put one after the other.
#[derive(Clone, Copy, Default, PartialEq)]
pub enum Half {
    #[default]
    Own,
    Loaded,
    OwnFirst,
    LoadedFirst,
}
#[derive(Clone, Default)]
pub struct LongWit {
    pub op: Op,
    pub key: usize,
    pub new_hold: bool,
    pub walk: Half,
    pub credits: Half,
    pub second_asset: bool,
    /// fresh inputs of the four shared calls
    pub fresh: [Vec<u64>; 4],
    pub upper: bool,
    pub free_leaf: Dg,
    pub path: base::Path,
    pub mask: MaskWit,
}
/// What a leg claim adds to a step: the deal's digest, the side, and the value counted in each asset.
pub struct Leg {
    pub deal: Dv,
    pub side: Kv,
    pub value: [Kv; 2],
}

/// One long step. With any = true, as in work circuits, it can also be a short one. Returns the leg gate and the read.
pub fn long(
    x: &mut Gx,
    p: &Params,
    acct: &Account,
    roots: &Roots,
    port: &Dv,
    f: &mut Fact,
    w: &LongWit,
    any: bool,
    leg: Option<&Leg>,
) -> (Kv, Read) {
    let ops =
        [Op::Hit, Op::Settle, Op::Claim, Op::LoadState, Op::LoadCredit, Op::LoadPort, Op::Miss, Op::SettleAbsent, Op::LegClaim];
    let allowed: Vec<Op> = ops
        .iter()
        .filter(|o| match o {
            Op::Miss | Op::SettleAbsent => any,
            Op::LegClaim => leg.is_some(),
            _ => true,
        })
        .cloned()
        .collect();
    let gates = x.choice(allowed.iter().position(|o| *o == w.op), allowed.len());
    let [hit, settle, claim, load_g, load_f, load_port, miss, settle_none, legc] =
        ops.map(|o| allowed.iter().position(|a| *a == o).map_or(zero(), |i| gates[i].clone()));
    let (debit, absent, load, settling) =
        (hit.xor(&settle), miss.xor(&settle_none), sum(&[&load_g, &load_f, &load_port]), settle.xor(&settle_none));
    let (tagged, credit) = (debit.xor(&absent), sum(&[&claim, &load_f, &legc]));
    // four shared calls: mk, tag, pad | pk, cm, cm, word | H_F, H_F, st, word | q, cm_i, -, word
    let at = x.sel(&settling, &[f.e.clone(), f.n.clone()], &[f.he.clone(), f.hn.clone()]);
    let kappa = key_for(x, acct, &tagged, &at[0], w.key);
    let child = next_child(x, f, &settling);
    let (z4, a) = (zeros(4), &acct.a[..]);
    let u = |x: &Gx, gate, t: u64, parts: &[Vec<Option<Kv>>]| Use { gate, tweak: x.k(t), wires: parts.concat() };
    let mut uses = vec![
        u(x, &tagged, app(MK, 0), &[some(&[&kappa]), free(4), some(&[&at[..1]])]),
        u(x, &claim, link(PK, 0, true), &[some(&[&z4]), free(4), some(&[a])]),
        u(x, &load, link(FACT, 0, false), &[some(&[&z4, a]), free(4)]),
    ];
    if leg.is_some() {
        uses.push(u(x, &legc, link(Q, 0, true), &[some(&[&z4, a]), free(4)]));
    }
    let (i1, o1) = x.shared("step.first", &uses, &w.fresh[0]);
    let mut uses = vec![
        u(x, &tagged, app(TAG, 0), &[some(&[&o1, &at, &[child.clone()]])]),
        u(x, &claim, link(CM, 0, false), &[some(&[&z4]), free(4), some(&[&o1])]),
        u(x, &load, link(FACT, 1, true), &[some(&[&o1]), free(8)]),
    ];
    if let Some(l) = leg {
        uses.push(Use { gate: &legc, tweak: x.k(app(CO, 0)).xor(&l.side), wires: some(&[&z4, &l.deal, &o1]) });
    }
    let (i2, o2) = x.shared("step.second", &uses, &w.fresh[1]);
    let uses = [
        u(x, &debit, app(PAD, 0), &[some(&[&o1, &at, &[child]]), free(1)]),
        u(x, &claim, link(CM, 1, true), &[some(&[&o2]), free(2)]),
        u(x, &load, link(ST, 0, true), &[some(&[&z4]), free(4), some(&[&o2])]),
    ];
    let (i3, o3) = x.shared("step.third", &uses, &w.fresh[2]);
    let inner = if leg.is_some() { x.sel(&legc, &o3, &o2) } else { o3.to_vec() };
    let t = x.k(app(WORD, 0));
    let (i4, word) = x.call(&t, &[free(4), some(&[&inner, &[load_g.clone()]]), free(1)].concat(), &w.fresh[3]);
    x.nonzero_if("word.nonzero", &credit, &word);
    x.eq_if("load.port", &load_port, &o3, port);
    x.nonzero_if("port.nonzero", &load_port, port);
    let mut cur = x.sel(&debit, &word, &o2);
    if any {
        let any_key = x.words(&w.free_leaf);
        cur = x.sel(&absent, &cur, &any_key);
        x.below("tweak.range", &at[0], 16);
    }
    let r = read(
        x,
        p,
        Start { debit: &debit, credit: &credit, g: &load_g, absent: any.then_some(&absent) },
        &dv(&cur),
        &at[0],
        &w.path,
        Some(&w.mask),
        roots,
    );
    x.eq_if("word.key", &credit.xor(&load_g), &i4[..4], &r.sigma);
    x.eq_if("hit.epoch", &debit, &[&i1[4..8], &at[..1]].concat(), &[&r.beta[..], &[r.epoch.clone()]].concat());
    if any {
        x.eq_if("absent.beacon", &absent, &i1[4..8], &r.dir_beta);
        x.between(&absent, &r.leaf, w.upper, &o2);
    }
    // the entry under the tag: the two entries of a leaf keep their small fields in its last four words
    let second = shr(&x.and(&r.position, 1), 0);
    let meta = x.sel(&second, &r.leaf[8..10], &r.leaf[10..]);
    let rec = x.mul(&debit, &meta[0]);
    let nu = if p.swap { x.and(&meta[1], 0xffff_ffff) } else { meta[1].clone() };
    x.eq_if("hit.nu", &debit, &[nu], &i3[7..8]);
    let entry = decode_entry(x, p, &rec, &o3[0], &r.unit);
    x.implies("hit.filed", &debit, &entry.filed);
    let other = Fact::parse(x, &[&i1[8..], &i2[4..]].concat());
    let half = |x: &mut Gx, h: Half| {
        let c = x.choice([Half::Loaded, Half::OwnFirst, Half::LoadedFirst].iter().position(|y| *y == h), 3);
        x.implies("join.load", &sum(&[&c[0], &c[1], &c[2]]), &load);
        c
    };
    // walk half
    let j = half(x, w.walk);
    x.eq_if("join.ends", &j[1], &[slot(&f.e, &f.n)], &[other.from.clone()]);
    x.eq_if("join.ends", &j[2], &[slot(&other.e, &other.n)], &[f.from.clone()]);
    let (joined, swap_hold) = (sum(&[&j[0], &j[1], &j[2]]), x.bit(w.new_hold));
    x.implies("hold.rule", &swap_hold, &hit.xor(&joined));
    x.implies("hold.rule", &j[0], &swap_hold);
    let settled = x.mul(&settle, &entry.cost[0]);
    let (left, enough) = x.sub(&f.budget, &settled);
    let refund = x.mul(&enough, &left);
    let charge = x.add(&entry.cost[0], &entry.reserved, &zero());
    let hold = x.sel(&hit, &other.hold(), &[f.e.clone(), f.n.clone(), entry.k.clone(), entry.budget.clone(), zero()]);
    f.set_hold(x, &swap_hold, &hold);
    let keep = x.not(&j[0]);
    let all = x.k(!0);
    let delta = x.pick(
        &[hit.clone(), settling.clone(), joined.clone()],
        &[vec![charge, entry.cost[1].clone()], vec![refund.xor(&all), zero()], other.debit.to_vec()],
    );
    let base = x.mul(&keep, &f.debit[0]);
    let (d, carry, _) = x.c.alu(&base, &delta[0], &settling);
    x.eq("underflow", &[carry], &[settling.clone()]);
    f.debit[0] = d;
    if p.swap {
        let base = x.mul(&keep, &f.debit[1]);
        f.debit[1] = x.add(&base, &delta[1], &zero());
    }
    f.from = x.sel1(&j[0].xor(&j[2]), &f.from, &other.from);
    let (e, n) = (x.add(&f.e, &zero(), &miss), x.add(&f.n, &zero(), &hit));
    let to = x.sel(&j[0].xor(&j[1]), &[e, n], &[other.e.clone(), other.n.clone()]);
    (f.e, f.n) = (to[0].clone(), to[1].clone());
    // credit half
    let j = half(x, w.credits);
    let (joined, keep) = (sum(&[&j[0], &j[1], &j[2]]), x.not(&j[0]));
    let co = if p.swap { x.bit(w.second_asset) } else { zero() };
    let asset = x.mul(&co, &acct.asset);
    x.eq_if("claim.asset", &claim, &i3[5..6], &[asset]);
    let second = x.mul(&co, &i3[4]);
    let delta = x.pick(
        &[claim.clone(), joined, legc.clone()],
        &[vec![i3[4].xor(&second), second], other.credit.to_vec(), leg.map_or(zeros(2), |l| l.value.to_vec())],
    );
    for i in 0..1 + p.swap as usize {
        let base = x.mul(&keep, &f.credit[i]);
        f.credit[i] = x.add(&base, &delta[i], &zero());
        let (own, theirs, g) = if i == 0 { (&mut f.p, &other.p, &claim) } else { (&mut f.q, &other.q, &legc) };
        let order = x.pick(
            &[g.clone(), j[1].clone(), j[2].clone()],
            &[
                vec![own[1].clone(), r.position.clone()],
                vec![own[1].clone(), theirs[0].clone()],
                vec![theirs[1].clone(), own[0].clone()],
            ],
        );
        let one = x.k(1);
        x.le_if("range.order", &one, &order[0], &order[1]);
        own[0] = x.sel1(&j[0].xor(&j[2]), &own[0], &theirs[0]);
        let end = x.sel1(&j[0].xor(&j[1]), &own[1], &theirs[1]);
        own[1] = x.sel1(g, &end, &r.next);
    }
    (legc, r)
}
