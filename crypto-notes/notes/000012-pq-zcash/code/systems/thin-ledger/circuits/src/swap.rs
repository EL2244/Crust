//! The swap's three branches: Leg, Last and Leg claim (Section F of the page on swaps).
use crate::{gadget::*, hash::*, ledger::block_code, path::*, rules::*, *};
use prover::circuit::*;

/// branch, beacon | tag 0, q 0 | tag 1, q 1 | epoch, deadline, asset 0, value 0, asset 1, value 1
#[derive(Clone, Default)]
pub struct Deal {
    pub words: Vec<u64>,
    pub side: bool,
}
#[derive(Clone, Copy, Default, PartialEq)]
pub enum Partner {
    #[default]
    Unread,
    True,
    Absent,
    Failed,
}
#[derive(Clone, Default)]
pub struct Wit {
    pub leg: Option<Deal>,
    pub salt: Dg,
    pub last: bool,
    pub claim: Deal,
    pub partner: Partner,
    pub sigma_index: Vec<u64>,
    pub free_leaf: Dg,
    pub upper: bool,
    pub path: base::Path,
    pub first_word: Dg,
    pub lower: base::Path,
}
struct Opened {
    words: Vec<Kv>,
    d: Dv,
    side: Kv,
    /// tag, q, asset, value
    own: Vec<Kv>,
    other: Vec<Kv>,
    deadline: Kv,
    partner: Dv,
}
fn open(x: &mut Gx, w: &Deal) -> Opened {
    let (words, d) = x.chain(DEAL, &free(30), &w.words);
    let side = x.bit(w.side);
    let (a, b) = ([&words[8..16], &words[26..28]].concat(), [&words[16..24], &words[28..30]].concat());
    let own = x.sel(&side, &a, &b);
    let other: Vec<Kv> = (0..10).map(|i| sum(&[&a[i], &b[i], &own[i]])).collect();
    let deadline = sum(&[&words[24].scale(1 << 48), &words[25].scale(1 << 32), &x.k(0xffff_ffff)]);
    let t = x.k(app(CO, 1)).xor(&side);
    let partner = x.call(&t, &some(&[&zeros(4), &d, &other[4..8]]), &[]).1;
    Opened { words, d, side, own, other, deadline, partner }
}
/// If g, the asset is 0 or the account's second one; returns the value by asset.
fn by_asset(x: &mut Gx, acct: &Account, g: &Kv, asset: &Kv, value: &Kv) -> [Kv; 2] {
    let second = x.bit(g.v() == 1 && asset.v() != 0);
    let want = x.mul(&second, &acct.asset);
    x.eq_if("swap.asset", g, &[asset.clone()], &[want]);
    let (v, s) = (x.mul(g, value), x.mul(g, &second));
    let v1 = x.mul(&s, value);
    [v.xor(&v1), v1]
}

pub struct Made {
    pub gate: Kv,
    pub side: Kv,
    pub deal: Dv,
    pub q: Dv,
    pub gives: Kv,
    pub last: Kv,
    pub partner: Dv,
    pub deadline: Kv,
    pub proceeds: [Kv; 2],
}
/// Leg, and the part of Last that needs no path.
pub fn make(x: &mut Gx, acct: &Account, branch: &[Kv], beta: &[Kv], e: &Kv, tag: &[Kv], entry: &Reading, w: &Wit) -> Made {
    let gate = x.hinted("leg", w.leg.is_some());
    let (gate, last) = (x.bit(gate), x.bit(w.last));
    let o = open(x, &w.leg.clone().unwrap_or_default());
    let q = x.chain(Q, &[some(&[&acct.a]), free(4)].concat(), &w.salt).1;
    let debited = x.mul(&entry.bit, &acct.asset);
    x.eq_if(
        "leg.place",
        &gate,
        &[&o.words[..8], &o.words[24..25], &o.own[..4]].concat(),
        &[branch, beta, &[e.clone()], tag].concat(),
    );
    x.eq_if("leg.owner", &gate, &o.own[4..9], &[&q[..], &[debited]].concat());
    x.zero_if("leg.plain", &gate, &[entry.k.clone()]);
    x.below("leg.range", &o.own[9], 51);
    x.below("leg.range", &o.words[25], 16);
    let theirs = by_asset(x, acct, &gate, &o.other[8], &o.other[9]);
    x.implies("last.leg", &last, &gate);
    let end = x.k(block_code(4095));
    x.le_if("last.end", &last, &end, &o.words[25]);
    let proceeds = theirs.map(|v| x.mul(&last, &v));
    let gives = x.mul(&gate, &o.own[9]);
    x.count("swap: leg and Last");
    Made { gate, side: o.side, deal: o.d, q, gives, last, partner: o.partner, deadline: o.deadline, proceeds }
}

/// A long step that can also be a leg claim, with the calls that decide the partner's condition.
pub fn claim(x: &mut Gx, p: &Params, acct: &Account, roots: &Roots, port: &Dv, f: &mut Fact, lw: &LongWit, w: &Wit) {
    let o = open(x, &w.claim);
    let g = x.choice([Partner::True, Partner::Absent, Partner::Failed].iter().position(|s| *s == w.partner), 3);
    let (yes, absent, failed) = (&g[0], &g[1], &g[2]);
    let claiming = x.hinted("claiming", lw.op == Op::LegClaim);
    let claiming = x.bit(claiming);
    let counted = x.sel(yes, &o.own[8..], &o.other[8..]);
    let value = by_asset(x, acct, &claiming, &counted[0], &counted[1]);
    x.count("swap: leg claim");
    let (gate, own) = long(x, p, acct, roots, port, f, lw, false, Some(&Leg { deal: o.d.clone(), side: o.side.clone(), value }));
    x.count("four long steps");
    x.eq("claim.gate", &[gate], &[claiming.clone()]);
    let in_time = x.sub(&o.deadline, &own.position).1;
    x.implies("claim.own", yes, &in_time);
    let open = x.mul(&claiming, &in_time);
    x.implies("claim.decided", &open, &sum(&[yes, absent, failed]));
    let t = x.k(app(WORD, 0));
    let (i, word) = x.call(&t, &[free(4), some(&[&o.partner, &[zero()]]), free(1)].concat(), &w.sigma_index);
    let (tag, any_key, e) = (dv(&o.other), x.words(&w.free_leaf), &o.words[24]);
    let cur = x.pick(&g, &[word.to_vec(), any_key, tag.to_vec()]);
    x.below("tweak.range", e, 16);
    let r =
        read(x, p, Start { debit: failed, credit: yes, g: &zero(), absent: Some(absent) }, &dv(&cur), e, &w.path, None, roots);
    x.between(absent, &r.leaf, w.upper, &tag);
    x.eq_if("word.key", &yes.xor(failed), &i[..4], &r.sigma);
    x.nonzero_if("word.nonzero", yes, &word);
    let in_time = x.sub(&o.deadline, &r.position).1;
    x.implies("partner.deadline", yes, &in_time);
    // the transaction under the partner's tag came late, or its first word is another one
    let second = x.and(&r.position, 1);
    let meta = x.sel(&second, &r.leaf[8..10], &r.leaf[10..]);
    let (filed, index) = (x.and(&meta[0], 1 << 54), x.and(&meta[1], !0 << 32));
    let first = x.words(&w.first_word);
    let (mut cur, mut place) = (dv(&first), zero());
    for j in 0..LOWER {
        let (at, s) = w.lower.get(j).cloned().unwrap_or_default();
        let (d, t, weight) = (x.trit(at), x.k(app(CREDIT, j as u64)), [1, 3, 6, 18, 54, 162, 486, 1458, 4374, 13122][j]);
        if j == 1 {
            x.eq("path.place", &[d.1.clone()], &[zero()]);
        }
        cur = x.c.node(&t, &cur, &d.0, &d.1, [&s[0], &s[1]]);
        place = x.add(&place, &d.0.scale(weight).xor(&d.1.scale(2 * weight)), &zero());
    }
    x.eq_if("partner.entry", failed, &[filed, r.epoch.clone()], &[x.k(1 << 54), e.clone()]);
    x.eq_if("partner.index", failed, &[shr(&index, 32), place.clone()], &[place, i[9].clone()]);
    x.eq_if("partner.word", failed, &cur, &r.roots[4..8]);
    let differs = x.mul(failed, &in_time);
    x.nonzero_if("partner.differs", &differs, &(0..4).map(|k| first[k].xor(&word[k])).collect::<Vec<_>>());
    x.count("swap: leg claim");
}
