//! The seal (B.7): the circuit of level 6, which runs 1 to 54 seal slots, and the validators' side of the batch digest.
use crate::{
    gadget::*,
    hash::*,
    ledger::*,
    relation::{FUND, PAY, WORK},
    *,
};
use prover::circuit::*;

pub const SLOTS: usize = 54;
const RHO: usize = 16;
/// A slot with no block is unused.
#[derive(Clone, Default)]
pub struct Slot {
    pub head: bool,
    pub block: Vec<u64>,
    pub digest: Dg,
    /// (right child?, sibling)
    pub rho: Vec<(bool, Dg)>,
    pub anchor: base::Path,
}
/// State: i, ci, w, left, lay, then chi, theta, port, gamma, acc, z-, run, d, u.
#[derive(Clone, Default)]
pub struct Wit {
    /// epd, AH, rho, sigma
    pub context: [Dg; 4],
    pub state: Vec<u64>,
    pub slots: Vec<Slot>,
}
pub fn initial() -> Vec<u64> {
    cat(&[&[0; 5], &nil(), &nil(), &Z, &Z, &nil(), &[0; 16]])
}
pub struct Run {
    pub state: Vec<u64>,
    pub emitted: Vec<Dg>,
    pub subroot: Dg,
    pub meter: Vec<(&'static str, usize)>,
}

/// A bit that is 1 exactly if the words are zero, wherever g is set.
fn is_zero(x: &mut Gx, name: &'static str, g: &Kv, w: &[Kv]) -> Kv {
    let b = x.hinted(name, w.iter().all(|v| v.v() == 0)) && g.v() == 1;
    let b = x.bit(b);
    x.implies(name, &b, g);
    x.zero_if(name, &b, w);
    x.nonzero_if(name, &g.xor(&b), &[w, &zeros(4 - w.len())].concat());
    b
}
pub fn seal(c: &mut Cx, w: &Wit) -> Run {
    let mut gx = Gx::new(c);
    let x = &mut gx;
    let (cx, start) = (x.words(&w.context.concat()), x.words(&[&w.state[..], &[0; 41]].concat()[..41]));
    let (epd, ah, rho, sigma) = (&cx[..4], &cx[4..8], &cx[8..12], &cx[12..]);
    let [mut i, mut ci, mut works, mut left, mut lay]: [Kv; 5] = std::array::from_fn(|j| start[j].clone());
    let [mut chi, mut theta, mut port, mut gamma, mut acc, mut before, mut run, mut d, mut u]: [Vec<Kv>; 9] =
        std::array::from_fn(|j| start[5 + 4 * j..9 + 4 * j].to_vec());
    for (v, bits) in [(&i, 16), (&ci, 16), (&left, 5)] {
        x.below("tweak.range", v, bits);
    }
    let (mut emitted, mut was_on, z4, nil) = (vec![], x.k(1), zeros(4), x.c.cd(&nil()));
    for j in 0..SLOTS {
        let s = w.slots.get(j).cloned().unwrap_or_default();
        let kind = x.choice((!s.block.is_empty()).then_some(!s.head as usize), 2);
        let (head, cont) = (&kind[0], &kind[1]);
        let on = head.xor(cont);
        x.implies("slot.order", &on, &was_on);
        if j == 0 {
            x.eq("slot.order", &[on.clone()], &[x.k(1)]);
        }
        x.zero_if("slot.kind", head, &[left.clone()]);
        // the statement's six head blocks, or one continuation block
        let uses = [
            Use { gate: head, tweak: x.k(link(STMT, 0, false)), wires: [some(&[&z4]), free(8)].concat() },
            Use { gate: cont, tweak: x.k(more(0)).xor(&left), wires: [some(&[&run]), free(8)].concat() },
        ];
        let (input, first_out) = x.shared("slot.block", &uses, &s.block);
        let (mut st, mut out) = (input[4..].to_vec(), first_out.clone());
        for b in 1..6 {
            let t = x.k(link(STMT, b, false));
            let r = x.call(&t, &[some(&[&out]), free(8)].concat(), s.block.get(8 * b..).unwrap_or(&[]));
            st.extend_from_slice(&r.0[4..]);
            out = r.1;
        }
        x.count("statement");
        let digest = x.words(&s.digest);
        let mut cur = dv(&digest);
        for k in 0..RHO {
            let (right, sibling) = s.rho.get(k).cloned().unwrap_or_default();
            let (step, b, t) = (x.bit(k < s.rho.len()), x.bit(right), x.k(app(SN, 0)));
            let up = x.c.node2(&t, &cur, &b, &sibling);
            cur = dv(&x.sel(&step, &cur, &up));
        }
        let top = x.climb(AH, &dv(&st[8..]), &s.anchor, ANCHORS).1;
        x.eq_if("head.paths", head, &[&cur[..], &top].concat(), &[rho, ah].concat());
        x.eq_if("head.context", head, &[&st[4..8], &st[20..24]].concat(), &[epd, &port].concat());
        x.count("paths to rho and AH");
        let low = x.and(&st[0], 0xffff_ff00);
        let low = x.mul(head, &low);
        let f = x.bits(&shr(&low, 8), 21);
        let (pay, fund, first, last) = (&f[0], &f[1], &f[16], &f[17]);
        let (part, number) = (pay.xor(fund), |b: &[Kv]| b.iter().enumerate().fold(zero(), |s, (k, v)| s.xor(&v.scale(1 << k))));
        x.zero_if("head.mode", pay, &[fund.clone()]);
        let work = head.xor(&part);
        // units
        let fresh = is_zero(x, "unit.first", &part, &gamma);
        x.eq_if("unit.first", &part, &[first.clone()], &[fresh]);
        let single = x.mul(first, last);
        let alone = x.mul(&part, &single);
        let joint = part.xor(&alone);
        let (later, closing, opening) = (x.not(first), x.mul(&joint, last), x.mul(&part, first));
        let later = x.mul(&joint, &later);
        x.zero_if("unit.group", &alone, &st[24..28]);
        x.nonzero_if("unit.group", &joint, &st[24..28]);
        x.eq_if("unit.group", &later, &st[24..28], &gamma);
        let next = x.hash(app(GRP, 0), &[&acc, &st[28..32]]);
        x.eq_if("unit.chain", &closing, &next, &st[24..28]);
        let kept = x.pick(
            &[x.not(&joint), joint.xor(&closing), closing],
            &[[&gamma[..], &acc].concat(), [&st[24..28], &next].concat(), [&z4[..], &nil].concat()],
        );
        (gamma, acc) = (kept[..4].to_vec(), kept[4..].to_vec());
        let linked = x.bit(s.head && st[40..44].iter().any(|v| v.v() != 0));
        let allowed = x.sel(&linked, &z4, &before);
        x.eq_if("unit.note", &part, &st[40..44], &allowed);
        x.zero_if("unit.note", &opening, &[linked]);
        before = x.sel(&part, &before, &st[36..40]);
        // words and digests
        let two = x.bit(cont.v() == 1 && left.v() > 1);
        x.implies("more.two", &two, cont);
        x.zero_if("more.two", &cont.xor(&two), &[&st[4..8], &[left.xor(&x.k(1))]].concat());
        let ci1 = x.add(&ci, &zero(), &part.xor(cont));
        let pair = x.sel(&part, &st[..8], &[&st[36..40], &st[16..20]].concat());
        let w1 = x.hash(app(WORD, 0), &[sigma, &pair[..4], &[zero(), ci.clone()]]);
        let at = x.sel1(&part, &ci1, &i);
        let w2 = x.hash(app(WORD, 0), &[sigma, &pair[4..], &[part.clone(), at]]);
        let second = x.sel(&two, &z4, &w2);
        let a = x.sel(&part, &[&u[..], &w1, &second].concat(), &[&st[1..4], &[zero()], &st[32..36], &w1].concat());
        let mode = pay.xor(&fund.scale(2));
        let t = x.k(app(U, 0)).xor(&mode);
        let u1 = x.call(&t, &some(&[&a]), &[]).1;
        let b = x.sel(fund, &[&st[12..16], &z4].concat(), &[&st[28..32], &st[24..28]].concat());
        let u2 = x.call(&t.xor(&x.k(4)), &some(&[&u1, &b]), &[]).1;
        // the tweak says which places the two digests belong to: (i, ci), head or continuation, and whether a second value
        // follows
        let t = sum(&[&x.k(app(CHI, 0)), &i, &ci.scale(1 << 20), &part.scale(1 << 40), &two.scale(1 << 41)]);
        let absorbed = x.call(&t, &some(&[&chi, &pair]), &[]).1;
        let active = part.xor(cont);
        chi = x.sel(&active, &chi, &absorbed);
        let moved = x.pick(
            &[x.not(&on), head.clone(), cont.clone()],
            &[[&run[..], &d, &u].concat(), [&out[..], &digest, &u2].concat(), [&first_out[..], &d, &u1].concat()],
        );
        (run, d, u) = (moved[..4].to_vec(), moved[4..8].to_vec(), moved[8..].to_vec());
        let from = x.sel1(&part, &left, &number(&f[8..14]));
        let (rest, ok) = x.sub(&from, &active.xor(&two.scale(3)));
        x.eq("more.left", &[ok], &[x.k(1)]);
        left = rest;
        x.below("work.count", &works, 9);
        lay = x.sel1(&part, &lay, &sum(&[&number(&f[16..]), &number(&f[8..14]).scale(1 << 8), &works.scale(1 << 16)]));
        let done = is_zero(x, "part.done", &active, &[left.clone()]);
        x.eq_if("statement.digest", &done.xor(&work), &run, &d);
        let next = x.hash(app(THETA, 0), &[&theta, &u, &[lay.clone()]]);
        theta = x.sel(&done, &theta, &next);
        port = x.pick(&[x.not(head), work.clone()], &[port, st[16..20].to_vec()]);
        let more_work = x.add(&works, &zero(), &work);
        let keep = x.not(&part);
        works = x.mul(&keep, &more_work);
        emitted.push(x.sel(pay, &z4, &w2));
        (i, ci) = (x.add(&i, &zero(), &on), x.add(&ci1, &zero(), &two));
        was_on = on;
        x.count("unit, words and digests");
    }
    let mut level = emitted.clone();
    for j in 0..4 {
        level = level.chunks(six(j) as usize).map(|kids| x.hash(app(G, j as u64), &[&kids.concat()]).to_vec()).collect();
    }
    x.count("g tree");
    let end = [vec![i, ci, works, left, lay], chi, theta, port, gamma, acc, before, run, d, u].concat();
    let root = x.chain_of(SEAL, &[&cx, &start, &end, &level[0]]);
    for k in 0..4 {
        x.c.public(1 + k, &root[k]);
    }
    x.count("context and states");
    let value = |w: &[Kv]| w.iter().map(|v| v.v()).collect::<Vec<u64>>();
    Run {
        state: value(&end),
        emitted: emitted.iter().map(|e| dg(&value(e))).collect(),
        subroot: dg(&value(&level[0])),
        meter: gx.finish(),
    }
}

/// What a block carries for a part.
#[derive(Clone)]
pub struct Part {
    pub lay: u64,
    pub mode: u64,
    /// pub, back, y | lv << 48
    pub small: [u64; 3],
    pub tag: Dg,
    pub signed: [Dg; 2],
    pub bd: Dg,
    pub credits: Vec<Dg>,
    pub g: Dg,
}
/// The parts that a list of statements reduces to, under the key sigma; None if a statement is too short for its outputs.
pub fn parts(xs: &[Vec<u64>], sigma: &Dg) -> Option<Vec<Part>> {
    let (mut i, mut ci, mut w, mut out) = (0, 0, 0, vec![]);
    for x in xs {
        let (mode, omega) = (x.first()? >> 8 & 3, x[0] >> 16 & 63);
        if x.len() < 48 + 8 * (omega as usize / 2) {
            return None;
        }
        if mode == WORK {
            w += 1;
            i += 1;
            continue;
        }
        let z = |o: u64| dg(&x[if o == 0 { 36 } else { 44 + 4 * o as usize }..]);
        out.push(Part {
            lay: x[0] >> 24 & 31 | omega << 8 | w << 16,
            mode,
            small: [x[1], x[2], x[3]],
            tag: dg(&x[12..]),
            signed: [dg(&x[28..]), dg(&x[24..])],
            bd: dg(&x[32..]),
            credits: (0..omega).map(|o| word(sigma, KIND_F, ci + o, &z(o))).collect(),
            g: if mode == PAY { word(sigma, KIND_G, i, &dg(&x[16..])) } else { Z },
        });
        (i, ci, w) = (i + 1 + omega / 2, ci + omega, 0);
    }
    Some(out)
}
/// theta, as validators compute it; None unless each part pays or funds, and has the number of credits that its layout states
pub fn theta(parts: &[Part]) -> Option<Dg> {
    parts.iter().try_fold(nil(), |t, p| {
        if ![PAY, FUND].contains(&p.mode) || p.credits.is_empty() || p.credits.len() as u64 != p.lay >> 8 & 63 {
            return None;
        }
        let u = hw(app(U, p.mode), &cat(&[&p.small, &[0], &p.bd, &p.credits[0]]));
        let u = hw(app(U, p.mode + 4), &cat(&[&u, &if p.mode == FUND { p.signed.concat() } else { p.tag.to_vec() }]));
        let u = p.credits[1..].chunks(2).fold(u, |u, c| hw(app(U, 0), &cat(&[&u, &c.concat()])));
        Some(hw(app(THETA, 0), &cat(&[&t, &u, &[p.lay]])))
    })
}
/// The batch that validators build from its parts; 'cut' lists the parts that the miner cuts.
pub fn batch(parts: &[Part], sigma: Dg, cut: &[usize], index_credits: bool) -> Batch {
    let mut b = Batch { sigma, ..Default::default() };
    for (j, p) in parts.iter().enumerate() {
        let (live, w) = (!cut.contains(&j), (p.lay >> 16) as usize);
        let filed = live && p.mode == PAY;
        let aux = p.bd[0] & 0xffff_ffff | (index_credits as u64 * b.credits.len() as u64) << 32;
        b.entries.push(if filed { Entry { tag: p.tag, rec: p.small[2] | 1 << 54, aux } } else { Entry::default() });
        b.credits.extend(p.credits.iter().map(|c| if live { *c } else { Z }));
        b.state.extend([vec![Z; w], vec![p.g], vec![Z; p.credits.len() / 2]].concat());
        b.mask.extend([vec![false; w], vec![filed], vec![false; p.credits.len() / 2]].concat());
    }
    b
}
/// The slots that read a list of statements, which sit in a tree of 16 under rho, with all anchors listed in order.
pub fn slots(xs: &[Vec<u64>], anchors: &[Dg]) -> (Dg, Dg, Vec<Slot>) {
    let mut levels = vec![(0..16).map(|i| xs.get(i).map_or(Z, |x| statement(x))).collect::<Vec<Dg>>()];
    while levels.last().unwrap().len() > 1 {
        let up = levels.last().unwrap().chunks(2).map(|c| hw(app(SN, 0), &[Z, c[0], c[1]].concat())).collect();
        levels.push(up);
    }
    let ah = Tree::ternary(AH, ANCHORS, anchors[0], (0..).zip(anchors.iter().cloned()).collect());
    let mut out = vec![];
    for (i, x) in xs.iter().enumerate() {
        let at = anchors.iter().position(|a| a[..] == x[8..12]).unwrap_or(0) as u64;
        out.push(Slot {
            head: true,
            block: x[..48].to_vec(),
            digest: levels[0][i],
            rho: (0..4).map(|l| (i >> l & 1 == 1, levels[l][i >> l ^ 1])).collect(),
            anchor: ah.path(at, three),
        });
        out.extend(x[48..].chunks(8).map(|b| Slot { block: b.to_vec(), ..Default::default() }));
    }
    (ah.root(), levels[4][0], out)
}
