//! The fused payment: four actions of either kind, added to a child Act if there is one, and the fee if wanted.

use super::*;

pub const SLOTS: usize = 4;
/// Roots that a child Act may bring: the chunk also holds four new roots and that of the fee.
const KEPT: usize = CH - SLOTS - 1;

#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub enum Use {
    #[default]
    Idle,
    Spend,
    Output,
}

/// A spend opens its note. An output gives au as the note's ak, its rk as psi, and the payee's key in pk.
#[derive(Clone, Default)]
pub struct Slot {
    pub kind: Use,
    pub note: Note,
    pub pk: Dg,
    pub theta: Dg,
    /// For a note of this epoch: the anchor before its stamp, and its path in the stamp's list.
    pub before: Dg,
    pub born: Mem,
    /// The path of the spend's anchor in the Stretch.
    pub lift: Mem,
}

const PAY: S = "Pay PayL PayLL PayA PayAL PayS PayLS PayLLS PayAS PayALS";

impl Lay<'_, '_> {
    pub(super) fn pay(&mut self) {
        if !self.row(PAY, self.start) {
            return;
        }
        let (w, p) = (self.w, self.p);
        let [l, r, stretch] = self.input.clone();
        let m = &mut *self.m;
        let all = m.mask();
        let has_act = m.selector(p.mask("PayA PayAL PayAS PayALS"));
        let has_stretch = m.selector(p.mask("PayS PayLS PayLLS PayAS PayALS"));
        let no_stretch = not(m.c, &has_stretch);
        let live = [m.selector(p.mask("PayL PayLL PayLS PayLLS")), m.selector(p.mask("PayLL PayAL PayLLS PayALS"))];
        let target = m.c.digest(&w.anchor);
        m.eq_if(&has_stretch, &target, stretch.w(1));
        m.eq_if(&has_act, &target, l.w(1));
        let (mut roots, mut gained, mut spent) = (vec![], Kv::default(), Kv::default());
        for (i, s) in w.slots.iter().enumerate() {
            let kind = hot(&m.freely().unary(3, s.kind as usize));
            let (spend, output) = (&kind[1], &kind[2]);
            let n = open_note(m, &s.note, &s.pk);
            m.eq_if(spend, &n.pk, &n.opening[4..8]);
            // LiveOpen, or a child Live
            let (cm, list) = in_list(m, &s.born, TG, DL);
            let born = m.h("st", &[N(&s.before), W(&iw(&[&n.e0])), W(&list)]);
            let (mut state, mut new) = ([&born[..], &[n.e0.clone()]].concat(), spend.clone());
            if i < 2 {
                let child = [&l, &r][i];
                m.eq_if(&live[i], &[&n.nid[..], &[spend.clone()]].concat(), &[child.w(2), &[m.k(1)]].concat());
                state = m.select(&live[i], &state, &[child.w(1), &child.0[1..2]].concat());
                new = new.xor(&live[i]);
            }
            m.eq_if(&new, &cm, &n.cm);
            // LiveShift to the target
            let (fixed, moved) = (m.c.mulk(spend, &no_stretch), m.c.mulk(spend, &has_stretch));
            m.eq_if(&fixed, &state[..4], &target);
            on_stretch(m, &moved, &state[..4], &stretch, Some(&target), &s.lift, 0);
            let e = m.c.mulk(spend, &state[4]);
            let nf = nullifiers(m, &n.mk, &e);
            let (theta, of_spend) = m.hash("sp", &[N(&s.theta), W(&n.nid)]);
            let of_output = m.h("ou", &[W(&theta[..4]), W(&n.opening[..12])]);
            let alpha = m.select(output, &of_spend, &of_output);
            let rk = m.h("rk", &[W(&alpha), W(&n.ak)]);
            m.eq_if(output, &rk, &n.opening[12..]);
            let pad = m.h("pad", &[W(&n.opening)]);
            m.nonzero(&pad);
            let pair = m.select(output, &nf.concat(), &[&n.cm[..], &pad].concat());
            let d = action_root_in(m, &rk, &pair[..4], &pair[4..]);
            roots.extend(gate(m.c, &spend.xor(output), &d));
            let (a, b) = (m.c.mulk(spend, n.v()), m.c.mulk(output, n.v()));
            gained = add(m.c, &gained, &a);
            spent = add(m.c, &spent, &b);
        }
        // the child's list, of one chunk
        let mut kept = w.left[0].words.concat();
        kept.resize(4 * KEPT, 0);
        let (kept, h) = m.hash("ch", &[N(&kept), A::Z(4 * (CH - KEPT))]);
        let head = iw(&[&m.k(ACT)]);
        let (name, empty, no_act) = (m.h("list", &[W(&head), W(&h)]), m.constant(&eps(ACT)), not(m.c, &has_act));
        m.eq_if(&has_act, &name, l.w(2));
        m.eq_if(&no_act, &name, &empty);
        let (before, zero) = (gate(m.c, &has_act, &l.0[1..3]), Kv::default());
        let net = add72(m, [&before[0], &before[1]], [&gained, &zero]);
        let minus = negate72(m, &spent);
        let net = add72(m, [&net[0], &net[1]], [&minus[0], &minus[1]]);
        // FeeJoin, or FeeStart if nothing came before
        let with_fee = m.freely().bit(w.with_fee);
        let (f, cap, lifted) = fee_in(m, &w.fee);
        let max = m.k(MAXV);
        let (left, right) = (add72(m, [&net[0], &net[1]], [&max, &zero]), add(m.c, &lifted, &cap));
        m.eq_if(&with_fee, &left, &[right, zero]);
        let f = gate(m.c, &with_fee, &f);
        // an Act has at least one action, and a Bun without any has vBal = 0
        let first = [&roots[..4], &[has_act.clone()]].concat();
        let some = m.bit(first.iter().any(|x| x.v() != 0));
        let (none, open, one) = (not(m.c, &some), not(m.c, &with_fee), m.k(1));
        m.nonzero_if(&some, &first);
        m.eq_if(&none, &[&roots[..], &[has_act, cap, with_fee.clone()]].concat(), &[zk(4 * SLOTS + 2), vec![one]].concat());
        let list = pack(m, ACT, &[&roots, &kept[..4 * KEPT], &f]);
        let net = gate(m.c, &open, &net);
        let ty = m.k(ACTS).xor(&with_fee.scale(ACTS ^ BUN));
        m.under(all);
        self.out_as(0, Head::of(ty, &[&net[0], &net[1]], [NONE, &target, &list, NONE, NONE]));
    }
}
