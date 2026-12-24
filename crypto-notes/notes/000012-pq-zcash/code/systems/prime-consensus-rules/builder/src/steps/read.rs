//! The fused read: RangeOpen, TreeDown, TreeOpen and ClearExtend over many epochs of one Range.
//! A service reads free words and outputs a Seg. A wallet reads its note's nullifiers and outputs a Live.

use super::trees::range_open;
use super::*;

/// The evidence for one epoch.
#[derive(Clone, Default)]
pub struct Epoch {
    pub tree: Hd,
    /// The Tree's path in the Range.
    pub up: Up,
    /// The levels of the descent, from the top.
    pub levels: Vec<([Dg; 4], usize)>,
    pub bank: Hd,
    pub cell: Cell,
    /// The word that a service shows absent.
    pub word: Dg,
}

#[derive(Clone, Default)]
pub struct Read {
    pub epochs: Vec<Epoch>,
    /// The bank that holds the note's commitment, in the first epoch.
    pub birth: Epoch,
    /// Whether the child Live stands at the last anchor of its epoch.
    pub cross: bool,
    /// Whether the output is a Bag of the Range, the new object and words of the child Bag.
    pub into_bag: bool,
}

/// TreeDown as often as the levels say, and TreeOpen.
fn bank_of(m: &mut Mux, tree: &Head, w: &Epoch, downs: usize) -> Head {
    let (q, leaf) = m.hash("bk", &[W(&tree.0[1..2]), N(&w.bank[2..4]), A::Z(1), W(&tree.0[4..16]), N(&hw(&w.bank, 3))]);
    let used = w.levels.len() / LV;
    let (mut x, mut tops) = (leaf, vec![]);
    for g in 0..downs {
        let levels = if g < used { &w.levels[(used - 1 - g) * LV..] } else { &[] };
        x = tree_up(m, &x, levels);
        tops.push(x.to_vec());
    }
    let top = m.pick(used.max(1) - 1, &tops).0;
    m.eq(&top, tree.w(3));
    Head::of(m.k(BANK), &[&q[0], &q[1], &q[2]], [&q[4..8], &q[8..12], &q[12..16], &q[16..], NONE])
}

impl Lay<'_, '_> {
    pub(super) fn read(&mut self) {
        if !self.row("ReadOpen ReadExtend SyncOpen SyncExtend", self.start) {
            return;
        }
        let (w, p) = (&self.w.read, self.p);
        let [slots, deep, downs] = p.reads;
        let [range, before, _] = self.input.clone();
        let m = &mut *self.m;
        let (all, wallet, service) = (m.mask(), p.mask("SyncOpen SyncExtend"), p.mask("ReadOpen ReadExtend"));
        let (own, one) = (m.selector(wallet), m.k(1));
        let extends = m.selector(p.mask("ReadExtend"));
        let note = note_start(m, &self.w.note);
        let first_epoch = m.computed(&[w.epochs.first().map_or(0, |y| y.tree[1])]);
        let (first_epoch, s0) = m.hash("s0", &[N(&first_epoch), A::Z(3)]);
        let mut chain = m.select(&extends, &s0, before.w(2));
        let done = m.freely().unary(slots, w.epochs.len().clamp(1, slots) - 1);
        let (mut states, mut first): (Vec<Vec<Kv>>, _) = (vec![], None);
        let idle = Epoch::default();
        for i in 0..slots {
            // an idle slot repeats the last epoch, and nothing reads it
            let y = w.epochs.get(i).or(w.epochs.last()).unwrap_or(&idle);
            let tree = range_open(m, TREE, &range, &y.tree, &y.up, deep);
            let bank = bank_of(m, &tree, y, downs);
            m.at_most(bank.n(0), ELAST - 1);
            let message = if m.chosen(wallet) { [val(&note.mk), nw(y.tree[1])] } else { [val(&dv(&chain)), y.word] };
            let message = [m.computed(&message[0][..1]), message.concat()[1..].to_vec()].concat();
            let (q, digest) = m.hash_either(&own, ["sq", "nf"], &[N(&message)]);
            m.under(wallet);
            m.eq(&q, &[&note.mk[..], &iw(&[bank.n(0)])].concat());
            m.under(service);
            m.eq(&q[..4], &chain);
            m.under(all);
            let x = m.select(&own, &q[4..], &digest);
            absent(m, &bank, &x, &y.cell);
            if i > 0 {
                let live = not(m.c, &done[i - 1]);
                m.eq_if(&live, &[bank.w(0), &bank.0[1..2]].concat(), &states[i - 1][..5]);
            }
            let next = add(m.c, bank.n(0), &one);
            states.push([bank.w(1), &[next], &digest].concat());
            chain = digest.to_vec();
            first = first.or(Some((tree, bank)));
        }
        let end = pick(m.c, &hot(&done), &states);
        let (tree, bank) = first.unwrap();
        m.eq1(&first_epoch[0], bank.n(0));
        let at = m.pos();
        // OldLiveOpen, on the bank of the first epoch that holds cm
        m.under(p.mask("SyncOpen"));
        let home = bank_of(m, &tree, &w.birth, downs);
        m.at_most(home.n(1), DEEPEST);
        m.at_most(home.n(2), u32::MAX as u64);
        let (cm, name) = in_bank(m, &self.w.member);
        m.eq(&[&cm[..], &name, &[note.e0.clone()]].concat(), &[&note.cm[..], home.w(3), &bank.0[1..2]].concat());
        // LiveExtend or LiveCross
        m.at(p.mask("SyncExtend"), at);
        m.eq(&[&note.nid[..], &bank.0[1..2]].concat(), &[before.w(2), &before.0[1..2]].concat());
        let cross = m.bit(w.cross);
        let straight = not(m.c, &cross);
        let entry = m.h("ep", &[W(before.w(1)), W(&iw(&[&states[0][4]]))]);
        m.eq_if(&cross, &entry, bank.w(1));
        m.eq_if(&straight, before.w(1), bank.w(0));
        m.under(p.mask("ReadExtend"));
        m.eq(&[bank.w(0), &bank.0[1..2]].concat(), &[before.w(1), &before.0[2..3]].concat());
        m.at(all, m.top().max(at));
        let begin = m.select(&extends, &[bank.w(0), &bank.0[1..2]].concat(), &[before.w(0), &before.0[1..2]].concat());
        let seg = Head::of(m.k(SEG), &[&begin[4], &end[4]], [&begin[..4], &end[..4], &end[5..], NONE, NONE]);
        let live = Head::of(m.k(LIVE), &[&end[4]], [NONE, &end[..4], &note.nid, NONE, NONE]);
        let object = m.select(&own, &seg.0, &live.0);
        let root = m.h("hd", &[W(&object)]);
        let offered: Vec<Vec<Kv>> = std::iter::once(zk(4)).chain((0..5).map(|i| self.bag.w(i).to_vec())).collect();
        let kept: Vec<Vec<Kv>> = self.w.picks[2..].iter().map(|at| m.freely().pick(*at, &offered).0).collect();
        let bag = Head::of(m.k(BAG), &[], [&self.roots[0], &root, &kept[0], &kept[1], &kept[2]]);
        let into_bag = m.freely().bit(w.into_bag);
        let out = m.select(&into_bag, &object, &bag.0);
        self.out_as(0, Head(out));
    }
}
