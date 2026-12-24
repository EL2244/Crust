//! Openings of names, routes and the multiset test, as parts of a step.

use crate::mux::Mux;
use crate::names::*;
use crate::trace;
use prime_rows::field::kmul;
pub use prime_rows::gadgets::{
    add, dv, gate, gt, hot, iw, kinv, not, num, pick, pk3, sub, unary, val, vals, xor, zk, Cx, Dv, Fv, Kv, A,
    A::{N, W},
    F, S,
};

/// The wires of a header: type, three integers, five words.
#[derive(Clone)]
pub struct Head(pub Vec<Kv>);

impl Head {
    pub fn ty(&self) -> &Kv {
        &self.0[0]
    }
    pub fn n(&self, i: usize) -> &Kv {
        &self.0[1 + i]
    }
    pub fn w(&self, i: usize) -> &[Kv] {
        &self.0[4 + 4 * i..8 + 4 * i]
    }
    /// A header from its type, at most three integers and five words, each filled with zeros.
    pub fn of(ty: Kv, n: &[&Kv], words: [&[Kv]; 5]) -> Head {
        let mut v = vec![ty];
        v.extend(iw(n).into_iter().take(3));
        for x in words {
            let end = v.len() + 4;
            v.extend_from_slice(x);
            v.resize(end, Kv::default());
        }
        Head(v)
    }
}

/// Room for two lists: groups of 2^group chunks, which either list may take, and the greatest depth of a list.
#[derive(Clone, Copy, Debug)]
pub struct Room {
    pub group: usize,
    pub groups: usize,
    pub depth: usize,
}

impl Room {
    /// Words in a group.
    pub fn words(&self) -> usize {
        CH << self.group
    }
    /// Most groups in one list.
    fn most(&self) -> usize {
        1 << (self.depth - self.group)
    }
    /// Whether two lists of these lengths fit.
    pub fn fits(&self, a: usize, b: usize) -> bool {
        let [a, b] = [a, b].map(|n| n.div_ceil(self.words()).max(1));
        a <= self.most() && b <= self.most() && a + b <= self.groups
    }
    /// Whether two lists fit however this many words are divided between them.
    pub fn always_fits(&self, total: usize) -> bool {
        total <= self.most() * self.words() && total / self.words() + 2 <= self.groups
    }
    /// Hash calls that opening both lists takes.
    pub fn calls(&self) -> usize {
        self.groups * ((9 << self.group) - 1) + 2 * self.most()
    }
}

/// Two lists opened whole: their names, every place, and for each group the bit that it belongs to the second list.
pub struct Opened {
    pub names: [Dv; 2],
    pub words: Vec<Kv>,
    pub second: Vec<Kv>,
}

fn one_chunk(m: &mut Mux, words: &[Dg]) -> (Vec<Kv>, Dv) {
    let mut v = words.concat();
    v.resize(4 * CH, 0);
    m.hash("ch", &[N(&v)])
}

/// A full tree over the leaves. Gives the leftmost node above each level, and its right child.
fn grow(m: &mut Mux, tag: S, mut level: Vec<Dv>) -> (Vec<Dv>, Vec<Dv>) {
    let (mut left, mut right) = (vec![level[0].clone()], vec![]);
    while level.len() > 1 {
        right.push(level[1].clone());
        level = level.chunks(2).map(|p| m.h(tag, &[W(&p[0]), W(&p[1])])).collect();
        left.push(level[0].clone());
    }
    (left, right)
}

/// 2^d chunks from the words, and the tree over them.
fn subtree(m: &mut Mux, words: &[Dg], d: usize) -> (Vec<Kv>, Vec<Dv>, Vec<Dv>) {
    let (mut wires, mut leaves) = (vec![], vec![]);
    for j in 0..1 << d {
        let (w, h) = one_chunk(m, words.chunks(CH).nth(j).unwrap_or(&[]));
        wires.extend(w);
        leaves.push(h);
    }
    let (left, right) = grow(m, "nd", leaves);
    (wires, left, right)
}

/// Opens two lists of one kind. The first takes groups from the left end of the room, the second from the right.
pub fn open_lists(m: &mut Mux, room: Room, kind: &Kv, lists: &[List; 2]) -> Opened {
    let (n, most, size) = (room.groups, room.most(), room.words());
    assert!(2 <= n && n <= 2 * most);
    let (low, high) = (n.saturating_sub(most).max(1), most.min(n - 1));
    let cut = lists[0].words.len().div_ceil(size).clamp(low, high);
    let u = m.unary(high - low + 1, cut - low);
    let second: Vec<Kv> = (0..n).map(|j| if j < low { Kv::default() } else { u[(j - low).min(high - low)].clone() }).collect();
    let (mut words, mut groups) = (vec![], vec![]);
    for j in 0..n {
        let part = if j < cut { lists[0].words.chunks(size).nth(j) } else { lists[1].words.chunks(size).nth(n - 1 - j) };
        let (w, left, right) = subtree(m, part.unwrap_or(&[]), room.group);
        words.extend(w);
        groups.push((left, right));
    }
    let void = m.constant(&em(room.group));
    let names = [0, 1].map(|side| {
        let leaves = (0..most).map(|j| {
            let at = if side == 0 { j } else { (n - 1).wrapping_sub(j) };
            let (always, never) = if side == 0 { (at < low, at >= high) } else { (at >= high && at < n, at < low || at >= n) };
            if never {
                return void.clone();
            }
            let root = &groups[at].0[room.group];
            if always {
                return root.clone();
            }
            let mine = if side == 0 { not(m.c, &second[at]) } else { second[at].clone() };
            dv(&m.select(&mine, &void, root))
        });
        let leaves = leaves.collect();
        let (left, right) = grow(m, "nd", leaves);
        let first = &groups[side * (n - 1)];
        let left: Vec<Vec<Kv>> = first.0[..room.group].iter().chain(&left).map(|x| x.to_vec()).collect();
        let (root, u) = m.freely().pick(lists[side].depth, &left);
        for (h, x) in first.1.iter().chain(&right).enumerate() {
            let e = m.constant(&em(h));
            m.eq_if(&u[h], x, &e);
        }
        let head = iw(&[kind, &num(&hot(&u))]);
        m.h("list", &[W(&head), W(&root)])
    });
    Opened { names, words, second }
}

/// A bank opened whole: every place, cell by cell, and its name.
pub fn open_bank(m: &mut Mux, cells: &Cells) -> (Vec<Kv>, Dv) {
    let (mut words, mut roots) = (vec![], vec![]);
    for j in 0..1 << CB {
        let (w, left, _) = subtree(m, cells.cell(j), CD);
        words.extend(w);
        roots.push(left[CD].clone());
    }
    (words, grow(m, "bn", roots).0[CB].clone())
}

/// The name of a list of one chunk that holds these wires and then zeros.
pub fn pack(m: &mut Mux, kind: u64, words: &[&[Kv]]) -> Dv {
    let v = words.concat();
    let h = m.h("ch", &[W(&v), A::Z(4 * CH - v.len())]);
    let head = iw(&[&m.k(kind)]);
    m.h("list", &[W(&head), W(&h)])
}

/// A nonzero word and the digest of a chunk that holds it.
fn place(m: &mut Mux, p: &Mem) -> (Vec<Kv>, Dv) {
    let (wires, h) = one_chunk(m, &p.ch);
    let x = m.pick(p.at, &wires.chunks(4).map(|x| x.to_vec()).collect::<Vec<_>>()).0;
    (x, h)
}

/// (x, N): x lies by a path in the list N, of depth at most "deep". The caller tests that x is not 0.
pub fn in_list(m: &mut Mux, p: &Mem, kind: u64, deep: usize) -> (Vec<Kv>, Dv) {
    let (x, h) = place(m, p);
    let nodes = m.climb("nd", &h, &p.up, deep).0;
    let (root, u) = m.freely().pick(p.up.len(), &nodes);
    let head = iw(&[&m.k(kind), &num(&hot(&u))]);
    (x, m.h("list", &[W(&head), W(&root)]))
}

/// (x, M): x lies by a path in the name M of anchors, through at most DJ joins.
pub fn in_anchors(m: &mut Mux, p: &Mem, deep: usize) -> (Vec<Kv>, Vec<Kv>) {
    let (x, list) = in_list(m, p, ANC, deep);
    let nodes = m.climb("jn", &list, &p.jn, DJ).0;
    (x, m.pick(p.jn.len(), &nodes).0)
}

/// (x, B): x lies by a path in the bank B.
pub fn in_bank(m: &mut Mux, p: &Mem) -> (Vec<Kv>, Vec<Kv>) {
    let (x, h) = place(m, p);
    let cell = dv(&m.climb("nd", &h, &p.up, CD).0[CD]);
    (x, m.climb("bn", &cell, &p.jn, CB).0[CB].clone())
}

/// The anchor a starts the Stretch or is one of its anchors or, if "end" allows it, equals the target. Needs g = 1.
pub fn on_stretch(m: &mut Mux, g: &Kv, a: &[Kv], stretch: &Head, end: Option<&[Kv]>, p: &Mem, deep: usize) {
    let (x, name) = in_anchors(m, p, deep);
    let mut ways = vec![[xor(a, stretch.w(0)), zk(4)].concat(), [xor(a, &x), xor(&name, stretch.w(2))].concat()];
    ways.extend(end.map(|t| [xor(a, t), zk(4)].concat()));
    let at = ways.iter().position(|w| w.iter().all(|y| y.v() == 0)).unwrap_or(1);
    let (rest, u) = m.pick(at, &ways);
    m.eq_if(g, &rest, &zk(8));
    let by_path = m.c.mulk(g, &hot(&u)[1]);
    m.nonzero_if(&by_path, &x);
}

/// 2^d, for d at most 32.
pub fn power(m: &mut Mux, d: &Kv) -> Kv {
    let bits: Vec<Kv> = (0..6).map(|i| m.bit(d.v() >> i & 1 == 1)).collect();
    let (mut sum, mut p) = (Kv::default(), m.k(1));
    for (i, b) in bits.iter().enumerate() {
        sum.acc(&b.scale(1 << i));
        let factor = m.k(1).xor(&b.scale(1 << (1 << i) | 1));
        p = if i == 0 { factor } else { m.c.mulk(&p, &factor) };
    }
    m.eq1(&sum, d);
    m.eq_if(&bits[5], &bits[..5], &zk(5));
    p
}

/// The mask of all bits below the power of two p: in K, it is (p + 1) / (X + 1).
pub fn below(m: &Mux, p: &Kv) -> Kv {
    p.xor(&m.k(1)).scale(kinv(3))
}

/// The routes of the words under R0, three to a row.
pub fn routes(m: &mut Mux, r0: &[Kv], words: &[Kv]) -> Vec<Kv> {
    let by = [r0[0].clone(), r0[3].scale(8), r0[2].scale(8), r0[1].xor(&r0[3]).scale(8)].map(|x| m.fresh(&x));
    let key = val(&dv(r0));
    let mut out = vec![];
    for three in words.chunks(12) {
        let of = |x: Dg| m.swapped("route", 0, &x).map_or(route(&key, &x), |y| y[0]);
        let y: Vec<u64> = three.chunks(4).map(|x| of(val(&dv(x)))).collect();
        let y: Vec<Kv> = y.iter().map(|y| m.c.word(*y)).collect();
        let limbs: Vec<Fv> = (0..4).map(|i| pk3(&three.chunks(4).map(|x| x[i].clone()).collect::<Vec<_>>())).collect();
        m.rows(|c| c.dot_is(&by.iter().map(|r| r.f()).zip(&limbs).collect::<Vec<_>>(), &pk3(&y)));
        out.extend(y);
    }
    out
}

/// Each nonzero word has (route AND mask) = want, where want gives the value for each place.
/// The mask and the wanted values are multiplied by the selector, so the test is void for other steps.
pub fn routed_to(m: &mut Mux, r0: &[Kv], words: &[Kv], mask: &Kv, want: &dyn Fn(usize) -> Kv) {
    let mask = m.gated(mask);
    let mask = m.fresh(&mask);
    let mut gaps = vec![];
    for (i, y) in routes(m, r0, words).iter().enumerate() {
        gaps.push(m.c.and(y, &mask).xor(&want(i)));
    }
    for (gap, x) in gaps.iter().zip(words.chunks(4)) {
        m.rows(|c| c.enforce(gap.f(), &pk3(&x[..3]), &Fv::default()));
    }
    for (gap, x) in gaps.chunks(3).zip(words.chunks(12)) {
        let top: Vec<Fv> = x.chunks(4).zip([F::ONE, F::Y, F::Y2]).map(|(x, u)| x[3].f().scale(u)).collect();
        m.rows(|c| c.dot_is(&gap.iter().map(|g| g.f()).zip(&top).collect::<Vec<_>>(), &Fv::default()));
    }
}

/// The same test without adders, on n bits from the place "depth" up. The words come in runs of one length, and want gives
/// the bit for a run and a place. For each nonzero word and place, (dual route) + (odd want) has the form u^2 + u.
pub fn traced_to(m: &mut Mux, r0: &[Kv], words: &[Kv], depth: &Kv, n: usize, run: usize, want: &dyn Fn(usize, usize) -> Kv) {
    let at = hot(&m.unary(DEEPEST as usize + 1, depth.v().min(DEEPEST) as usize));
    m.eq1(&num(&at), depth);
    let (one, units) = (m.k(1), [F::ONE, F::Y, F::Y2]);
    // a word that is 1 if the value is not 0
    let used: Vec<bool> = words.chunks(4).map(vals).map(|x| x != Z && m.swapped("padding", 0, &x).is_none()).collect();
    let used: Vec<Kv> = used.iter().map(|z| m.c.word(*z as u64)).collect();
    for (z, x) in used.chunks(3).zip(words.chunks(12)) {
        let unused: Vec<Kv> = z.iter().map(|z| z.xor(&one)).collect();
        let top: Vec<Fv> = x.chunks(4).zip(units).map(|(x, u)| x[3].f().scale(u)).collect();
        for (z, x) in unused.iter().zip(x.chunks(4)) {
            m.rows(|c| c.enforce(z.f(), &pk3(&x[..3]), &Fv::default()));
        }
        m.rows(|c| c.dot_is(&unused.iter().map(|g| g.f()).zip(&top).collect::<Vec<_>>(), &Fv::default()));
    }
    for place in 0..n {
        let mut dual = Kv::default();
        for (j, h) in at.iter().enumerate() {
            dual.acc(&h.scale(trace::dual(j + place)));
        }
        let dual = m.fresh(&dual);
        let dual = m.gated(&dual);
        let by = [r0[0].clone(), r0[3].scale(8), r0[2].scale(8), r0[1].xor(&r0[3]).scale(8)].map(|x| m.c.mulk(&dual, &x));
        for (i, (x, z)) in words.chunks(4 * run).zip(used.chunks(run)).enumerate() {
            let bit = want(i, place);
            for (x, z) in x.chunks(12).zip(z.chunks(3)) {
                let odd: Vec<Kv> = z.iter().map(|z| z.scale(trace::odd())).collect();
                let value = |k: usize| (0..4).fold(kmul(bit.v(), odd[k].v()), |s, j| s ^ kmul(by[j].v(), x[4 * k + j].v()));
                let u: Vec<Kv> = (0..z.len()).map(|k| m.c.word(trace::root(value(k)))).collect();
                let mut right: Vec<Fv> = (0..4).map(|j| pk3(&x.chunks(4).map(|x| x[j].clone()).collect::<Vec<_>>())).collect();
                right.push(pk3(&odd));
                right.extend(u.iter().zip(units).map(|(u, unit)| u.f().scale(unit)));
                let left = by.iter().chain([&bit]).chain(&u).map(|x| x.f());
                m.rows(|c| c.dot_is(&left.zip(&right).collect::<Vec<_>>(), &pk3(&u)));
            }
        }
    }
}

/// The two challenges of N2, from the proof key, the step, the children and the names and words that are compared.
pub fn challenges(m: &mut Mux, context: &[&[Kv]; 6], names: [&[Kv]; 5]) -> [Fv; 2] {
    let context = m.h("cx", &context.map(W));
    let a = m.h("zeta", &[W(&context), W(&names.concat())]);
    let b = m.h("z2", &[W(&a)]);
    let coins = [pk3(&a[..3]), pk3(&b[..3])];
    crate::mux::COINS.set(Some([coins[0].v, coins[1].v]));
    coins
}

/// The product of 1 + a lo(x) + b hi(x) over the words.
pub fn product(m: &mut Mux, [a, b]: &[Fv; 2], words: &[Kv]) -> Fv {
    let one = m.c.cf(F::ONE);
    let mut p: Option<Fv> = None;
    for x in words.chunks(4) {
        let lo = pk3(&x[..3]);
        let factor = m.c.dot([(a, &lo), (b, x[3].f())], &one);
        p = Some(match p {
            None => factor,
            Some(p) => m.c.mul_add(&p, &factor, &Fv::default()),
        });
    }
    p.unwrap_or(one)
}

/// Abs(x): x is not 0, has the bank's prefix, and its cell does not hold it.
pub fn absent(m: &mut Mux, bank: &Head, x: &[Kv], cell: &Cell) {
    m.nonzero(x);
    let (words, left, _) = subtree(m, &cell.words, CD);
    let (nodes, sides) = m.climb("bn", &left[CD], &cell.up, CB);
    m.eq(&nodes[CB], bank.w(3));
    let p = power(m, bank.n(1));
    let low = below(m, &p);
    let kept = m.c.and(bank.n(2), &low);
    m.eq1(&kept, bank.n(2));
    let mut number = Kv::default();
    for (i, b) in sides.iter().enumerate() {
        number.acc(&b.scale(1 << i));
    }
    let shifted = m.c.mulk(&number, &p);
    let (y, mask) = (routes(m, bank.w(2), x).remove(0), below(m, &p.scale(1 << CB)));
    let y = m.c.and(&y, &mask);
    m.eq1(&y, &bank.n(2).xor(&shifted));
    for u in words.chunks(4) {
        m.nonzero(&xor(u, x));
    }
}

/// H_bk of a bank's header.
pub fn leaf_of(m: &mut Mux, bank: &Head) -> Dv {
    m.h("bk", &[W(&bank.0[1..4]), A::Z(1), W(&bank.0[4..20])])
}

/// A tick: n is not the empty list, and the anchor moves on.
pub fn tick_in(m: &mut Mux, a: &[Kv], e: &Kv, n: &[Kv]) -> Dv {
    let empty = m.constant(&eps(TG));
    m.nonzero(&xor(n, &empty));
    m.h("st", &[W(a), W(&iw(&[e])), W(n)])
}

/// One TreeDown read upwards: from the word below to the root LV levels up. Levels are listed from the top.
pub fn tree_up(m: &mut Mux, below: &[Kv], levels: &[([Dg; 4], usize)]) -> Dv {
    let mut x = dv(below);
    for i in (0..LV).rev() {
        let (four, at) = levels.get(i).copied().unwrap_or(([val(&x); 4], 0));
        let (u, h) = m.hash("bt", &[N(&four.concat())]);
        let picked = m.pick(at, &u.chunks(4).map(|x| x.to_vec()).collect::<Vec<_>>()).0;
        m.eq(&picked, &x);
        x = h;
    }
    x
}

/// The wires of NoteStart.
pub struct NoteWires {
    pub ak: Vec<Kv>,
    pub pk: Dv,
    /// rcm, pk, v, psi as hashed into cm.
    pub opening: Vec<Kv>,
    pub cm: Dv,
    pub e0: Kv,
    pub nid: Dv,
    pub mk: Dv,
}

impl NoteWires {
    pub fn v(&self) -> &Kv {
        &self.opening[8]
    }
}

/// NoteStart, except that the pk under cm is a free word, which the caller ties to "pk".
pub fn open_note(m: &mut Mux, note: &Note, pk: &Dg) -> NoteWires {
    let (keys, own) = m.hash("pk", &[N(&note.ak), N(&note.nk)]);
    let (opening, cm) = m.hash("cm", &[N(&note.rcm), N(pk), N(&[note.v]), A::Z(3), N(&note.psi)]);
    let (id, nid) = m.hash("nid", &[W(&cm), N(&[note.e0]), A::Z(3)]);
    let mk = m.h("mk", &[W(&opening[..4]), W(&keys[4..]), W(&nid)]);
    m.at_most(&opening[8], MAXV);
    m.at_most(&id[4], ELAST);
    m.nonzero(&cm);
    NoteWires { ak: keys[..4].to_vec(), pk: own, opening, cm, e0: id[4].clone(), nid, mk }
}

/// NoteStart.
pub fn note_start(m: &mut Mux, note: &Note) -> NoteWires {
    let pk = m.computed(&note.pk());
    let w = open_note(m, note, pk[..].try_into().unwrap());
    m.eq(&w.pk, &w.opening[4..8]);
    w
}

/// The nonzero nullifier for epoch e.
pub fn nullifier(m: &mut Mux, mk: &[Kv], e: &Kv) -> Dv {
    let nf = m.h("nf", &[W(mk), W(&iw(&[e]))]);
    m.nonzero(&nf);
    nf
}

/// The nullifiers for e < ELAST and e + 1.
pub fn nullifiers(m: &mut Mux, mk: &[Kv], e: &Kv) -> [Dv; 2] {
    let one = m.k(1);
    let next = add(m.c, e, &one);
    m.at_most(e, ELAST - 1);
    [e, &next].map(|x| nullifier(m, mk, x))
}

/// The root d, with the pair in the order that a free bit gives.
pub fn action_root_in(m: &mut Mux, rk: &[Kv], p: &[Kv], q: &[Kv]) -> Dv {
    let b = m.freely().bit(sorted(vec![val(&dv(p)), val(&dv(q))])[0] != val(&dv(p)));
    let swap = gate(m.c, &b, &xor(p, q));
    m.h("dg", &[W(rk), W(&xor(p, &swap)), W(&xor(q, &swap))])
}

/// The root f, the cap feemax, and vBal + MAX.
pub fn fee_in(m: &mut Mux, w: &Fee) -> (Dv, Kv, Kv) {
    let (note, r) = m.hash("fb", &[N(&w.pk), N(&w.rcm)]);
    let (cap, x) = m.hash("fm", &[N(&[w.feemax]), A::Z(3), W(&r)]);
    let fcw = m.h("fcw", &[W(&x), N(&w.au)]);
    let (fee, vbal, max) = (m.c.word(w.fee), m.c.word(w.vbal), m.k(MAXV));
    let (rest, lifted) = (sub(m.c, &cap[0], &fee), add(m.c, &vbal, &max));
    m.le(&fee, &cap[0]);
    m.le(&cap[0], &max);
    m.at_most(&lifted, 2 * MAXV);
    let (g, rcm) = m.hash("cg", &[W(&note[4..]), N(&[w.e]), A::Z(3)]);
    m.at_most(&g[4], ELAST);
    let change = m.h("cm", &[W(&rcm), W(&note[..4]), W(&iw(&[&rest])), W(&fcw)]);
    m.nonzero(&change);
    let f = m.h("fee", &[W(&fcw), W(&iw(&[&fee])), W(&change), W(&iw(&[&vbal])), W(&g[4..])]);
    (f, cap[0].clone(), lifted)
}

/// The sum of two numbers modulo 2^72, each a low word and a high byte.
pub fn add72(m: &mut Mux, x: [&Kv; 2], y: [&Kv; 2]) -> [Kv; 2] {
    let (lo, carry, _) = m.c.alu(x[0], y[0], &Kv::default());
    let hi = m.c.alu(x[1], y[1], &carry).0;
    let byte = m.k(255);
    [lo, m.c.and(&hi, &byte)]
}

/// -v modulo 2^72.
pub fn negate72(m: &mut Mux, v: &Kv) -> [Kv; 2] {
    let (ones, one) = (m.k(!0), m.k(1));
    let (lo, carry, _) = m.c.alu(&Kv::default(), &v.xor(&ones), &one);
    [lo, carry.xor(&one).scale(255)]
}
