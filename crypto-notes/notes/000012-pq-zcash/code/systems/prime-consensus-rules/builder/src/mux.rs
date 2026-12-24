//! Many steps in one circuit. The steps share one bank of hash calls, and a hidden one-hot selector picks the step.
//!
//! A program is run twice. The first pass runs every step natively, to learn which tag each step uses at each place of
//! the bank and what the chosen step hashes there. The second lays the bank and then ties each step's wires to it, under
//! that step's selector. A condition that holds for all steps of the circuit needs no selector.

use prime_rows::gadgets::*;
use prime_rows::hash::compress;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::panic::Location;

/// A set of steps, one bit each.
pub type Mask = u128;

thread_local! {
    /// File and line of each condition that failed in this thread's last runs.
    pub static FAILED: RefCell<Vec<(&'static str, u32)>> = Default::default();
    /// File and line of each condition that the chosen step tested.
    pub static TESTED: RefCell<BTreeSet<(&'static str, u32)>> = Default::default();
    /// For tests: the place of a hash call into which the prover puts another word than the wire holds, which word, and
    /// whether a run has come to it.
    pub static UNWIRED: Cell<Option<((&'static str, u32), Loose, bool)>> = Default::default();
    /// For tests: words that the prover of the chosen step writes in place of others.
    pub static SWAPS: RefCell<Vec<Swap>> = Default::default();
    /// The challenges of the last multiset test.
    pub static COINS: Cell<Option<[F; 2]>> = Default::default();
    /// For tests: the number of a choice of the chosen step that the prover makes otherwise, and by how much.
    pub static OTHERWISE: Cell<Option<(usize, usize)>> = Default::default();
    /// The choices that the chosen step made in the last pass: whether each was free to change the output.
    pub static CHOICES: RefCell<Vec<bool>> = Default::default();
}

/// A word of the message, the key of a first block, or the key of a later block.
#[derive(Clone, Copy, PartialEq)]
pub enum Loose {
    Message,
    Tag,
    Chain,
}

/// The label is a tag, for the words hashed under it, at one place or at any. "key" stands for the keys of calls,
/// "added" for the first word added to a sum, "route" for the route of a word and "padding" for a word called 0.
#[derive(Clone, Copy)]
pub struct Swap {
    pub label: S,
    pub at: Option<usize>,
    pub from: Dg,
    pub to: Dg,
}

#[derive(Clone, Copy, PartialEq)]
enum Key {
    Tag(Dg),
    Previous,
    Free(Dg),
}

struct Use {
    mask: Mask,
    key: Key,
    lf: u64,
    path: bool,
}

/// Key and message wires, digest, and side bit of one call.
type Call = ([Kv; 12], Dv, Kv);

pub struct Mux<'a> {
    pub c: &'a mut Cx,
    /// Whether the circuit's blocks have adders. Without them, small numbers are compared and added bit by bit.
    pub adders: bool,
    laying: bool,
    free: bool,
    unwired: bool,
    all: Mask,
    active: Mask,
    mask: Mask,
    pos: usize,
    top: usize,
    last: Dg,
    plan: Vec<Vec<Use>>,
    values: Vec<Option<(Dg, [u64; 8], u64)>>,
    calls: Vec<Call>,
    selectors: Vec<Kv>,
    sums: BTreeMap<Mask, Kv>,
    pending: BTreeMap<Mask, (Vec<Kv>, Vec<Fv>)>,
}

/// Lays a program of n steps, of which number "step" is chosen. Gives its result and the number of calls that each step uses.
pub fn run(c: &mut Cx, n: usize, step: usize, inputs: &[Dv], program: &dyn Fn(&mut Mux, &[Dv]) -> Dv) -> (Dv, Vec<usize>) {
    let mut native = Cx::native();
    let plain: Vec<Dv> = inputs.iter().map(|x| native.cd(&val(x))).collect();
    let mut first = Mux::new(&mut native, n, step, false);
    program(&mut first, &plain);
    let (plan, values) = (first.plan, first.values);
    let uses = (0..n).map(|k| plan.iter().flatten().filter(|u| u.mask >> k & 1 == 1).count()).collect();
    let selectors = hot(&unary(c, n, step));
    let mut second = Mux::new(c, n, step, true);
    second.selectors = selectors;
    for (uses, value) in plan.iter().zip(values) {
        second.lay_call(uses, value);
    }
    let root = program(&mut second, inputs);
    second.flush();
    (root, uses)
}

/// The first pass alone.
pub fn plan(n: usize, step: usize, inputs: &[Dv], program: &dyn Fn(&mut Mux, &[Dv]) -> Dv) {
    program(&mut Mux::new(&mut Cx::native(), n, step, false), inputs);
}

impl<'a> Mux<'a> {
    fn new(c: &'a mut Cx, n: usize, step: usize, laying: bool) -> Mux<'a> {
        assert!(step < n && n < 128);
        CHOICES.take();
        let all = (1 << n) - 1;
        Mux {
            c,
            adders: true,
            laying,
            free: false,
            unwired: false,
            all,
            active: 1 << step,
            mask: all,
            pos: 0,
            top: 0,
            last: Z,
            plan: vec![],
            values: vec![],
            calls: vec![],
            selectors: vec![],
            sums: Default::default(),
            pending: Default::default(),
        }
    }

    /// One call of the bank: its key and length follow the selector.
    fn lay_call(&mut self, uses: &[Use], value: Option<(Dg, [u64; 8], u64)>) {
        let union = |f: &dyn Fn(&Use) -> bool| uses.iter().filter(|u| f(u)).fold(0, |s, u| s | u.mask);
        let previous = union(&|u| u.key == Key::Previous);
        let free = union(&|u| matches!(u.key, Key::Free(_)));
        let path = union(&|u| u.path);
        let (idle, full) = (cv("idle"), lf(0, 8));
        let mut tags: BTreeMap<Dg, Mask> = BTreeMap::new();
        let mut lengths: BTreeMap<u64, Mask> = BTreeMap::new();
        for u in uses {
            if let Key::Tag(t) = u.key {
                *tags.entry(t).or_default() |= u.mask;
            }
            if u.lf != full {
                *lengths.entry(u.lf).or_default() |= u.mask;
            }
        }
        let mut key = self.c.cd(&idle);
        for (t, mask) in tags {
            let s = self.selector(mask);
            for i in 0..4 {
                key[i].acc(&s.scale(t[i] ^ idle[i]));
            }
        }
        let mut length = self.k(full);
        for (l, mask) in lengths {
            length.acc(&self.selector(mask).scale(l ^ full));
        }
        let (k, m, side) = value.unwrap_or((idle, [0; 8], 0));
        let before = self.calls.last().map_or(Dv::default(), |x| x.1.clone());
        let side = if path > 0 { self.c.bit(side == 1) } else { Kv::default() };
        let select = (path > 0).then(|| (&before, self.selector(path).scale(12).xor(&side.scale(60))));
        let wired = if previous | free == 0 { Some(&key) } else { (previous == self.all).then_some(&before) };
        let inputs = std::array::from_fn(|j| match wired {
            _ if j >= 4 => In::New(m[j - 4]),
            Some(w) => In::Wire(&w[j]),
            None => In::New(k[j]),
        });
        let (wires, digest) = self.c.compress(&Kv::default(), &length, &inputs, select);
        if wired.is_none() {
            self.mask = self.all & !(previous | free);
            self.eq(&wires[..4], &key);
            self.mask = previous;
            self.eq(&wires[..4], &before);
            self.mask = self.all;
        }
        self.calls.push((wires, digest, side));
    }

    /// Selectors are one-hot, so eight equations of disjoint sets of steps share a row.
    fn flush(&mut self) {
        let mut groups: Vec<(Mask, Kv, Vec<Fv>)> = vec![];
        for (mask, (words, mut elements)) in std::mem::take(&mut self.pending) {
            elements.extend(words.chunks(3).map(pk3));
            groups.push((mask, self.selector(mask), elements));
        }
        while !groups.is_empty() {
            groups.sort_by_key(|g| (std::cmp::Reverse(g.2.len()), g.0));
            let (mut used, mut row) = (0, vec![]);
            for (i, g) in groups.iter().enumerate() {
                if g.0 & used == 0 && row.len() < 8 {
                    used |= g.0;
                    row.push(i);
                }
            }
            let n = row.iter().map(|i| groups[*i].2.len()).min().unwrap();
            for _ in 0..n {
                let terms: Vec<Fv> = row.iter().map(|i| groups[*i].2.pop().unwrap()).collect();
                let pairs: Vec<_> = row.iter().zip(&terms).map(|(i, x)| (groups[*i].1.f(), x)).collect();
                self.c.dot_is(&pairs, &Fv::default());
            }
            groups.retain(|g| !g.2.is_empty());
        }
    }

    /// What follows belongs to these steps, and its calls start at this place of the bank.
    pub fn at(&mut self, mask: Mask, pos: usize) {
        self.mask = mask;
        self.pos = pos;
    }
    /// What follows belongs to these steps; the place stays.
    pub fn under(&mut self, mask: Mask) {
        self.mask = mask;
    }
    pub fn mask(&self) -> Mask {
        self.mask
    }
    pub fn all(&self) -> Mask {
        self.all
    }
    pub fn pos(&self) -> usize {
        self.pos
    }
    /// The first place that no step has used.
    pub fn top(&self) -> usize {
        self.top
    }
    /// Whether the chosen step is among these.
    pub fn chosen(&self, mask: Mask) -> bool {
        mask & self.active != 0
    }
    /// Whether the chosen step is among the current ones.
    pub fn on(&self) -> bool {
        self.chosen(self.mask)
    }
    pub fn k(&self, v: u64) -> Kv {
        self.c.ck(v)
    }
    pub fn constant(&self, d: &Dg) -> Dv {
        self.c.cd(d)
    }

    /// The wire that is 1 if the chosen step is in the mask.
    pub fn selector(&mut self, mask: Mask) -> Kv {
        if !self.laying || mask == 0 || mask == self.all {
            return self.k(self.chosen(mask) as u64);
        }
        if mask.count_ones() == 1 {
            return self.selectors[mask.trailing_zeros() as usize].clone();
        }
        if let Some(x) = self.sums.get(&mask) {
            return x.clone();
        }
        let mut sum = Kv::default();
        for (k, s) in self.selectors.iter().enumerate() {
            if mask >> k & 1 == 1 {
                sum.acc(s);
            }
        }
        let w = self.fresh(&sum);
        self.sums.insert(mask, w.clone());
        w
    }

    /// A new word equal to a long sum of wires.
    pub fn fresh(&mut self, x: &Kv) -> Kv {
        let w = self.c.word(x.v());
        self.c.eqk(&w, x);
        w
    }

    #[track_caller]
    pub fn note(&self, holds: bool) {
        if self.on() {
            let l = Location::caller();
            TESTED.with_borrow_mut(|v| v.insert((l.file(), l.line())));
            if !holds {
                FAILED.with_borrow_mut(|v| v.push((l.file(), l.line())));
            }
        }
    }

    /// a = b, for the current steps.
    #[track_caller]
    pub fn eq(&mut self, a: &[Kv], b: &[Kv]) {
        assert!(a.len() == b.len());
        if !self.laying || self.mask == 0 {
            return;
        }
        self.note(vals(a) == vals(b));
        if self.mask == self.all {
            for (x, y) in a.iter().zip(b) {
                self.c.eqk(x, y);
            }
        } else {
            self.pending.entry(self.mask).or_default().0.extend(xor(a, b));
        }
    }
    #[track_caller]
    pub fn eq1(&mut self, a: &Kv, b: &Kv) {
        self.eq(&[a.clone()], &[b.clone()]);
    }
    #[track_caller]
    pub fn zero(&mut self, a: &[Kv]) {
        self.eq(a, &zk(a.len()));
    }
    #[track_caller]
    pub fn eq_field(&mut self, a: &Fv, b: &Fv) {
        if !self.laying || self.mask == 0 {
            return;
        }
        self.note(a.v == b.v);
        if self.mask == self.all {
            self.c.eq(a, b);
        } else {
            self.pending.entry(self.mask).or_default().1.push(a.add(b));
        }
    }
    /// Notes the rows that f lays as one condition.
    #[track_caller]
    pub fn rows(&mut self, f: impl FnOnce(&mut Cx)) {
        let was = std::mem::replace(&mut self.c.ok, true);
        f(self.c);
        self.note(self.c.ok);
        self.c.ok &= was;
    }
    /// g times the selector of the current steps.
    pub fn gated(&mut self, g: &Kv) -> Kv {
        if self.mask == self.all {
            return g.clone();
        }
        let s = self.selector(self.mask);
        self.c.mulk(&s, g)
    }
    /// a = b if g is not 0, for the current steps.
    #[track_caller]
    pub fn eq_if(&mut self, g: &Kv, a: &[Kv], b: &[Kv]) {
        if !self.laying || self.mask == 0 {
            return;
        }
        self.note(g.v() == 0 || vals(a) == vals(b));
        let g = self.gated(g);
        tie(self.c, &g, a, b);
    }
    /// x <= y.
    #[track_caller]
    pub fn le(&mut self, x: &Kv, y: &Kv) {
        let g = gt(self.c, x, y);
        self.zero(&[g]);
    }
    #[track_caller]
    pub fn at_most(&mut self, x: &Kv, y: u64) {
        if !self.adders {
            let above = self.above(x, &self.k(y), 64 - y.leading_zeros() as usize);
            return self.zero(&[above]);
        }
        let y = self.k(y);
        self.le(x, &y);
    }
    /// The n bits of x, which must have no more.
    #[track_caller]
    fn bits(&mut self, x: &Kv, n: usize) -> Vec<Kv> {
        let bits: Vec<Kv> = (0..n).map(|i| self.bit(x.v() >> i & 1 == 1)).collect();
        let mut sum = Kv::default();
        for (i, b) in bits.iter().enumerate() {
            sum.acc(&b.scale(1 << i));
        }
        self.eq1(&sum, x);
        bits
    }
    /// The bit x > y, for numbers of at most n bits.
    #[track_caller]
    pub fn above(&mut self, x: &Kv, y: &Kv, n: usize) -> Kv {
        if self.adders {
            return gt(self.c, x, y);
        }
        let (a, b) = (self.bits(x, n), self.bits(y, n));
        a.iter().zip(&b).fold(Kv::default(), |g, (a, b)| self.c.mulk(&a.xor(b), &g.xor(a)).xor(&g))
    }
    /// x + y, for numbers of at most n bits.
    #[track_caller]
    pub fn sum(&mut self, x: &Kv, y: &Kv, n: usize) -> Kv {
        if self.adders {
            return add(self.c, x, y);
        }
        let (a, b) = (self.bits(x, n), self.bits(y, n));
        let (mut carry, mut carries) = (Kv::default(), Kv::default());
        for (i, (a, b)) in a.iter().zip(&b).enumerate() {
            carry = self.c.mulk(&a.xor(&carry), &b.xor(&carry)).xor(&carry);
            carries.acc(&carry.scale(2 << i));
        }
        self.fresh(&x.xor(y).xor(&carries))
    }
    /// The word x is not 0.
    #[track_caller]
    pub fn nonzero(&mut self, x: &[Kv]) {
        let one = self.c.cf(F::ONE);
        if self.mask != self.all {
            let t = nz(self.c, x);
            return self.eq_field(&t, &one);
        }
        let at = x.iter().position(|y| y.v() != 0);
        self.note(!self.laying || at.is_some());
        let inverse: Vec<Kv> = (0..x.len()).map(|i| self.c.word(if Some(i) == at { kinv(x[i].v()) } else { 0 })).collect();
        self.c.dot_is(&inverse.iter().zip(x).map(|(a, b)| (a.f(), b.f())).collect::<Vec<_>>(), &one);
    }
    /// x is not 0 if the bit g is set.
    #[track_caller]
    pub fn nonzero_if(&mut self, g: &Kv, x: &[Kv]) {
        let t = nz(self.c, x).add(&self.c.cf(F::ONE));
        let t = self.c.mul_add(g.f(), &t, &Fv::default());
        self.eq_field(&t, &Fv::default());
    }
    /// y if the bit b is set, else x.
    pub fn select(&mut self, b: &Kv, x: &[Kv], y: &[Kv]) -> Vec<Kv> {
        xor(x, &gate(self.c, b, &xor(x, y)))
    }
    /// One of n values that the prover chooses.
    fn choice(&mut self, n: usize, at: usize) -> usize {
        let free = std::mem::take(&mut self.free);
        if !self.on() {
            return at;
        }
        let number = CHOICES.with_borrow_mut(|v| {
            v.push(free);
            v.len() - 1
        });
        OTHERWISE.get().filter(|x| x.0 == number).map_or(at, |x| (at + x.1) % n)
    }
    /// The next choice is one that the tables leave to the prover, so the output may depend on it.
    pub fn freely(&mut self) -> &mut Self {
        self.free = true;
        self
    }
    /// The words, which the prover has computed and the caller must tie to wires.
    pub fn computed(&mut self, words: &[u64]) -> Vec<u64> {
        words.iter().map(|x| x ^ self.choice(2, 0) as u64).collect()
    }
    /// What a cheating prover writes in place of the word x.
    pub fn swapped(&self, label: &str, at: usize, x: &[u64]) -> Option<Dg> {
        let fits = |s: &&Swap| self.on() && s.label == label && s.from == x && s.at.is_none_or(|i| i == at);
        SWAPS.with_borrow(|v| v.iter().find(fits).map(|s| s.to))
    }
    pub fn bit(&mut self, v: bool) -> Kv {
        let v = self.choice(2, v as usize);
        self.c.bit(v == 1)
    }
    /// n bits that rise from 0 to 1 at place "at".
    pub fn unary(&mut self, n: usize, at: usize) -> Vec<Kv> {
        let at = self.choice(n, at);
        unary(self.c, n, at)
    }
    /// Item number "at", and the rising bits that pick it.
    pub fn pick(&mut self, at: usize, items: &[Vec<Kv>]) -> (Vec<Kv>, Vec<Kv>) {
        let u = self.unary(items.len(), at.min(items.len() - 1));
        (pick(self.c, &hot(&u), items), u)
    }

    #[track_caller]
    fn call(&mut self, (tag, block): (S, usize), key: Key, lf: u64, message: &[In], side: Option<u64>) -> Call {
        let p = self.pos;
        self.pos += 1;
        self.top = self.top.max(self.pos);
        if self.laying {
            let call = self.calls[p].clone();
            for j in 0..8 {
                match message.get(j) {
                    Some(In::New(_)) => (),
                    Some(In::Wire(x)) => self.eq1(&call.0[4 + j], x),
                    _ => self.zero(&call.0[4 + j..5 + j]),
                }
            }
            return call;
        }
        let mut k = match key {
            Key::Tag(k) | Key::Free(k) => self.swapped("key", 0, &k).unwrap_or(k),
            Key::Previous => self.last,
        };
        let mut m: [u64; 8] = std::array::from_fn(|j| match message.get(j) {
            Some(In::New(x)) => *x,
            Some(In::Wire(x)) => x.v(),
            _ => 0,
        });
        for (i, x) in m.chunks_mut(4).enumerate() {
            if let Some(y) = self.swapped(tag, 2 * block + i, x) {
                x.copy_from_slice(&y);
            }
        }
        let l = Location::caller();
        if let Some((place, loose, _)) = UNWIRED.get().filter(|x| self.on() && !self.unwired && x.0 == (l.file(), l.line())) {
            let word = match loose {
                Loose::Message => (0..8).find(|j| !matches!(message.get(*j), Some(In::New(_)))).map(|j| &mut m[j]),
                _ => ((key == Key::Previous) == (loose == Loose::Chain)).then_some(&mut k[0]),
            };
            if let Some(x) = word {
                *x ^= 1;
                self.unwired = true;
                UNWIRED.set(Some((place, loose, true)));
            }
        }
        self.last = compress(&k, &m, 0, lf);
        if self.plan.len() <= p {
            self.plan.resize_with(p + 1, Vec::new);
            self.values.resize(p + 1, None);
        }
        assert!(self.mask != 0 && self.plan[p].iter().all(|u| u.mask & self.mask == 0), "one step uses a call twice");
        self.plan[p].push(Use { mask: self.mask, key, lf, path: side.is_some() });
        if self.on() {
            self.values[p] = Some((k, m, side.unwrap_or(0)));
        }
        let wires = std::array::from_fn(|j| self.k(if j < 4 { k[j] } else { m[j - 4] }));
        (wires, self.c.cd(&self.last), self.k(side.unwrap_or(0)))
    }

    /// The tagged hash: message wires and digest.
    #[track_caller]
    pub fn hash(&mut self, tag: S, parts: &[A]) -> (Vec<Kv>, Dv) {
        let message = ins(parts);
        let n = message.len();
        assert!(n <= 120);
        let (mut wires, mut digest) = (vec![], Dv::default());
        for (i, block) in message.chunks(8).enumerate() {
            let key = if i == 0 { Key::Tag(cv(tag)) } else { Key::Previous };
            let call = self.call((tag, i), key, lf(i, n), block, None);
            wires.extend_from_slice(&call.0[4..]);
            digest = call.1;
        }
        wires.truncate(n);
        (wires, digest)
    }
    /// The digest alone.
    #[track_caller]
    pub fn h(&mut self, tag: S, parts: &[A]) -> Dv {
        self.hash(tag, parts).1
    }
    /// The hash of two words under the first tag or, if the bit is set, the second.
    #[track_caller]
    pub fn hash_either(&mut self, b: &Kv, tags: [S; 2], parts: &[A]) -> (Vec<Kv>, Dv) {
        let [t0, t1] = tags.map(cv);
        let key: Vec<Kv> = (0..4).map(|i| self.k(t0[i]).xor(&b.scale(t0[i] ^ t1[i]))).collect();
        let call = self.call((tags[0], 0), Key::Free(val(&dv(&key))), lf(0, 8), &ins(parts), None);
        self.eq(&call.0[..4], &key);
        (call.0[4..].to_vec(), call.1)
    }
    /// n steps up a binary tree from x, which is the digest of the call just made. Gives all nodes and the side bits.
    pub fn climb(&mut self, tag: S, x: &Dv, path: &[(u64, Dg)], n: usize) -> (Vec<Vec<Kv>>, Vec<Kv>) {
        let (mut nodes, mut sides) = (vec![x.to_vec()], vec![]);
        for i in 0..n {
            let (side, sibling) = path.get(i).copied().unwrap_or_default();
            let message = if side == 1 { [sibling, self.last] } else { [self.last, sibling] }.concat();
            let call = self.call((tag, 0), Key::Tag(cv(tag)), lf(0, 8), &ins(&[N(&message)]), Some(side & 1));
            nodes.push(call.1.to_vec());
            sides.push(call.2);
        }
        (nodes, sides)
    }
}
