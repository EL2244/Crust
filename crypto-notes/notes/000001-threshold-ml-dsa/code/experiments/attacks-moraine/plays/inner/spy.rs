//! The adversary's run of a verifier. It goes on after a failed test, and keeps what it sees.
use super::eng::outer::context::{Ctx, Native, Out};
use super::eng::outer::field::{E, ED};
use super::eng::outer::hash::{CAP0, SALT_WORDS};
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Spy {
    n: Native,
    /// The open loops, each with its iteration.
    open: Vec<(&'static str, usize)>,
    /// What the run adds to the last square root of the opening.
    pub root: [u64; ED],
    /// The tests that failed, each with the sum of its two sides.
    pub gaps: Vec<(&'static str, E)>,
    /// The proof words that calls read, each with its innermost loop.
    pub read: Vec<(&'static str, u64)>,
    /// The loops, each with the range of its words in read.
    pub loops: Vec<(&'static str, usize, usize)>,
    /// For each opened row, the capacity of its first call, lane by lane.
    pub starts: Vec<u64>,
    /// The values and points of the links, and the words that name rows of the key table.
    pub linked: Vec<E>,
    pub drawn: Vec<u64>,
    /// The words that the fold absorbs outside its loops, and the words of the statement.
    pub keyed: Vec<u64>,
    pub stated: BTreeMap<usize, u64>,
}
impl Spy {
    fn top(&self) -> &'static str {
        self.open.last().map_or("", |x| x.0)
    }
    fn note(&mut self, gap: E, what: &'static str) {
        if !gap.is_zero() {
            self.gaps.push((what, gap))
        }
    }
    /// The gap of the named test, which is zero if it passed.
    pub fn gap(&self, what: &str) -> E {
        self.gaps.iter().find(|g| g.0 == what).map_or(E::ZERO, |g| g.1)
    }
    /// The first word and the count of words of each loop with this name.
    pub fn spans(&self, name: &str) -> Vec<(usize, usize)> {
        let named = self.loops.iter().filter(|l| l.0 == name);
        named.map(|l| (self.read[l.1].1 as usize, l.2 - l.1)).collect()
    }
}
impl Ctx for Spy {
    type V = E;
    const NATIVE: bool = true;
    fn c(&self, e: E) -> E {
        e
    }
    fn add(&self, a: &E, b: &E) -> E {
        *a + *b
    }
    fn scale(&self, a: &E, e: E) -> E {
        self.n.scale(a, e)
    }
    fn val(&self, a: &E) -> E {
        *a
    }
    fn limbs(&self, a: &E) -> [E; ED] {
        self.n.limbs(a)
    }
    fn hint_k(&mut self, v: u64) -> E {
        E::from_k(v)
    }
    fn hint_e(&mut self, v: E) -> E {
        if self.top() == "link absorb" {
            self.linked.push(v)
        }
        if self.open.ends_with(&[("ladder", 0), ("step", 62), ("k", 0)]) { v + E(self.root) } else { v }
    }
    fn mul(&mut self, a: &E, b: &E) -> E {
        *a * *b
    }
    fn assert_mul(&mut self, a: &E, b: &E, c: &E, what: &'static str) {
        self.note(*a * *b + *c, what)
    }
    fn put_group(&mut self, _: &[E], _: &[E], _: &E) {}
    fn partials(&self, a: &[E], b: &[E]) -> Vec<E> {
        self.n.partials(a, b)
    }
    fn check(&mut self, ok: bool, what: &'static str) {
        self.note(E::from_k((!ok).into()), what)
    }
    fn assert_zero(&mut self, a: &E, what: &'static str) {
        self.note(*a, what)
    }
    fn assert_zero_k(&mut self, a: &E, what: &'static str) {
        self.note(*a, what)
    }
    fn each<R>(&mut self, site: &'static str, n: usize, mut f: impl FnMut(&mut Self, usize) -> R) -> Vec<R> {
        let from = self.read.len();
        let mut one = |i| {
            self.open.push((site, i));
            let r = f(self, i);
            self.open.pop();
            r
        };
        let out = (0..n).map(&mut one).collect();
        self.loops.push((site, from, self.read.len()));
        out
    }
    fn par_each<R: Send>(
        &mut self,
        site: &'static str,
        n: usize,
        f: impl Fn(&mut Self, usize) -> R + Sync,
    ) -> Vec<R> {
        self.each(site, n, f)
    }
    fn set_salt(&mut self, salt: [E; SALT_WORDS]) {
        self.n.set_salt(salt)
    }
    fn salt(&self) -> Option<&[E; SALT_WORDS]> {
        self.n.salt()
    }
    fn open_call(&mut self) -> usize {
        self.n.open_call()
    }
    fn slot_free(&mut self, id: usize, i: usize, v: u64) -> E {
        self.read.push((self.top(), v));
        self.n.slot_free(id, i, v)
    }
    fn slot_fix(&mut self, id: usize, i: usize, v: &E) {
        if i >= CAP0 && (self.top() == "leaf" || self.open.ends_with(&[("leaf", 0), ("call", 0)])) {
            self.starts.push(v.0[0])
        }
        if i < CAP0 && self.top() == "fold" {
            self.keyed.push(v.0[0])
        }
        self.n.slot_fix(id, i, v)
    }
    fn run_call(&mut self, id: usize) -> Out<E> {
        self.n.run_call(id)
    }
    fn and(&mut self, a: &E, b: &E) -> E {
        if self.top() == "key table query" {
            self.drawn.push(a.0[0])
        }
        self.n.and(a, b)
    }
    fn and_wires(&mut self, a: &E, b: &E) -> [E; 3] {
        self.n.and_wires(a, b)
    }
    fn stmt_word(&mut self, i: usize, v: u64) -> E {
        self.stated.insert(i, v);
        E::from_k(v)
    }
}
