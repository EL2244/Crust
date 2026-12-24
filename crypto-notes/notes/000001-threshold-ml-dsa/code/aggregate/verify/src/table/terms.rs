//! Term lists and the prefix of a key (outer proof, section 6). A "type" is a table of the stack.

use crate::Error;
use crate::field::E;
use alloc::vec::Vec;

/// A template: entries (sel, r, c, e), strictly rising and not zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Template<const D: usize> {
    pub rb: u32,
    pub entries: Vec<(u8, u8, u8, E<D>)>,
}

/// The pairs (r0 + sr i, c0 + sc i) of a row instance and a column instance, for i < len.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
    pub r0: u64,
    pub sr: u64,
    pub c0: u64,
    pub sc: u64,
    pub len: u64,
}

/// A term: table, template, run and coefficient.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term<const D: usize> {
    pub ty: u32,
    pub tpl: u32,
    pub run: Run,
    pub coef: E<D>,
}

/// The column bits, row bits and rb of a table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeDims {
    pub mu: u32,
    pub m: u32,
    pub rb: u32,
}

/// A term list with the stack's sizes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms<const D: usize> {
    pub mu_max: u32,
    pub m_max: u32,
    pub lty: u32,
    pub types: Vec<TypeDims>,
    pub templates: Vec<Template<D>>,
    pub terms: Vec<Term<D>>,
}

pub(crate) fn sort_keys<const N: usize>(v: &mut Vec<[u64; N]>) {
    v.sort_unstable()
}

/// The limbs of a value, filled with zero to four.
pub(crate) fn four<const D: usize>(e: E<D>) -> [u64; 4] {
    [e.0[0], e.0[1], e.0[2], if D > 3 { e.0[3] } else { 0 }]
}
pub(crate) fn from_four<const D: usize>(w: [u64; 4]) -> E<D> {
    let mut e = E::ZERO;
    e.0[0] = w[0];
    e.0[1] = w[1];
    e.0[2] = w[2];
    if D > 3 {
        e.0[3] = w[3]
    }
    e
}

/// A term as the words that order it.
pub(crate) type Key = [u64; 11];

pub(crate) fn term_key<const D: usize>(t: &Term<D>) -> Key {
    let (r, e) = (t.run, four(t.coef));
    [t.ty as u64, t.tpl as u64, r.r0, r.sr, r.c0, r.sc, r.len, e[0], e[1], e[2], e[3]]
}
/// Whether a comes strictly before b.
fn before(a: &Key, b: &Key) -> bool {
    let mut i = 0;
    while i < 10 && a[i] == b[i] {
        i += 1
    }
    a[i] < b[i]
}
/// Whether start + step (len - 1) lies below 2^bits, with no overflow.
fn ends_below(start: u64, step: u64, len: u64, bits: u32) -> bool {
    match step.checked_mul(len - 1) {
        Some(x) => x < 1u64 << bits && start < (1u64 << bits) - x,
        None => false,
    }
}

impl<const D: usize> Template<D> {
    fn formed(&self) -> bool {
        if !(self.rb == 5 || self.rb == 6) || self.entries.is_empty() {
            return false;
        }
        let mut least = 0u32;
        for i in 0..self.entries.len() {
            let (sel, r, c, e) = self.entries[i];
            if sel >= 4 || (r as u32) >= 1 << self.rb || c >= 64 || e.is_zero() {
                return false;
            }
            let at = 4096 * sel as u32 + 64 * r as u32 + c as u32;
            if at < least {
                return false;
            }
            least = at + 1;
        }
        true
    }
}

impl<const D: usize> Terms<D> {
    fn types_formed(&self) -> bool {
        for i in 0..self.types.len() {
            let t = self.types[i];
            if t.mu > self.mu_max || t.m > self.m_max || t.mu < 6 || t.m < t.rb || !(t.rb == 5 || t.rb == 6) {
                return false;
            }
        }
        true
    }
    /// Each template is well formed, with at most 2^22 entries in all.
    fn templates_formed(&self) -> bool {
        let mut room: usize = 1 << 22;
        for j in 0..self.templates.len() {
            let tp = &self.templates[j];
            if !tp.formed() || tp.entries.len() > room {
                return false;
            }
            room -= tp.entries.len();
        }
        true
    }
    /// The term names a table and a template that fit, and its run lies inside the table.
    fn term_formed(&self, t: &Term<D>) -> bool {
        if t.ty as usize >= self.types.len() || t.tpl as usize >= self.templates.len() {
            return false;
        }
        let (ty, r) = (self.types[t.ty as usize], t.run);
        if self.templates[t.tpl as usize].rb != ty.rb || t.coef.is_zero() {
            return false;
        }
        if r.len == 0 || ((r.sr == 0 && r.sc == 0) != (r.len == 1)) {
            return false;
        }
        ends_below(r.r0, r.sr, r.len, ty.m - ty.rb) && ends_below(r.c0, r.sc, r.len, ty.mu - 6)
    }
    /// The terms rise strictly and stand for at most 2^30 pairs and 2^26 entries.
    fn terms_formed(&self) -> bool {
        let (mut pairs, mut expanded) = (1u64 << 30, 1u64 << 26);
        for i in 0..self.terms.len() {
            let t = &self.terms[i];
            if !self.term_formed(t) || t.run.len > pairs {
                return false;
            }
            if i > 0 && !before(&term_key(&self.terms[i - 1]), &term_key(t)) {
                return false;
            }
            let entries = t.run.len * self.templates[t.tpl as usize].entries.len() as u64;
            if entries > expanded {
                return false;
            }
            pairs -= t.run.len;
            expanded -= entries;
        }
        true
    }
    /// Refuses a list that is not well formed.
    pub fn check_form(&self) -> Result<(), Error> {
        if self.lty > 16
            || self.mu_max > 29
            || self.m_max > 30
            || self.m_max < 6
            || self.types.len() != 1usize << self.lty
            || self.terms.len() > 1 << 22
            || !self.types_formed()
            || !self.templates_formed()
            || !self.terms_formed()
        {
            return Err(Error::Encoding);
        }
        Ok(())
    }
}

/// The prefix of a key: sizes, parameter sets, and the kind and layout of each table.
#[derive(Clone, Debug)]
pub struct Prefix<K> {
    pub ed: u64,
    pub hw: u64,
    pub mu_max: u64,
    pub m_max: u64,
    pub lty: u64,
    pub kinds: Vec<K>,
    pub codes: Vec<(u64, [u64; 8])>,
}
/// A prefix that holds where the words of each parameter set start and end.
pub type PlacedPrefix = Prefix<(usize, usize)>;
