//! Tab at the accumulator's point (outer proof, section 8). The point has fixed coordinates, so an aggregate
//! carries the free ones alone, and only the terms of tables 8 and above have weight.

use crate::E;
use crate::Error;
use crate::layout::Stack;
use crate::systems::ED;
use crate::systems::pinned::table_point;
use crate::table::terms::Template;
use crate::table::terms::Term;
use crate::table::terms::Terms;
use crate::table::terms::TypeDims;
use alloc::vec::Vec;

/// The free column coordinates, but for the largest classes.
const COLS: usize = 19;
/// The free row coordinates.
pub(crate) const ROWS: usize = 18;
/// The free bits of the table's number.
const TYPE_BITS: usize = 3;
/// The tables of the inner proof, from table 8 on.
const TABLES: usize = 6;
/// The words that an aggregate carries.
pub(crate) const ACC_WORDS: usize = words(COLS);
/// The same for this many free column coordinates.
pub(crate) const fn words(cols: usize) -> usize {
    ED * (cols + ROWS + 2 + TYPE_BITS + 1)
}
/// CZ.
pub(crate) const fn columns(ln: u8) -> usize {
    if ln > 10 { ln as usize + 9 } else { COLS }
}
/// The label of the point of the test at loading.
const TIE_TAG: &[u8] = b"aggregate/table-parts";

fn coordinates(st: Stack) -> usize {
    st.mu_max + st.m_max + 2 + st.lty
}
/// The constant at coordinate k. None if it is free.
fn constant(st: Stack, cols: usize, k: usize) -> Option<u64> {
    let (rows, top) = (st.mu_max, st.mu_max + st.m_max);
    if k >= top + 2 + TYPE_BITS {
        Some(1)
    } else if (cols <= k && k < rows) || (rows + ROWS <= k && k < top) {
        Some(0)
    } else {
        None
    }
}
/// Appends element i of the carried words, or zeros.
fn carry(out: &mut Vec<u64>, carried: &[u64], i: usize) {
    if i < carried.len() / ED {
        out.extend_from_slice(&carried[ED * i..ED * (i + 1)])
    } else {
        out.extend_from_slice(&[0; ED])
    }
}
pub(crate) fn expand(st: Stack, carried: &[u64]) -> Vec<u64> {
    expand_at(st, COLS, carried)
}
/// The accumulator as the statement holds it.
pub(crate) fn expand_at(st: Stack, cols: usize, carried: &[u64]) -> Vec<u64> {
    let (n, mut out, mut next) = (coordinates(st), Vec::new(), 0);
    for i in 0..n {
        match constant(st, cols, n - 1 - i) {
            Some(x) => out.extend_from_slice(&[x, 0, 0, 0]),
            None => {
                carry(&mut out, carried, next);
                next += 1
            }
        }
    }
    carry(&mut out, carried, next);
    out
}

const FIRST: u32 = 1 << TYPE_BITS;
/// The tables from 8 on, cut to the free coordinates. It refuses a table of the inner proof that is larger.
fn cut_types(t: &Terms<ED>, cols: u32) -> Result<Vec<TypeDims>, Error> {
    let mut out = Vec::new();
    for i in FIRST as usize..t.types.len() {
        let d = t.types[i];
        if i < FIRST as usize + TABLES && (d.mu > cols || d.m > ROWS as u32) {
            return Err(Error::Encoding);
        }
        out.push(TypeDims { mu: d.mu.min(cols), m: d.m.min(ROWS as u32), rb: d.rb })
    }
    Ok(out)
}
/// Whether a term is kept. No stride is negative, so a run that starts outside stays outside.
fn weighs(t: &Terms<ED>, cols: usize, x: &Term<ED>) -> bool {
    let rb = if (x.ty as usize) < t.types.len() { t.types[x.ty as usize].rb } else { 0 };
    x.ty >= FIRST && x.run.r0 >> (ROWS as u32 - rb) == 0 && x.run.c0 >> (cols - 6) == 0
}
/// Some for each template that a kept term names.
fn used(t: &Terms<ED>, cols: usize) -> Result<Vec<Option<u32>>, Error> {
    let mut place = alloc::vec![None; t.templates.len()];
    for i in 0..t.terms.len() {
        if weighs(t, cols, &t.terms[i]) {
            let old = t.terms[i].tpl as usize;
            if old >= place.len() {
                return Err(Error::Encoding);
            }
            place[old] = Some(0)
        }
    }
    Ok(place)
}
/// The templates in use. It writes the new numbers into "place".
fn placed(t: &Terms<ED>, place: &mut [Option<u32>]) -> Vec<Template<ED>> {
    let mut out = Vec::new();
    for j in 0..t.templates.len() {
        if place[j].is_some() {
            place[j] = Some(out.len() as u32);
            out.push(t.templates[j].clone())
        }
    }
    out
}
fn kept(t: &Terms<ED>, cols: usize, place: &[Option<u32>]) -> Result<Vec<Term<ED>>, Error> {
    let mut out = Vec::new();
    for i in 0..t.terms.len() {
        let x = &t.terms[i];
        if weighs(t, cols, x) {
            let found = if (x.tpl as usize) < place.len() { place[x.tpl as usize] } else { None };
            let Some(tpl) = found else {
                return Err(Error::Encoding);
            };
            out.push(Term { ty: x.ty - FIRST, tpl, run: x.run, coef: x.coef })
        }
    }
    Ok(out)
}

/// The terms with weight, as a list over the free coordinates.
pub(crate) struct Accumulator {
    stack: Stack,
    cols: usize,
    terms: Terms<ED>,
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    plan: Option<crate::fast::Plan<ED>>,
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    memory: crate::fast::Pool<crate::fast::Scratch>,
}
impl Accumulator {
    pub(crate) fn new(t: &Terms<ED>, stack: Stack) -> Result<Self, Error> {
        Self::at(t, stack, COLS)
    }
    /// The part of a well-formed list.
    pub(crate) fn at(t: &Terms<ED>, stack: Stack, cols: usize) -> Result<Self, Error> {
        t.check_form()?;
        if stack.mu_max < cols || stack.m_max < ROWS || stack.lty != TYPE_BITS + 1 {
            return Err(Error::Encoding);
        }
        let types = cut_types(t, cols as u32)?;
        let mut place = used(t, cols)?;
        let templates = placed(t, &mut place);
        let terms = kept(t, cols, &place)?;
        let out =
            Terms { mu_max: cols as u32, m_max: ROWS as u32, lty: TYPE_BITS as u32, types, templates, terms };
        out.check_form()?;
        Ok(Self {
            stack,
            cols,
            #[cfg(all(target_arch = "x86_64", feature = "vector"))]
            plan: crate::fast::planned().then(|| crate::fast::Plan::new(&out, |_| true)).flatten(),
            #[cfg(all(target_arch = "x86_64", feature = "vector"))]
            memory: Default::default(),
            terms: out,
        })
    }
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    fn planned(&self, free: &[E<ED>]) -> Option<E<ED>> {
        let plan = self.plan.as_ref()?;
        let v = self.memory.with(|m| plan.eval_planned(free, m))?;
        Some(v)
    }
    #[cfg(not(all(target_arch = "x86_64", feature = "vector")))]
    fn planned(&self, _: &[E<ED>]) -> Option<E<ED>> {
        None
    }
    fn free(&self, p: &[E<ED>]) -> Vec<E<ED>> {
        let mut kept = Vec::new();
        for k in 0..p.len().min(coordinates(self.stack)) {
            if constant(self.stack, self.cols, k).is_none() {
                kept.push(p[k])
            }
        }
        kept
    }
    /// Tab at a point of the stack. The fixed coordinates are not read: the check itself writes them into the
    /// statement.
    pub(crate) fn value(&self, p: &[E<ED>]) -> Result<E<ED>, Error> {
        if p.len() != coordinates(self.stack) {
            return Err(Error::Encoding);
        }
        let free = self.free(p);
        match self.planned(&free) {
            Some(v) => Ok(v),
            None => self.terms.eval(&free),
        }
    }
    /// The point with the constants put in.
    fn put(&self, drawn: &[E<ED>]) -> Vec<E<ED>> {
        let mut p = Vec::new();
        for k in 0..drawn.len() {
            p.push(match constant(self.stack, self.cols, k) {
                Some(c) => E([c, 0, 0, 0]),
                None => drawn[k],
            })
        }
        p
    }
    /// The test at loading: the part and its plan give the value of the whole list at a point drawn from the
    /// key.
    pub(crate) fn test(&self, whole: &Terms<ED>, key: &[u64]) -> Option<()> {
        let p = self.put(&table_point::<ED>(key, coordinates(self.stack), TIE_TAG));
        let want = whole.eval(&p).ok()?;
        let listed = self.terms.eval(&self.free(&p)).ok()?;
        if listed != want {
            return None;
        }
        (self.value(&p).ok()? == want).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::table::tests::spoilt;

    /// Each of the two paths alone is spoilt.
    #[test]
    fn the_test_sees_each_path() {
        let p = &crate::pins::TWO_LAYER[0];
        let (sys, _) = crate::systems::decode(p).unwrap();
        let make = |t: &Terms<ED>| Accumulator::at(t, sys.stack, columns(p.pin.ln())).unwrap();
        let bad = spoilt(&sys.terms, |ty| ty != 0);
        crate::keccak::tests::at_each_path(|_| {
            let (mut part, other) = (make(&sys.terms), make(&bad));
            assert!(part.test(&sys.terms, p.pin.key()).is_some());
            #[cfg(all(target_arch = "x86_64", feature = "vector"))]
            if crate::fast::planned() {
                let planned = Accumulator { plan: other.plan, ..make(&sys.terms) };
                assert!(planned.test(&sys.terms, p.pin.key()).is_none())
            }
            part.terms = other.terms;
            assert!(part.test(&sys.terms, p.pin.key()).is_none())
        })
    }
}
