//! The circuit's own matrices at the final point: lam(Tab(emb(P))) on table 0 (outer proof, section 7, step
//! 7).

use crate::E;
use crate::Error;
use crate::outer::embed::Lam;
use crate::outer::embed::iota;
use crate::subfield::S2;
use crate::table::regroup;
use crate::table::terms::Term;
use crate::table::terms::Terms;
use alloc::vec;
use alloc::vec::Vec;

/// The label of the point of the test at loading.
const TAG: &[u8] = b"aggregate/table-weight";

/// The evaluator.
pub(crate) struct Own {
    /// The terms of table 0.
    list: Terms<4>,
    /// The same terms regrouped by this many low bits, if that shortens the work.
    lanes: Option<(u32, Terms<4>)>,
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    plan: Option<crate::fast::two::Plan2>,
}

fn lifted(p: &[S2]) -> Vec<E<4>> {
    p.iter().map(|&z| iota(z)).collect()
}

/// A point of n coordinates, of which the first "free" come from the words.
fn drawn_point(words: &[u64], free: usize, n: usize) -> Vec<S2> {
    let mut p = Vec::new();
    for i in 0..n {
        let limbs = if i < free { [words[2 * i], words[2 * i + 1]] } else { [0, 0] };
        p.push(S2(limbs))
    }
    p
}

fn of_type_zero(whole: &Terms<4>) -> Result<Terms<4>, Error> {
    let (mut place, mut templates, mut terms) = (vec![None; whole.templates.len()], Vec::new(), Vec::new());
    for i in 0..whole.terms.len() {
        let t = &whole.terms[i];
        if t.ty == 0 {
            let old = t.tpl as usize;
            if old >= place.len() {
                return Err(Error::Encoding);
            }
            let tpl = match place[old] {
                Some(tpl) => tpl,
                None => {
                    let next = templates.len() as u32;
                    templates.push(whole.templates[old].clone());
                    next
                }
            };
            place[old] = Some(tpl);
            terms.push(Term { ty: 0, tpl, run: t.run, coef: t.coef })
        }
    }
    Ok(Terms {
        mu_max: whole.mu_max,
        m_max: whole.m_max,
        lty: whole.lty,
        types: whole.types.clone(),
        templates,
        terms,
    })
}

impl Own {
    pub(crate) fn new(whole: &Terms<4>) -> Result<Self, Error> {
        Self::made(whole, false)
    }
    /// The evaluator of a circuit whose equal parts may lie side by side.
    pub(crate) fn side_by_side(whole: &Terms<4>) -> Result<Self, Error> {
        Self::made(whole, true)
    }
    fn made(whole: &Terms<4>, regroup: bool) -> Result<Self, Error> {
        let list = of_type_zero(whole)?;
        if !regroup {
            return Ok(Self::planning(list, None));
        }
        list.check_form()?;
        let b = regroup::bits(&list);
        let regrouped = if b > 0 { regroup::regrouped(&list, b) } else { None };
        let lanes = match regrouped {
            Some(t) => Some((b, t)),
            None => None,
        };
        Ok(Self::planning(list, lanes))
    }
    /// With a plan, if the processor can use one.
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    fn planning(list: Terms<4>, lanes: Option<(u32, Terms<4>)>) -> Self {
        use crate::fast::two::Plan2;
        if !crate::fast::planned() {
            return Self { list, lanes, plan: None };
        }
        let regrouped = lanes.as_ref();
        match regrouped.and_then(|(_, t)| Plan2::of_all(t)) {
            Some(plan) => Self { list, lanes, plan: Some(plan) },
            None => Self { plan: Plan2::new(&list, 0), list, lanes: None },
        }
    }
    #[cfg(not(all(target_arch = "x86_64", feature = "vector")))]
    fn planning(list: Terms<4>, lanes: Option<(u32, Terms<4>)>) -> Self {
        Self { list, lanes }
    }
    /// The list that the evaluators read, and p as a point of it.
    fn at(&self, p: &[S2]) -> Result<(&Terms<4>, Vec<S2>), Error> {
        let t = &self.list;
        if p.len() != (t.mu_max + t.m_max + 2 + t.lty) as usize {
            return Err(Error::Encoding);
        }
        match &self.lanes {
            Some((b, regrouped)) => Ok((regrouped, regroup::point(t, *b, p))),
            None => Ok((t, p.to_vec())),
        }
    }
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    fn planned(&self, p: &[S2], lam: &Lam) -> Option<S2> {
        let v = self.plan.as_ref()?.eval(&self.at(p).ok()?.1, lam)?;
        Some(v)
    }
    #[cfg(not(all(target_arch = "x86_64", feature = "vector")))]
    fn planned(&self, _: &[S2], _: &Lam) -> Option<S2> {
        None
    }
    fn listed(&self, p: &[S2], lam: &Lam) -> Result<S2, Error> {
        let (list, p) = self.at(p)?;
        let v = lam.of(list.eval(&lifted(&p))?);
        Ok(v)
    }
    /// The value at p. It refuses a point that names another table.
    pub(crate) fn value(&self, p: &[S2], lam: &Lam) -> Result<S2, Error> {
        if p[p.len().saturating_sub(self.list.lty as usize)..].iter().any(|&t| t != S2::ZERO) {
            return Err(Error::Encoding);
        }
        match self.planned(p, lam) {
            Some(v) => Ok(v),
            None => self.listed(p, lam),
        }
    }
    /// The test at loading: both paths give the value of the whole list at a point drawn from the key.
    pub(crate) fn test(&self, key: &[u64], whole: &Terms<4>) -> Option<()> {
        let free = (whole.mu_max + whole.m_max) as usize + 2;
        let words = crate::systems::pinned::drawn_words(key, TAG, 2 * (free + 1));
        let p = drawn_point(&words, free, free + whole.lty as usize);
        let lam = Lam::new(S2([words[2 * free], words[2 * free + 1]]));
        let want = lam.of(whole.eval(&lifted(&p)).ok()?);
        if self.listed(&p, &lam).ok()? != want {
            return None;
        }
        match self.planned(&p, &lam) {
            Some(v) if v != want => None,
            _ => Some(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::table::tests::spoilt;

    /// Each of the two paths alone is spoilt.
    #[test]
    fn the_test_sees_each_path() {
        let pin = &crate::pins::TWO_LAYER[1].pin;
        let good = crate::table::decode::decode::<4>(pin.terms()).unwrap();
        let bad = spoilt(&good, |ty| ty == 0);
        crate::keccak::tests::at_each_path(|_| {
            for make in [Own::new, Own::side_by_side] {
                let (mut own, other) = (make(&good).unwrap(), make(&bad).unwrap());
                assert!(own.test(pin.key(), &good).is_some());
                #[cfg(all(target_arch = "x86_64", feature = "vector"))]
                if crate::fast::planned() {
                    let planned = Own { plan: other.plan, ..make(&good).unwrap() };
                    assert!(planned.test(pin.key(), &good).is_none())
                }
                (own.list, own.lanes) = (other.list, other.lanes);
                assert!(own.test(pin.key(), &good).is_none())
            }
        })
    }
}
