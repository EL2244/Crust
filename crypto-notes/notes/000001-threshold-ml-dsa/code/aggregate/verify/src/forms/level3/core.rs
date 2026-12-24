//! The steps of the outer proof near category 3 (variants, section 2).

use crate::Check;
use crate::E;
use crate::Error;
use crate::Layout;
use crate::check;
use crate::field::pow_point;
use crate::forms::level3::opening::Level;
use crate::forms::level3::opening::read_levels;
use crate::forms::level3::rounds::Rounds;
use crate::forms::level3::rows::rows;
use crate::forms::level3::statement::StatementPoint;
use crate::forms::level3::statement::fresh_point;
use crate::forms::level3::statement::logical;
use crate::layout::MAX_KINDS;
use crate::layout::Stack;
use crate::layout::check_layout;
use alloc::vec::Vec;

/// The parameters of a proof, as the system's key holds them.
pub(crate) struct Params {
    ix: u64,
    pub(crate) lay: Layout,
    levels: Vec<Level>,
    pub(crate) acc_vars: usize,
    pub(crate) payload: usize,
}
impl Params {
    pub(crate) fn from_words(w: &[u64], stack: Stack) -> Result<Self, Error> {
        let lay = Layout::from_words(w)?;
        check_layout(&lay, stack)?;
        let (levels, used) = read_levels(lay.mu, lay.cut, &w[8..])?;
        let [acc_vars, payload, ix] = w[8 + used..] else {
            return Err(Error::Encoding);
        };
        if acc_vars > 1 << 10 || payload > 1 << 16 || ix >= MAX_KINDS {
            return Err(Error::Encoding);
        }
        Ok(Self { ix, lay, levels, acc_vars: acc_vars as usize, payload: payload as usize })
    }
}
/// The claim on Tab that the proof leaves.
#[derive(Clone, Debug)]
#[must_use = "a proof is checked only once its fresh claim is tested on the table"]
pub struct Claim<const D: usize> {
    pub point: Vec<E<D>>,
    pub value: E<D>,
}
/// Steps 1 to 7, and the test that no word is left.
pub(crate) fn check_outer(
    kind: &Params,
    stack: Stack,
    ty: u32,
    (class, id): (u8, &[u64; 8]),
    stmt: &[u64],
    proof: &[u64],
) -> Result<Claim<4>, Error> {
    let lay = &kind.lay;
    if stmt.len() < 2
        || stmt.len() > 1 << lay.sl
        || stack.lty > 32
        || (stack.lty < 32 && check(ty >> stack.lty == 0, Check::TypeCode).is_err())
    {
        return Err(Error::Encoding);
    }
    check(stmt[1] & 1 == 1 && stmt[1] < 1 << 16, Check::Level)?;
    let known = crate::outer::steps::known_words(id, ty as u64 + (kind.ix << 32), stmt);
    let mut tr = Rounds::keyed(&crate::outer::steps::key_of(class, &known), class, proof);
    tr.absorb(&known);
    tr.read(1)?;
    let root = tr.digest()?;
    let (z, v_s) = crate::forms::level3::switch::binding_sample(&mut tr)?;
    let front = crate::outer::lincheck::front::<crate::forms::level3::switch::Small>(&mut tr, lay)?;
    let (t_rs, weight) = crate::forms::level3::switch::t_rs(&mut tr, &front.rho, &front.slices)?;
    let rw = rows(&mut tr, lay.m())?;
    let stp = StatementPoint::new(pow_point(tr.chale(), lay.sl - 1), lay.sl)?;
    let m1 = tr.chale();
    let m2 = tr.chale();
    let m3 = tr.chale();
    let t = t_rs + m1 * rw.t_rc + m2 * stp.t_st(stmt)? + m3 * v_s;
    let top = lay.top();
    let mut vm = E::ZERO;
    let p = crate::forms::level3::opening::open(
        &mut tr,
        &kind.levels,
        root,
        t,
        |tr: &mut Rounds, p: &[E<4>]| {
            vm = tr.read_e()?;
            let q = logical(p, lay.lu)?;
            Ok(weight.a_at(p)
                + m1 * vm
                + m2 * stp.st(&q, top)?
                + m3 * crate::forms::level3::switch::sample_term(z, p))
        },
    )?;
    let q = logical(&p, lay.lu)?;
    let bits: Vec<bool> = (0..stack.lty).map(|i| ty >> i & 1 == 1).collect();
    let point = fresh_point(&q, stack.mu_max, &rw.rx, stack.m_max, rw.rs, &bits)?;
    tr.finish()?;
    Ok(Claim { point, value: vm })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The twin passes the guards and stops at the proof, which has no word.
    #[test]
    fn the_level_and_the_table_are_guarded() {
        let p = &crate::pins::LEVEL3_PINS[0].pin;
        let pre = crate::words(p.prefix()).unwrap();
        let (from, to) = crate::systems::key::place_prefix(&pre, p.label).unwrap().kinds[0];
        let stack = Stack { mu_max: pre[3] as usize, m_max: pre[4] as usize, lty: 4 };
        let kind = Params::from_words(&pre[from..to], stack).unwrap();
        let verdict = |level, ty| check_outer(&kind, stack, ty, (61, &[0; 8]), &[1, level], &[]).err();
        assert_eq!(verdict(65535, 0), Some(Error::Length));
        assert_eq!(verdict(65534, 0), Some(Error::Check(Check::Level)));
        assert_eq!(verdict(65535, 16), Some(Error::Encoding))
    }
}
