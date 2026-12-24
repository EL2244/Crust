//! The round forms Plain, Poly_d, EqR_d and EqDiff over E, as in aggregate-inner-proof.md, section 1.
//! Each form reads its message, draws its challenge, updates the claim and returns the challenge.
use crate::Res;
use crate::e::E;
use crate::transcript::Reader;
use alloc::vec::Vec;

/// Plain: reads c0 and c2 of a round polynomial of degree 2 and sets the claim to its value at the challenge.
pub fn plain(tr: &mut Reader, claim: &mut E) -> Res<E> {
    let [c0, c2] = tr.read_es()?;
    let r = tr.draw_e();
    *claim = c0 + r * (*claim + c2 + r * c2);
    Ok(r)
}
/// Runs `n` Plain rounds and returns their challenges in the order drawn.
pub fn plains(tr: &mut Reader, n: usize, claim: &mut E) -> Res<Vec<E>> {
    let mut drawn = Vec::with_capacity(n);
    for _ in 0..n {
        drawn.push(plain(tr, claim)?)
    }
    Ok(drawn)
}
/// The sum of the entries.
fn total(m: &[E]) -> E {
    let mut sum = E::ZERO;
    for i in 0..m.len() {
        sum += m[i]
    }
    sum
}
/// The sum of m_i r^i, by Horner's rule.
fn horner(m: &[E], r: E) -> E {
    let (n, mut value) = (m.len(), E::ZERO);
    for j in 0..n {
        value = value * r + m[n - 1 - j]
    }
    value
}
/// Poly_D: reads c0 and c2 to cD, recovers c1 from the claim and sets the claim to the value at the challenge.
pub fn poly<const D: usize>(tr: &mut Reader, claim: &mut E) -> Res<E> {
    let m: [E; D] = tr.read_es()?;
    let r = tr.draw_e();
    // The claim is p(0) + p(1), so c1 is the claim plus c2 to cD.
    let high = &m[1..];
    *claim = m[0] + r * (*claim + total(high) + r * horner(high, r));
    Ok(r)
}
/// EqR_D at the coordinate `t`: reads c1 to cD and adds `t` times their sum and their polynomial at the challenge.
pub fn eq_round<const D: usize>(tr: &mut Reader, t: E, claim: &mut E) -> Res<E> {
    let m: [E; D] = tr.read_es()?;
    let r = tr.draw_e();
    *claim += t * total(&m) + r * horner(&m, r);
    Ok(r)
}
/// EqDiff at the coordinate `t`: reads d0 and d1 and adds `t d0 + y (d0 + d1 + y d1)` for the challenge `y`.
pub fn eq_diff(tr: &mut Reader, t: E, claim: &mut E) -> Res<E> {
    let [d0, d1] = tr.read_es()?;
    let r = tr.draw_e();
    *claim += t * d0 + r * (d0 + d1 + r * d1);
    Ok(r)
}
