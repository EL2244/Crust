//! The Boolean half of moraine-flat.md, section 5, step 10, with the test on `T` and `Kc` at its end.
//! Its rounds are those of aggregate-inner-proof.md, section 8. The whole forms carry links 0 and 1.
//! The registered form carries link 0 and the sample, with the message as `Mv`.
//! That form follows moraine-flat-registered.md, section 3, step 13.
//! At category 1 the whole forms follow moraine-flat.md, section 7, step 10.
use crate::Check;
use crate::Res;
use crate::claims::BitWeights;
use crate::claims::Claim;
use crate::claims::Sample;
use crate::e::E;
use crate::e::dot;
use crate::e::eq_at;
use crate::e::eq_eval;
use crate::e::eq_table;
use crate::joined;
use crate::link::BitClaim;
use crate::need_equal;
use crate::rounds;
use crate::transcript::Reader;
use alloc::vec;
use alloc::vec::Vec;

pub mod fixed;
mod forms;
#[cfg(not(feature = "gf192"))]
mod linked;
#[cfg(any(test, not(feature = "vector")))]
mod plain;
mod public;
#[cfg(feature = "vector")]
mod quick;
pub mod table;

pub use forms::in_use;
pub use forms::word_weight;
#[cfg(not(feature = "gf192"))]
pub use kernels::mu_value;
#[cfg(not(feature = "gf192"))]
pub use linked::verify;
#[cfg(not(feature = "vector"))]
use plain as kernels;
#[cfg(feature = "vector")]
use quick as kernels;

use fixed::*;
use forms::*;

#[cfg(feature = "gf128")]
use crate::pins::{GRIND_SKIP, GRIND_ZEROCHECK};
#[cfg(not(feature = "gf128"))]
const GRIND_ZEROCHECK: u32 = 0;
#[cfg(not(feature = "gf128"))]
const GRIND_SKIP: u32 = 0;

/// The words words(M') of the registered form's one message.
type Message = [u64; MESSAGE_WORDS];

/// Absorbs a link: its first word, its count of word coordinates, the limbs of its value and those of its slot point.
#[cfg(not(feature = "gf128"))]
fn absorb_link(tr: &mut Reader, base: usize, log_len: usize, value: E, slot: &[E]) {
    let mut words = joined(&[base as u64, log_len as u64], &value.0);
    for k in 0..slot.len() {
        words.extend_from_slice(&slot[k].0)
    }
    tr.absorb(&words)
}
/// Absorbs link 0, and link 1 if the form has it.
#[cfg(not(feature = "gf128"))]
fn absorb_links(tr: &mut Reader, link: &BitClaim, mu: Option<&Sample>) {
    absorb_link(tr, BLOCK_AT, crate::planes::LOG_WORDS, link.value, &link.slot);
    if let Some(mu) = mu {
        absorb_link(tr, MU_AT, MU_LOG_WORDS, mu.value, &mu.slot)
    }
}
/// At category 1 the whole forms absorb no link: after message 0 the transcript takes proof words and nonces alone.
#[cfg(feature = "gf128")]
fn absorb_links(_: &mut Reader, _: &BitClaim, _: Option<&Sample>) {}

/// A claim that the zerocheck carries from its slot point to the point of the slot rounds.
struct Carried {
    slot: Vec<E>,
    value: E,
}
/// Adds a claim on words to the list, if there is one.
fn carry(list: &mut Vec<Carried>, claim: Option<&Sample>) {
    if let Some(c) = claim {
        list.push(Carried { slot: c.slot.clone(), value: c.value })
    }
}
/// The carried claims: the links, then the sample.
fn carried(link: &BitClaim, mu: Option<&Sample>, sample: Option<&Sample>) -> Vec<Carried> {
    let mut list = Vec::new();
    list.push(Carried { slot: link.slot.clone(), value: link.value });
    carry(&mut list, mu);
    carry(&mut list, sample);
    list
}
/// The sum of the carried values with the coins ub.
fn carried_sum(list: &[Carried], ub: &[E]) -> E {
    let mut sum = E::ZERO;
    for c in 0..list.len() {
        sum += ub[c] * list[c].value
    }
    sum
}
/// The sum that the values `moved` at the slot point zo imply.
fn moved_sum(list: &[Carried], ub: &[E], zo: &[E], moved: &[E]) -> E {
    let mut sum = E::ZERO;
    for c in 0..list.len() {
        sum += ub[c] * eq_eval(&list[c].slot, zo) * moved[c]
    }
    sum
}

/// The rounds over slots, from the top coordinate, on the zerocheck's claim and on the sum of the carried claims.
fn slot_rounds(tr: &mut Reader, ro: &[E], claim: &mut E, sum: &mut E) -> Res<Vec<E>> {
    let n = ro.len();
    let mut zo = vec![E::ZERO; n];
    for j in 0..n {
        let k = n - 1 - j;
        let [d0, d1, h0, h2] = tr.read_es()?;
        let x = tr.draw_e();
        *claim += ro[k] * d0 + x * (d0 + d1 + x * d1);
        *sum = h0 + x * (*sum + h2 + x * h2);
        zo[k] = x
    }
    Ok(zo)
}
/// Reads n elements in turn.
fn read_each(tr: &mut Reader, n: usize) -> Res<Vec<E>> {
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(tr.read_e()?)
    }
    Ok(out)
}
/// The rounds over row slots, from the top coordinate.
fn row_rounds(tr: &mut Reader, rt: &[E], claim: &mut E) -> Res<Vec<E>> {
    let mut zt = vec![E::ZERO; LOG_ROW_SLOTS];
    for j in 0..LOG_ROW_SLOTS {
        let k = LOG_ROW_SLOTS - 1 - j;
        zt[k] = rounds::eq_diff(tr, rt[k], claim)?
    }
    Ok(zt)
}
/// The rounds over lanes, from the top coordinate.
fn lane_rounds(tr: &mut Reader, claim: &mut E) -> Res<Vec<E>> {
    let mut zy = vec![E::ZERO; 5];
    for j in 0..5 {
        zy[4 - j] = rounds::poly::<3>(tr, claim)?
    }
    Ok(zy)
}
/// What the zerocheck leaves: the points zo and zt, the eq table of zy, and the values that the prover sent.
struct Middle {
    zo: Vec<E>,
    zt: Vec<E>,
    lanes: Vec<E>,
    ends: [E; 4],
    cb: E,
    moved: Vec<E>,
}
/// The rounds over slots, row slots and lanes, from the value of the skip round.
fn middle(tr: &mut Reader, ro: &[E], rt: &[E], skip: E, list: &[Carried], ub: &[E]) -> Res<Middle> {
    let (mut claim, mut sum) = (skip, carried_sum(list, ub));
    let zo = slot_rounds(tr, ro, &mut claim, &mut sum)?;
    let cb = tr.read_e()?;
    claim += cb;
    let moved = read_each(tr, list.len())?;
    need_equal(sum, moved_sum(list, ub, &zo, &moved), Check::Carried)?;
    let zt = row_rounds(tr, rt, &mut claim)?;
    let lanes = eq_table(&lane_rounds(tr, &mut claim)?);
    let ends: [E; 4] = tr.read_es()?;
    need_equal(zk_at(&lanes) * (ends[0] * ends[1] + ends[2] * ends[3]), claim, Check::Zerocheck)?;
    Ok(Middle { zo, zt, lanes, ends, cb, moved })
}

/// The weight at pj of a word point on the `2^len` words from `base` on, where len is the length of the point.
fn inside(base: usize, word: &[E], pj: &[E]) -> E {
    let len = word.len();
    eq_at(&pj[len..], base >> len) * eq_eval(word, &pj[..len])
}
/// The weight of the carried claims at the column point (pj, ps), with the coins lw of the links and `a_5`.
fn known(link: &BitClaim, mu: Option<&Sample>, sample: Option<&Sample>, lw: &[E], a5: E, column: &[E]) -> E {
    let (pj, ps) = (&column[..LOG_WORDS], &column[LOG_WORDS..]);
    let on_mu = match mu {
        Some(mu) => lw[1] * inside(MU_AT, &mu.word, pj),
        None => E::ZERO,
    };
    let on_sample = match sample {
        Some(sample) => a5 * eq_eval(&sample.word, pj),
        None => E::ZERO,
    };
    lw[0] * inside(BLOCK_AT, &link.word, pj) * eq_eval(&link.bit, ps) + word_weight(ps) * (on_mu + on_sample)
}
/// The count of links.
fn links(mu: Option<&Sample>) -> usize {
    if mu.is_some() { 2 } else { 1 }
}
/// The claim of the linear check, from its coins and the values that the zerocheck left.
fn linear_claim(m: &Middle, al: &[E], lw: &[E]) -> E {
    let links = lw.len();
    let sampled = if links < m.moved.len() { m.moved[links] } else { E::ZERO };
    let values = [m.ends[0], m.ends[1], m.ends[2], m.ends[3], m.cb, sampled];
    dot(al, &values) + dot(lw, &m.moved[..links])
}
/// The closing rounds over the rows of `T` and the tests at their end, from the claim that the linear check left.
///
/// The bits take the value v at the column point, the carried claims weigh `weight` there, and `sel` weighs
/// the signers' slots j below s, without the error slots of a rounded digest.
fn ending(
    tr: &mut Reader,
    d: &Drawn,
    column: &[E],
    left: E,
    (v, weight, sel): (E, E, E),
    message: Option<&Message>,
) -> Res<()> {
    let e0 = eq_at(column, 0);
    let mut claim = left + (d.rr(column) + weight) * v + sel * e0 * d.kr();
    let row = rounds::plains(tr, 7 + LOG_INDEX, &mut claim)?;
    let [tv, kv] = tr.read_es()?;
    let constants = kv + public::value(message, &row);
    need_equal(d.wrow(&row) * (v * tv + e0 * (sel * constants)), claim, Check::Closing)?;
    // The test on T and Kc reads no later word, so it is made here and not after the opening.
    let lambda = tr.draw_e();
    let value = lambda.plus_one() * tv + lambda * e0 * kv;
    need_equal(public::pinned(message.is_some(), &row, column, lambda), value, Check::SlotTable)
}
/// The linear check, whose rounds bind the word coordinates pj and then the bit coordinates ps, and the closing rounds.
#[expect(clippy::too_many_arguments, reason = "the claims come one by one")]
fn closing(
    tr: &mut Reader,
    s: usize,
    lag: Vec<E>,
    rt: &[E],
    m: Middle,
    link: &BitClaim,
    mu: Option<&Sample>,
    sample: Option<&Sample>,
    message: Option<&Message>,
) -> Res<Claim> {
    let al = tr.draw_es(6);
    let lw = tr.draw_es(links(mu));
    let mut claim = linear_claim(&m, &al, &lw);
    let column = rounds::plains(tr, LOG_WORDS + 6, &mut claim)?;
    let v = tr.read_e()?;
    let weight = known(link, mu, sample, &lw, al[5], &column);
    let d = Drawn::new(lag, al, rt, &m.zt, m.lanes);
    ending(tr, &d, &column, claim, (v, weight, in_use(&m.zo, s)), message)?;
    let bits = BitWeights::Eq(column[LOG_WORDS..].to_vec());
    Ok(Claim { slot: m.zo, word: column[..LOG_WORDS].to_vec(), bits, value: v })
}
/// Runs the Boolean half and the test on `T` and `Kc`, and returns the one claim that leaves.
///
/// The message reaches the circuit by link 1 (`mu`, a claim on the words from `MU_AT` on) or as `Mv` (`message`).
fn half(
    tr: &mut Reader,
    n: usize,
    s: usize,
    link: &BitClaim,
    mu: Option<&Sample>,
    sample: Option<&Sample>,
    message: Option<&Message>,
) -> Res<Claim> {
    absorb_links(tr, link, mu);
    tr.grind_subfield(GRIND_ZEROCHECK)?;
    let ro = tr.draw_es(n);
    let rt = joined(&[E::from_k(R0)], &tr.draw_es(LOG_ROW_SLOTS - 1));
    let g = tr.read_list(63)?;
    tr.grind_subfield(GRIND_SKIP)?;
    let at = subspace_values(tr.draw_e());
    let list = carried(link, mu, sample);
    let ub = tr.draw_es(list.len());
    let m = middle(tr, &ro, &rt, skip_value(g, &at), &list, &ub)?;
    closing(tr, s, lagrange(&at), &rt, m, link, mu, sample, message)
}
/// Runs the registered form's Boolean half on `s` signers in 2^n slots.
///
/// It carries link 0 and the sample, with no link 1. It takes Mv from the message words and tests `T` and `Kc`.
#[cfg(not(feature = "gf128"))]
pub fn verify_registered(
    tr: &mut Reader,
    n: usize,
    s: usize,
    public: &[u64; MESSAGE_WORDS],
    link: &BitClaim,
    sample: &Sample,
) -> Res<Claim> {
    half(tr, n, s, link, None, Some(sample), Some(public))
}
