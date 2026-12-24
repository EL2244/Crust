//! The extractable digest on the prover's side (aggregate-inner-proof.md, section 2, 'The digest', and
//! two-layer-variants.md, section 1, for the ring form): the sums of the signers' matrices and digits with
//! their quotients, the spare slots that hold the digest's elements, and link 1, which ties the digest words
//! to O1. The definitions are circuits::lattice::inner::digest's, which this module re-exports.

pub use circuits::lattice::inner::digest::*;

use super::ring_check::Poly;
use super::ring_check::SlotValues;
use crate::boolean::circuit::Witness;
use crate::boolean::field::*;
use crate::boolean::slot::Layout;
use crate::boolean::slot::plane_block;
use crate::lattice::fq::P2;
use crate::lattice::fq::Q;
use crate::lattice::set::shake256;
use crate::lattice::signature::ball;
use crate::lattice::signature::xof_cap;
use rayon::prelude::*;
use std::sync::LazyLock;

#[cfg(feature = "module")]
#[path = "digest/module.rs"]
mod sums;
#[cfg(not(feature = "module"))]
#[path = "digest/ring.rs"]
mod sums;
mod transform;
pub(crate) use sums::pair_rows;

/// The digest's modulus P = q q', the product of the two halves' primes.
pub const P: u64 = Q as u64 * P2 as u64;
pub use super::witness::Digits;
pub use super::witness::digits;

/// The digest words of a witness: words 16 b to 16 b + 15 of spare slot k's plane block, for each (k, b) that
/// blocks() gives, in that order.
pub fn words(w: &Witness, l: &Layout) -> Vec<u64> {
    assert_eq!(l.plane_base, BASE);
    blocks().flat_map(|(k, b)| (0..16).map(move |i| w.get(BASE + 16 * b + i, k))).collect()
}
/// Link 1's points (pl, cw) from its one challenge u: cw and then cs are u, u^2, u^4, ..., and pl is cs
/// padded with zeros to n coordinates.
pub fn point(u: E, n: usize) -> (Vec<E>, Vec<E>) {
    let mut p: Vec<E> =
        core::iter::successors(Some(u), |x| Some(x.sqr())).take(LOG_LEN + SPARE_LOG).collect();
    let mut pl = p.split_off(LOG_LEN);
    pl.resize(n, E::ZERO);
    (pl, p)
}
/// Link 1's value: the sum over spare slots k of eq(cs, k) times the sum over words x of eq(cw, x) times word
/// x of the slot's digest words, which clear lists as words gives them.
pub fn value(clear: &[u64], pl: &[E], cw: &[E]) -> E {
    let (t, e) = (eq_table(&pl[..SPARE_LOG]), eq_table(cw));
    blocks()
        .zip(clear.chunks(16))
        .map(|((k, b), x)| t[k] * x.iter().zip(&e[16 * b..]).map(|(w, e)| *e * K(*w)).sum::<E>())
        .sum()
}
/// Link 1's weights on the bits of the 2^LOG_LEN words from BASE: eq(cw, x) X^b at bit b of a word x of the
/// digest's blocks, and zero elsewhere.
pub fn weights(cw: &[E]) -> Vec<E> {
    let e = eq_table(cw);
    let mut m = vec![E::ZERO; 64 << LOG_LEN];
    for x in BLOCKS_1.chain(BLOCKS_2).flat_map(|b| 16 * b..16 * b + 16) {
        for b in 0..64 {
            m[64 * x + b] = e[x] * K(1 << b)
        }
    }
    m
}
/// The digest of some signers.
pub struct DigestSums {
    /// The elements, as residues modulo P: coefficient u of element e at 256 e + u.
    pub c: Vec<u64>,
    /// The quotient of each element's sum by Y^256 + 1, in each half.
    pub(crate) quot: [Vec<u32>; 2],
}
/// The digest of the digits of signers j = 0, 1, ..., where pair(j, hf, t) gives row t of signer j's matrix
/// in half hf, below that half's prime. A row at or above the prime panics.
pub(crate) fn digest_sums<'a>(
    pair: impl Fn(usize, usize, usize) -> &'a Poly + Sync,
    digits: &[Digits],
) -> DigestSums {
    fn reduce<const M: u32>(x: &[u64]) -> Vec<u32> {
        x.iter().map(|x| (x % M as u64) as u32).collect()
    }
    let [c, quot] = sums::sums(pair, digits);
    DigestSums { c, quot: [reduce::<Q>(&quot), reduce::<P2>(&quot)] }
}
/// x as (x mod 64, x mod RX div 64, x div RX), the three pieces into which a spare slot splits an element.
fn cut(x: u64) -> [i64; 3] {
    [x % 64, x % RX / 64, x / RX].map(|v| v as i64)
}
/// Z(0) to Z(4) of spare slot k from the digest's elements c. The element that the slot holds as its first
/// sum gives lo_0, Z(1) and Z(2), the one that it holds as its second gives hi_0, Z(3) and Z(4), and Z(0) =
/// lo_0 + 1,024 hi_0. A sum with no element is zero.
pub(crate) fn spare_z(c: &[u64], k: usize) -> [[i64; 256]; 5] {
    let mut z = [[0; 256]; 5];
    for u in 0..256 {
        let [a, b] = [0, 1].map(|sum| cut(held(k, sum).map_or(0, |e| c[256 * e + u])));
        (z[0][u], z[1][u], z[2][u], z[3][u], z[4][u]) = (a[0] + 1024 * b[0], a[1], a[2], b[1], b[2])
    }
    z
}
/// The challenge c of the spare slots, and the place in row 0 of their one hint, if they have one.
pub(crate) type Challenge = ([i32; 256], Option<usize>);
/// The challenge of a spare slot for the message M', whose tr and w are zero. It takes a hint only if
/// SampleInBall would else need more of the stream than the slot circuit reads (moraine-two-layer.md, section
/// 10). None if no place serves.
pub(crate) fn spare_c(mprime: &[u8]) -> Option<Challenge> {
    spare_c_of(&shake256(&[&[0; 64], mprime]), xof_cap(mprime.len()))
}
/// spare_c for a given mu and cap.
pub(crate) fn spare_c_of(mu: &[u8; 64], cap: usize) -> Option<Challenge> {
    let under = |hint: Option<usize>| {
        #[cfg(test)]
        let cap = if matches!(crate::LIE.get(), crate::Lie::Miss(u) if hint < Some(u)) { 8 } else { cap };
        // UseHint takes a coefficient 0 of w to the high part 15.
        let mut w1 = [0; 768];
        hint.inspect(|u| w1[u / 2] = 15 << (4 * (u % 2)));
        let ct: [u8; 48] = shake256(&[mu, &w1]);
        let c = ball(&shake256(&[&ct]), cap)?;
        Some((c.map(|x| if x == Q - 1 { -1 } else { x as i32 }), hint))
    };
    core::iter::once(None).chain((0..256).map(Some)).find_map(under)
}
/// The plane block and the slot values of a spare slot with the pieces z and this challenge. Its w and tr are
/// zero.
pub(crate) fn spare(z: &[[i64; 256]; 5], (c, hint): &Challenge) -> ([u64; plane_block::WORDS], SlotValues) {
    let z = z.map(|p| p.map(|v| v - plane_block::Z_OFF));
    let slot = SlotValues { z: z.map(|p| p.map(|v| v as i32)), c: *c, ..super::witness::empty_slot() };
    // The planes of w = 0, h = 0 and tr = 0 are the same in every spare slot, and those of z and c are zero
    // here.
    static REST: LazyLock<[u64; plane_block::WORDS]> = LazyLock::new(|| {
        plane_block::block(
            &[[-plane_block::Z_OFF; 256]; 5],
            &[[0; 256]; 6],
            &[[0; 256]; 6],
            &[0; 256],
            &[0; 64],
        )
    });
    let mut block = *REST;
    let mut put = |b: usize, u: usize, nibble: u64| block[16 * b + u / 16] |= nibble << (4 * (u % 16));
    for u in 0..256 {
        for m in 0..5 {
            let planes = plane_block::z_planes(z[m][u]);
            (0..5).for_each(|e| put(plane_block::b_z(m, e), u, planes >> (4 * e) & 15))
        }
        put(plane_block::B_POSNEG, u, 4 * (c[u] == 1) as u64 + 8 * (c[u] == -1) as u64)
    }
    // Bit 2 of this nibble is h.
    hint.inspect(|&u| put(plane_block::b_y(0, 5), u, 4));
    (block, slot)
}
/// Pushes the inner proof's two links on O1 on the prover's side. Link 0 carries l, the claim on the plane
/// block that the link leaves (aggregate-inner-proof.md, section 7). Link 1 ties the digest words to O1 at a
/// point that is drawn here.
pub(crate) fn prover_links(
    tr: &mut crate::boolean::transcript::Prover,
    links: &mut Vec<crate::boolean::rounds::ProverLink>,
    l: &crate::lattice::claims::BitClaim,
    plane_base: usize,
    words: &[u64],
    n: usize,
) {
    use crate::boolean::field::eq_table;
    use crate::boolean::linear_check::Link;
    use crate::boolean::rounds::ProverLink;
    use crate::boolean::transcript::Challenger;
    let b = eq_table(&l.bit);
    let m = eq_table(&l.word).par_iter().flat_map_iter(|x| b.iter().map(move |y| *x * *y)).collect();
    links.push(ProverLink {
        link: Link { tau: l.row.clone(), base: plane_base, log_len: 10, value: l.value },
        m,
        g: None,
    });
    let u = Challenger::challenge(tr);
    let (pl, cw) = point(u, n);
    links.push(ProverLink {
        link: Link { tau: pl.clone(), base: BASE, log_len: LOG_LEN, value: value(words, &pl, &cw) },
        m: weights(&cw),
        g: None,
    })
}
/// What the ring check reads of a witness with a digest: the spare slots and then one slot for each signer,
/// the digits of each slot in the same order, and the digest's quotients.
pub struct Digested {
    /// The slot values, spare slots first.
    pub slots: Vec<SlotValues>,
    /// The digits of each slot, in the order of slots.
    pub digits: Vec<Digits>,
    /// The quotient of each element's sum by Y^256 + 1, in each half.
    pub(crate) quot: [Vec<u32>; 2],
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::Set::MlDsa65;

    /// Under a cap that the stream with no hint passes, a hint gives the challenge of FIPS 204 on its high parts.
    #[test]
    fn a_hint_serves_where_the_cut_is_missed() {
        let mu = [3; 64];
        let least = (8..264).find(|&cap| spare_c_of(&mu, cap).is_some_and(|x| x.1.is_none())).unwrap();
        for (cap, hinted) in [(least, false), (least - 1, true)] {
            let ((c, hint), mut w1) = (spare_c_of(&mu, cap).unwrap(), [[0; 256]; 6]);
            hint.inspect(|&u| w1[0][u] = 15);
            let want = mldsa::sample::challenge(MlDsa65, &mldsa::hash::commitment_hash(MlDsa65, &mu, &w1));
            assert!(hint.is_some() == hinted && c.map(mldsa::ring::from_signed) == want)
        }
        assert_eq!(spare_c_of(&mu, 56), None)
    }
}
