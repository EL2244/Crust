//! The same relation on 55 rows of 15 places, with a proof in two parts. The coefficients of the degree test and the
//! positions come from tosses, so the caller passes them.
use super::*;
use crate::form::{NARROW, TOSSED_BLOCK as P};
use crate::tossed::Positions;

/// Bytes of the first part.
pub const FIRST: usize =
    (44 * VALUES + 256 + NARROW.test.z_bits as usize * NARROW.test.rows + BITS + 32).div_ceil(8);
/// Its field elements: entries, polynomials, and values at the points.
const VALUES: usize = LEAF + NARROW.test.rows + LATER + P.combinations * P.degree() + P.points * AT_POINT;
const AT_POINT: usize = P.columns() - P.combinations + P.layers * P.positions;
/// Bytes of the second part before its nodes.
pub const SECOND: usize = (44 * (P.tests * P.test_length() + P.positions * P.layers * P.width)).div_ceil(8);
/// The longest proof.
const MOST: usize = FIRST + SECOND + P.most_nodes() * P.digest;
/// The places of first factors keep their numbers. The next place is spare and falls away.
const FACTORS: usize = 135;
/// Places in all.
const END: usize = P.rows * P.width;

/// The rows of first factors with themselves and with the nine rows after them, and the rows of the direction and of
/// the bits with themselves.
pub fn setup() -> Setup {
    let mut pairs = Vec::with_capacity(51);
    for r in 0..9 {
        pairs.push((r, r));
    }
    for r in 0..9 {
        pairs.push((r, r + 9));
    }
    for r in 18..P.rows {
        if r < 36 || r >= 40 {
            pairs.push((r, r));
        }
    }
    Setup::new(&P, pairs)
}

/// The values of the places that stay.
fn fit(v: &[Fp]) -> Zeroizing<Vec<Fp>> {
    let mut out = Zeroizing::new(Vec::with_capacity(END));
    out.extend_from_slice(&v[..FACTORS]);
    out.extend_from_slice(&v[FACTORS + 1..END + 1]);
    out
}

/// The combination on these places. Squares of bits lie four rows lower among the pairs.
fn fit_sum(su: &Setup, joined: &Sum) -> Sum {
    let (mut out, bits) = (Sum::new(su), bits_at(&NARROW));
    out.lin.copy_from_slice(&fit(&joined.lin));
    for i in 0..FACTORS {
        (out.quad[i], out.quad[FACTORS + i]) = (joined.quad[square(&NARROW, i)], joined.quad[product(i)]);
    }
    for i in 0..DIM {
        out.quad[at::A - 1 + i] = joined.quad[square(&NARROW, at::A + i)];
    }
    for i in 0..BITS {
        out.quad[bits - 1 + i - 4 * P.width] = joined.quad[square(&NARROW, bits + i)];
    }
    out.target = joined.target;
    out
}

fn fit_sums(su: &Setup, st: &Statement, g: &[i16], m: &Sent, t: &Transcript) -> Vec<Sum> {
    let (joined, mut out) = (sums(&super::setup(&NARROW), st, g, m, t), Vec::with_capacity(P.combinations));
    for k in 0..joined.len() {
        out.push(fit_sum(su, &joined[k]));
    }
    out
}

/// The root of a block and its cap.
pub fn root(block: &Block) -> (Short, Vec<u8>) {
    ct::wiped!(WIPE, {
        let mut coins = argument::coins(&block.context, &block.seed);
        let v = fit(&committed(block, &mut coins));
        argument::root(&setup(), &block.context, &v, &mut coins)
    })
}

/// The digest of the block under the tossed coefficients.
pub fn digest(block: &Block, root: &Short, gamma: &[Vec<Fp>]) -> Short {
    ct::wiped!(WIPE, {
        let mut coins = argument::coins(&block.context, &block.seed);
        let v = fit(&committed(block, &mut coins));
        argument::digest_under(&setup(), &block.context, &v, &mut coins, root, gamma)
    })
}

/// The string that fixes a first part.
fn string(st: &Statement, block: &Short, first: &[u8]) -> Short {
    let (mut x, mut out) = (Xof::labelled(b"glaze-tossed/first"), [0u8; 64]);
    x.absorb_string(&st.context);
    x.absorb(&block[..P.digest]);
    x.absorb(&st.binding);
    x.absorb(first);
    x.finish().squeeze(&mut out[..P.digest]);
    out
}

/// A block whose first part is made. Root, test, matrix, work, counter and points may show from here on, and the rest stays
/// secret until the block opens, once.
pub struct Fixed {
    committed: Committed,
    context: Context,
    first: Zeroizing<Vec<u8>>,
    /// The string that fixes the first part.
    pub string: Short,
}

fn fixed(
    st: &Statement,
    c: Committed,
    mask: &[Fp],
    w: &[Fp],
    mut m: Sent,
    t: &Transcript,
    kept: Trial,
) -> Option<Fixed> {
    let (su, mut out) = (setup(), Writer::new(FIRST));
    (m.masked, m.z) = (kept.masked, kept.z);
    let mut t = after_test(&NARROW, mask, w, &mut m, t);
    write_entries(&NARROW, &m, &mut out);
    let sums = fit_sums(&su, st, &kept.g, &m, &t);
    if !argument::front(&su, &c, &fit(&offsets(&NARROW, &m)), &sums, &mut t, &mut out) {
        return None;
    }
    let first = Zeroizing::new(out.finish());
    Some(Fixed { committed: c, context: st.context, string: ct::open(string(st, &m.block, &first)), first })
}

/// The first part of the proof. A block fixes once.
pub fn fix(
    st: &Statement,
    block: &Block,
    cap: &[u8],
    gamma: &[Vec<Fp>],
    pre: &Pre,
    radius: i64,
    fresh: &[u8],
) -> Result<Fixed, Fail> {
    ct::wiped!(WIPE, {
        let same = st.context == block.context && st.numbers.layout == NARROW && block.layout == NARROW;
        if !well_formed(st) || !same {
            return Err(Fail::Form);
        }
        let (w, off) = witness(st, block, pre, radius);
        if ct::open(off != 0) {
            return Err(Fail::Witness);
        }
        let mut coins = argument::coins(&block.context, &block.seed);
        let mask = committed(block, &mut coins);
        let c = argument::reopen_under(&setup(), &block.context, &fit(&mask), &mut coins, cap, gamma);
        let c = c.ok_or(Fail::Form)?;
        let m = open_leaf(block, &c, &mask, &w, &salt(block, st.attempt));
        let t = opening(st, &m);
        let kept = trials(&NARROW, &t, &mask, &pre.a, &mut draws(st, block, fresh)).ok_or(Fail::Tries)?;
        fixed(st, c, &mask, &w, m, &t, kept).ok_or(Fail::Tries)
    })
}

impl Fixed {
    /// Both parts, opened at ten rising positions of the tree.
    pub fn open(self, positions: &Positions) -> Vec<u8> {
        ct::wiped!(WIPE, {
            let mut w = Writer::new(MOST - FIRST);
            w.fps(self.committed.test());
            argument::back(&setup(), &self.context, &self.committed, positions, &mut w);
            let mut out = Vec::with_capacity(MOST);
            out.extend_from_slice(&self.first);
            out.extend_from_slice(&w.finish());
            ct::open_slice(&out);
            out
        })
    }
}

/// The digests that both parts open to and the string of the first part, or None. Root, coefficients and ten rising
/// positions come from the caller's memory.
pub fn verify(
    st: &Statement,
    root: &Short,
    gamma: &[Vec<Fp>],
    positions: &Positions,
    proof: &[u8],
) -> Option<(Opened, Short)> {
    if !well_formed(st) || st.numbers.layout != NARROW || proof.len() < FIRST {
        return None;
    }
    let (mut first, mut second) = (Reader::new(&proof[..FIRST]), Reader::new(&proof[FIRST..]));
    let test = second.fps(P.tests * P.test_length());
    let m = read_entries(&NARROW, &st.context, *root, test, &mut first);
    if !short::bounded(&NARROW.test, &m.z) {
        return None;
    }
    let (su, (mut t, mut s)) = (setup(), with_mask(&opening(st, &m), &m.masked));
    let g = short::matrix(&NARROW.test, &mut s);
    absorb_later(&mut t, &m);
    let sums = fit_sums(&su, st, &g, &m, &t);
    let claimed = argument::check_front(&su, &fit(&offsets(&NARROW, &m)), &sums, &mut t, &mut first)?;
    argument::check_back(&su, &st.context, root, &m.test, gamma, &claimed, positions, &mut second)?;
    if !first.end() || !second.end() {
        return None;
    }
    let leaf = leaf_digest(&NARROW, &st.context, st.attempt, &m.salt, &m.leaf);
    Some((Opened { block: m.block, leaf }, string(st, &m.block, &proof[..FIRST])))
}

/// A cheating prover for tests.
#[cfg(feature = "lab")]
pub mod lab {
    use super::*;
    use crate::relation::lab::{Cheat, trial};

    /// The root and the digests that a cheater lists, and its first part for any witness.
    pub fn fix(
        st: &Statement,
        block: &Block,
        gamma: &[Vec<Fp>],
        witness: &[Fp],
        cheat: &Cheat,
    ) -> (Short, Opened, Fixed) {
        let (su, mut coins) = (setup(), argument::coins(&block.context, &block.seed));
        let (mut mask, mut w) = (committed(block, &mut coins), witness.to_vec());
        cheat.mask.inspect(|change| change(&mut mask));
        cheat.witness.inspect(|change| change(&mut w));
        let (root, cap) = argument::root(&su, &block.context, &fit(&mask), &mut coins);
        let mut coins = argument::coins(&block.context, &block.seed);
        committed(block, &mut coins);
        let c =
            argument::reopen_under(&su, &block.context, &fit(&mask), &mut coins, &cap, gamma).expect("a cap");
        let m = open_leaf(block, &c, &mask, &w, &salt(block, st.attempt));
        let leaf = leaf_digest(&NARROW, &block.context, st.attempt, &m.salt, &m.leaf);
        let (listed, t) = (Opened { block: m.block, leaf }, opening(st, &m));
        let kept = trial(st, block, &mask, &w, &t, cheat);
        (root, listed, fixed(st, c, &mask, &w, m, &t, kept).expect("a first part"))
    }

    /// Whether one constraint misses on both layouts alike: its left side less its right side, on the places of the
    /// joined form and on those of this one.
    pub fn misses(st: &Statement, w: &[Fp], k: usize) -> (Fp, Fp) {
        let (su, joined, c) = (setup(), super::super::setup(&NARROW), at_roots(residues(&st.c)));
        let (g, z, flips) = (vec![1i16; NARROW.test.rows * DIM], vec![3; NARROW.test.rows], vec![1; BITS]);
        let (test, leaf, masked, later) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let m = Sent { root: [0; 64], test, block: [0; 64], leaf, salt: [0; 32], masked, z, later, flips };
        let mut gamma = vec![Fp::ZERO; constraints(&NARROW)];
        gamma[k] = Fp::ONE;
        let s = sum(&joined, st, &c, &g, &m, &gamma);
        (s.miss(&joined, w), fit_sum(&su, &s).miss(&su, &fit(w)))
    }

    impl Fixed {
        /// A copy of the first part.
        pub fn first(&self) -> Vec<u8> {
            self.first.to_vec()
        }
    }
}
