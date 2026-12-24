//! The proof in two parts. The coefficients of the degree test and the positions come from tosses.
use super::*;
use glaze_joined::wire;
use glaze_proof::hash::sample_rows;

const P: Params = TOSSED;
/// Bytes of the first part.
pub const FIRST: usize = (SENT + 44 * (P.combinations * P.degree() + P.points * AT_POINT) + 32).div_ceil(8);
const AT_POINT: usize = P.columns() - P.combinations + P.layers * P.positions;
/// Bytes of the second part before its nodes.
pub const SECOND: usize = (44 * (P.tests * P.test_length() + P.positions * P.layers * P.width)).div_ceil(8);
/// The positions of one proof, rising.
pub type Positions = [usize; P.positions];
/// Words among which the positions are sought.
const WORDS: usize = 64;

/// The root of a block and its cap.
pub fn root(block: &Block) -> (Short, Vec<u8>) {
    ct::wiped!(WIPE, {
        let mut coins = argument::coins(&block.context, &block.seed);
        let v = placed(&P, &committed(&P, block, &mut coins));
        argument::root(&setup(&P), &block.context, &v, &mut coins)
    })
}

/// The digest of the block under the tossed coefficients.
pub fn digest(block: &Block, root: &Short, gamma: &[Vec<Fp>]) -> Short {
    ct::wiped!(WIPE, {
        let mut coins = argument::coins(&block.context, &block.seed);
        let v = placed(&P, &committed(&P, block, &mut coins));
        argument::digest_under(&setup(&P), &block.context, &v, &mut coins, root, gamma)
    })
}

/// The coefficients of the degree test of one block.
pub fn coefficients(early: &[u8; 64], context: &[u8]) -> Vec<Vec<Fp>> {
    let mut x = Xof::labelled(b"glaze-lasting/coefficients");
    x.absorb_string(early);
    x.absorb_string(context);
    sample_rows(&mut x.finish(), P.tests, P.layers * P.layer())
}

/// The first distinct words of 13 bits, one for each position, rising, if 64 words hold as many.
fn distinct(bytes: &[u8]) -> Option<Positions> {
    let (words, mut out) = (wire::unpack_bits(bytes, P.log_leaves, WORDS)?, Vec::with_capacity(P.positions));
    for i in 0..WORDS {
        if out.len() < P.positions && !out.contains(&(words[i] as usize)) {
            out.push(words[i] as usize);
        }
    }
    if out.len() < P.positions {
        return None;
    }
    let mut rising = [0; P.positions];
    rising.copy_from_slice(&out);
    rising.sort_unstable();
    Some(rising)
}

/// The positions of a member, from the view and all call secrets.
pub fn positions(
    sid: &[u8; 64],
    block: usize,
    view: &[u8; 64],
    secrets: &[u8],
    party: usize,
) -> Option<Positions> {
    let (block, party) = ((block as u32).to_le_bytes(), (party as u16).to_le_bytes());
    let mut bytes = [0u8; WORDS * P.log_leaves as usize / 8];
    Draw::new("glaze-lasting/positions", &[sid, &block, view, secrets, &party]).fill(&mut bytes);
    distinct(&bytes)
}

/// The string that fixes a first part.
fn string(st: &Statement, block: &Short, first: &[u8]) -> Short {
    let (mut x, mut out) = (Xof::labelled(b"glaze-lasting/first"), [0u8; 64]);
    x.absorb_string(&st.context);
    x.absorb(&block[..P.digest]);
    x.absorb(&st.binding);
    x.absorb(first);
    x.finish().squeeze(&mut out[..P.digest]);
    out
}

/// A block whose first part is made. Root, test, matrix, work, counter and points may show from here on, and the rest
/// stays secret until the block opens, once.
pub struct Fixed {
    committed: Committed,
    context: Context,
    first: Zeroizing<Vec<u8>>,
    /// The string m that fixes the first part.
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
    let (su, mut out) = (setup(&P), Writer::new(FIRST));
    (m.masked, m.z) = (kept.masked, kept.z);
    let mut t = after_test(mask, w, &mut m, t);
    write_entries(&m, &mut out);
    let sums = sums(&su, st, &kept.g, &m, &t);
    if !argument::front(&su, &c, &offsets(&P, &m), &sums, &mut t, &mut out) {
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
        let w = tested(&P, st, block, cap, pre, radius)?;
        let mut coins = argument::coins(&block.context, &block.seed);
        let mask = committed(&P, block, &mut coins);
        let c =
            argument::reopen_under(&setup(&P), &block.context, &placed(&P, &mask), &mut coins, cap, gamma);
        let c = c.ok_or(Fail::Form)?;
        let m = open_leaf(&P, block, &c, &mask, &w, &salt(block, st.attempt));
        let t = opening(st, &m);
        let kept = trials(&t, &mask, &pre.a, &mut draws(st, block, fresh)).ok_or(Fail::Tries)?;
        fixed(st, c, &mask, &w, m, &t, kept).ok_or(Fail::Tries)
    })
}

impl Fixed {
    /// Both parts, opened at these rising positions of the tree.
    pub fn open(self, positions: &Positions) -> Vec<u8> {
        ct::wiped!(WIPE, {
            let mut w = Writer::new(most(&P) - FIRST);
            w.fps(self.committed.test());
            argument::back(&setup(&P), &self.context, &self.committed, positions, &mut w);
            let mut out = Vec::with_capacity(most(&P));
            out.extend_from_slice(&self.first);
            out.extend_from_slice(&w.finish());
            ct::open_slice(&out);
            out
        })
    }
}

/// The digests that both parts open to and the string of the first part, or None. Root, coefficients and the
/// rising positions come from the caller's memory.
pub fn verify(
    st: &Statement,
    root: &Short,
    gamma: &[Vec<Fp>],
    positions: &Positions,
    proof: &[u8],
) -> Option<(Opened, Short)> {
    if !well_formed(st) || proof.len() < FIRST {
        return None;
    }
    let (mut first, mut second) = (Reader::new(&proof[..FIRST]), Reader::new(&proof[FIRST..]));
    let test = second.fps(P.tests * P.test_length());
    let m = read_entries(&P, &st.context, *root, test, &mut first);
    if !short::bounded(&TEST, &m.z) {
        return None;
    }
    let (su, (mut t, mut s)) = (setup(&P), with_mask(&opening(st, &m), &m.masked));
    let g = short::matrix(&TEST, &mut s);
    absorb_later(&mut t, &m);
    let sums = sums(&su, st, &g, &m, &t);
    let claimed = argument::check_front(&su, &offsets(&P, &m), &sums, &mut t, &mut first)?;
    argument::check_back(&su, &st.context, root, &m.test, gamma, &claimed, positions, &mut second)?;
    if !first.end() || !second.end() {
        return None;
    }
    let leaf = leaf_digest(&P, &st.context, st.attempt, &m.salt, &m.leaf);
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
        let (su, mut coins) = (setup(&P), argument::coins(&block.context, &block.seed));
        let (mut mask, mut w) = (committed(&P, block, &mut coins), witness.to_vec());
        cheat.mask.inspect(|change| change(&mut mask));
        cheat.witness.inspect(|change| change(&mut w));
        let (root, cap) = argument::root(&su, &block.context, &placed(&P, &mask), &mut coins);
        let mut coins = argument::coins(&block.context, &block.seed);
        committed(&P, block, &mut coins);
        let c = argument::reopen_under(&su, &block.context, &placed(&P, &mask), &mut coins, &cap, gamma);
        let c = c.expect("a cap");
        let m = open_leaf(&P, block, &c, &mask, &w, &salt(block, st.attempt));
        let leaf = leaf_digest(&P, &block.context, st.attempt, &m.salt, &m.leaf);
        let (listed, t) = (Opened { block: m.block, leaf }, opening(st, &m));
        let kept = trial(st, block, &mask, &w, &t, cheat);
        (root, listed, fixed(st, c, &mask, &w, m, &t, kept).expect("a first part"))
    }

    /// The positions in 104 given bytes.
    pub fn among(bytes: &[u8]) -> Option<Positions> {
        distinct(bytes)
    }
}
