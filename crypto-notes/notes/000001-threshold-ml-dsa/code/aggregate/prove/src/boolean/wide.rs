//! The prover's side of the wide slots of specs/unregistered-keys.md, section 4.
//! It fills the block circuit's words of each slot and joins them with the signature circuit's witness.
//! It also builds the four links on the slot oracle `O1` of section 5.
pub use circuits::boolean::wide::*;

use crate::boolean::circuit::Witness;
use crate::boolean::field::*;
use crate::boolean::linear_check::Link;
use crate::boolean::rounds::ProverLink;
use crate::boolean::simd::Buf;
use crate::boolean::slot::expand;
use crate::boolean::transcript::Challenger;
use crate::boolean::transcript::Prover;
use crate::lattice::claims::BitClaim;
use crate::lattice::inner::digest;
use rayon::prelude::*;
use std::sync::LazyLock;

/// The block circuit that `expand` builds, made once on first use.
static STEPS: LazyLock<expand::Block> = LazyLock::new(|| expand::block().1);
/// The wide slots with the block circuit's words filled, before they take the signature circuit's words.
pub struct Blocks(Witness);
impl Blocks {
    /// Slot `first + i` takes `rows[i]`, and the slots below `first` take zero public words.
    /// Returns `Err(j)` if slot `j` needs more rejected draws than the block circuit's cut allows.
    pub fn new(wide: &Wide, n: usize, rows: &[Row], first: usize) -> Result<Self, usize> {
        /// Where a word of the slots takes its values from.
        #[derive(Clone, Copy)]
        enum From {
            Zero,
            /// A later step writes this word: the signature circuit's words and the copies of `Dst`.
            Later,
            /// The block circuit writes this word; here only the slots from the span on are zeroed.
            Filled,
            /// Word `x` of the slot's record.
            Row(u8),
            /// The word `D_b` of block `b`.
            Index(u8),
        }
        let log_words = wide.full.log_words();
        let mut w = Witness { log_words, data: Buf::pooled(1 << (n + log_words)), ..Witness::new(n, 0) };
        w.active = first + rows.len();
        assert!(w.active <= 1 << n);
        let mut from = vec![From::Zero; 1 << log_words];
        let filled: Vec<usize> = expand::written(&STEPS).collect();
        for b in 0..POLYS {
            filled.iter().for_each(|j| from[block_word(b, *j)] = From::Filled);
            from[word_at((b << BL) + D_AT)] = From::Index(b as u8)
        }
        (0..32 << SL).map(sig_word).chain(copies().map(|x| word_at(x.0))).for_each(|j| from[j] = From::Later);
        // A row ends in the eight words of mu, which reach the slot with the signature circuit's words.
        (0..ROW - 8).for_each(|x| places(x).into_iter().for_each(|a| from[word_at(a)] = From::Row(x as u8)));
        let (span, active) = (w.span(), w.active);
        w.data.par_chunks_mut(1 << n).zip(from).with_min_len(64).for_each(|(to, from)| match from {
            From::Zero => to.fill(0),
            From::Later => {}
            From::Filled => to[span..].fill(0),
            From::Row(x) => {
                to.fill(0);
                to[first..].iter_mut().zip(rows).for_each(|(y, r)| *y = r[x as usize])
            }
            From::Index(b) => {
                to.fill(0);
                to[first..active].fill(index_word(b as usize))
            }
        });
        if let Some(j) = fill_blocks(&mut w).first() {
            return Err(*j);
        }
        copy_planes(&mut w);
        Ok(Self(w))
    }
    /// Writes the signature circuit's filled witness `sig` into its words of each lane and returns the whole
    /// witness.
    pub fn with(self, sig: &Witness) -> Witness {
        let (mut w, n) = (self.0, sig.n);
        assert!(
            n == w.n
                && sig.log_words == SL + 5
                && sig.data.len() == 1 << (n + SL + 5)
                && sig.active == w.active
        );
        let runs = w.data.par_chunks_mut(1 << (n + TL)).zip(sig.data.par_chunks(1 << (n + SL)));
        runs.for_each(|(to, from)| {
            to[SIG_AT << n..]
                .par_chunks_mut(1 << 12)
                .zip(from.par_chunks(1 << 12))
                .for_each(|(to, from)| to.copy_from_slice(from))
        });
        w
    }
}
/// Copies each word of `Dst` from its source word, in every slot.
pub fn copy_planes(w: &mut Witness) {
    let n = w.n;
    for (a, src) in copies() {
        w.data.copy_within(word_at(src) << n..(word_at(src) + 1) << n, word_at(a) << n)
    }
}
/// Runs the block circuit in its blocks and returns the slots that fail its cut on rejected draws.
pub fn fill_blocks(w: &mut Witness) -> Vec<usize> {
    expand::fill_blocks(&STEPS, w, POLYS)
}
/// Pushes links 0 to 3 on `O1` in order and draws the points of links 1 and 3. Here `l` is link 0's claim on
/// the plane block, `a` is the claim `VA` on lane 31, and `digest_words` are the digest words. The closure
/// `pv` gives link 3's value `Pv` at `(cs, cw)`.
pub fn prover_links(
    tr: &mut Prover,
    links: &mut Vec<ProverLink>,
    w: &Witness,
    [l, a]: [&BitClaim; 2],
    digest_words: &[u64],
    pv: impl FnOnce(&[E], &[E]) -> E,
) {
    let (pl, cl) = digest::point(tr.challenge(), w.n);
    let (cs, cw) = point(tr.challenge(), w.n);
    let power: Vec<E> = (0..64).map(|b| E::from(K(1 << b))).collect();
    // Word x of the plane block, which starts at lane 28 of the signature circuit, as an offset from link 0's
    // base.
    let at = |x: usize| sig_word((28 << SL) + x) - LINKS[0].0;
    // Link 1 weighs only the digest words, which lie in the blocks `CB` of the plane block.
    let places = digest::BLOCKS_1.chain(digest::BLOCKS_2).flat_map(|b| 16 * b..16 * b + 16);
    let ec = eq_table(&cl);
    let mut push = |q: usize, tau: &[E], value: E, words: Vec<(usize, E)>, bits: &[E]| {
        let (base, log_len) = LINKS[q];
        let mut m = vec![E::ZERO; 1 << log_len];
        words.into_iter().for_each(|(j, x)| m[j] = x);
        m.extend(bits);
        links.push(ProverLink { link: Link { tau: tau.to_vec(), base, log_len, value }, m, g: None })
    };
    let words = eq_table(&l.word).into_iter().enumerate().map(|(x, e)| (at(x), e)).collect();
    push(0, &l.row, l.value, words, &eq_table(&l.bit));
    push(1, &pl, digest::value(digest_words, &pl, &cl), places.map(|x| (at(x), ec[x])).collect(), &power);
    push(2, &a.row, a.value, eq_table(&a.word).into_iter().enumerate().collect(), &eq_table(&a.bit));
    let words = word_weights(&cw).into_iter().enumerate().filter(|x| !x.1.is_zero()).collect();
    push(3, &cs, pv(&cs, &cw), words, &power);
}
#[cfg(test)]
mod tests;
