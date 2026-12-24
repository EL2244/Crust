//! The sum of the pieces that a party carries into the key, with no verdict on the draws.
use super::Ramp;
use super::SIZE;
use super::lay;
use super::root;
use super::squeeze;
use crate::Abort;
use crate::hash::Digest;
use crate::memory::room;
use crate::params::K;
use crate::params::L;
use crate::stream::Four;
use crate::stream::LANES;
use crate::stream::Label;
use crate::stream::WORDS;
use zeroize::Zeroizing;

/// One draw of a shape. Its verdict stays secret.
fn drawn(s: &gauss::Shape, blocks: &[[u8; 136]], out: &mut [[i32; 256]]) -> bool {
    let (one, two) = out.split_at_mut(L);
    s.sample(blocks, one, two)
}

/// Adds a piece to a sum if it is good, and else zero.
fn add(piece: &[[i32; 256]], good: bool, sum: &mut [i64]) {
    let keep = core::hint::black_box(good as i64).wrapping_neg();
    for c in 0..SIZE {
        sum[c] = sum[c].wrapping_add(piece[c / 256][c % 256] as i64 & keep);
    }
}

impl Ramp {
    /// Adds the pieces of these seeds to a sum. A failed draw counts as zero, and neither the result nor the time shows
    /// it.
    pub fn carry(
        &self,
        sid: &Digest,
        salt: &Digest,
        holders: &[u64],
        seeds: &[u8],
        sum: &mut [i64],
    ) -> Result<(), Abort> {
        let (label, count) = (Label::new("pingo/key-piece"), self.piece.blocks());
        let mut blocks = room(LANES * count, [0u8; 136])?;
        let mut input = Zeroizing::new([[0u64; LANES]; WORDS]);
        let mut piece = Zeroizing::new(vec![[0i32; 256]; L + K]);
        for from in (0..holders.len()).step_by(LANES) {
            let used = LANES.min(holders.len() - from);
            for l in 0..used {
                let m = from + l;
                let root = Zeroizing::new(root(sid, holders[m]).with(&seeds[32 * m..32 * m + 32]).digest64());
                lay(&mut input, l, salt, ((1u64 << self.n) - 1) ^ holders[m], &root);
            }
            squeeze(&mut Four::labelled(&label, &input), count, &mut blocks);
            for l in 0..used {
                let good = drawn(&self.piece, &blocks[l * count..(l + 1) * count], &mut piece);
                #[cfg(test)]
                let good = good && self.spoil != 1;
                add(&piece, good, sum);
            }
        }
        Ok(())
    }
}
