//! SampleInBall on many challenges, each given by the places and signs of its nonzero coefficients.
use super::BALL_DRAWS;
use crate::fq::Q;
use crate::hash;
use crate::mldsa::CHALLENGE_BYTES;
use crate::mldsa::N;
use crate::mldsa::Poly;
use crate::mldsa::Shake256;
use crate::mldsa::TAU;
use alloc::vec::Vec;
use core::array::from_fn;

/// The challenge polynomial c by its nonzero coefficients.
#[derive(Clone, Copy, Debug)]
pub struct Ball {
    /// The index of each nonzero coefficient, in the order in which SampleInBall places them.
    pub places: [u8; TAU],
    /// The coefficient at `places[t]` is -1 if bit t is set, and 1 otherwise.
    pub signs: u64,
}
impl Ball {
    /// SampleInBall on a stream of bytes, or None if the stream ends first.
    fn from_stream(mut stream: impl Iterator<Item = u8>) -> Option<Self> {
        let signs = stream.by_ref().take(8).enumerate();
        let signs = signs.fold(0, |s, (i, b)| s | (b as u64) << (8 * i));
        // holder[u] is 1 + t if coefficient t lies at index u, and 0 if none does.
        // places[0] takes the writes that belong to no coefficient, and places[1 + t] is the index of coefficient t.
        // A refused byte writes only zeros and places[0], so the loop has no branch that depends on the byte.
        let (mut holder, mut places, mut i) = ([0u8; N], [0u8; N], (N - TAU) as u8);
        for j in stream {
            let kept = j <= i;
            let j = j.min(i);
            let (moved, new) = (holder[j as usize], kept as u8 * (i - (N - TAU - 1) as u8));
            (holder[i as usize], places[moved as usize]) = (moved, i);
            (holder[j as usize], places[new as usize]) = (new, j);
            // i passes 255 once all TAU coefficients are placed.
            match i.checked_add(kept as u8) {
                Some(next) => i = next,
                None => {
                    let places = from_fn(|t| places[t + 1]);
                    return Some(Self { places, signs });
                }
            }
        }
        None
    }
    /// Returns c with coefficients 0, 1 and q - 1.
    pub fn poly(&self) -> Poly {
        let mut c = [0; N];
        for (t, u) in self.places.iter().enumerate() {
            c[*u as usize] = if self.signs >> t & 1 == 1 { Q - 1 } else { 1 }
        }
        c
    }
}
/// SampleInBall on the SHAKE256 stream of one challenge, cut at the bound on draws.
fn ball(challenge: &[u8; CHALLENGE_BYTES]) -> Option<Ball> {
    let mut x = Shake256::new(&[challenge]);
    Ball::from_stream(core::iter::repeat_with(|| x.byte()).take(8 + BALL_DRAWS))
}
/// Runs SampleInBall on each challenge, or returns None if one stream passes the bound on draws.
/// The first SHAKE256 block of 136 bytes serves nearly every challenge, and the others take the full stream.
pub fn balls(challenges: &[[u8; CHALLENGE_BYTES]]) -> Option<Vec<Ball>> {
    let blocks: Vec<[u8; 136]> = hash::shake256_each(challenges.len(), |i| [&challenges[i]]);
    let each = blocks.iter().zip(challenges);
    each.map(|(b, c)| Ball::from_stream(b.iter().copied()).or_else(|| ball(c))).collect()
}

#[cfg(test)]
mod tests;
