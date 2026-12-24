//! SampleInBall (FIPS 204, Algorithm 29), which the half form runs in the clear on each challenge.
//! The verifier refuses Proof if a stream passes the bound on draws (moraine-flat.md, section 5, message 0).
use super::CHALLENGE_BYTES;
use super::N;
use super::Poly;
use super::TAU;
use crate::fq::Q;
use standard::Xof;

#[cfg(feature = "vector")]
mod quick;
#[cfg(feature = "vector")]
pub use quick::{Ball, balls};

/// Bytes that SampleInBall may draw after the eight bytes of signs, so a stream reads at most 1,032 bytes.
/// FIPS 204, appendix C, allows such a bound.
pub const BALL_DRAWS: usize = 1024;
/// Returns SampleInBall of a challenge, with q - 1 for -1, or None if the stream passes the bound on draws.
pub fn sample_in_ball(challenge: &[u8; CHALLENGE_BYTES]) -> Option<Poly> {
    let mut stream = Xof::shake256().with(challenge).finish();
    let mut signs = [0u8; 8];
    stream.squeeze(&mut signs);
    let (mut c, mut placed, mut drawn) = ([0; N], 0, 0);
    while placed < TAU && drawn < BALL_DRAWS {
        let j = stream.byte() as usize;
        if j <= N - TAU + placed {
            c[N - TAU + placed] = c[j];
            c[j] = if (signs[placed / 8] >> (placed % 8)) % 2 == 1 { Q - 1 } else { 1 };
            placed += 1
        }
        drawn += 1
    }
    if placed == TAU { Some(c) } else { None }
}
