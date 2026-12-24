//! The half form's public sums on eight lanes.
use super::MAX_SIGNERS;
use super::jobs;
use super::window;
use crate::fields8::F8;
use crate::fields8::times_f;
use crate::fq;
use crate::fq::F;
use crate::mldsa::CHALLENGE_BYTES;
use crate::mldsa::K;
use crate::mldsa::W1_BYTES;
use crate::mldsa::ball::Ball;
use crate::mldsa::ball::balls;
use crate::run::Runner;
use crate::words::Best;
use crate::words::Words;
use alloc::vec::Vec;
use core::array::from_fn;

/// The public side on the lanes W.
pub fn public_side_on<W: Words>(
    challenges: &[[u8; CHALLENGE_BYTES]],
    w1: &[[u8; W1_BYTES]],
    w: &[F],
    xu: &[F; 8],
    run: &impl Runner,
) -> Option<[F; 2]> {
    if w1.is_empty() {
        return Some([F::ZERO; 2]);
    }
    assert!(w1.len() <= MAX_SIGNERS && w1.len() <= w.len() && w1.len() == challenges.len());
    let eq: Vec<F> = F8::<W>::eq_table(xu, 32).iter().flat_map(F8::elements).collect();
    // Entry 2 u is eq(xu, u) and entry 2 u + 1 its negative, each padded with zeros to 16 lanes.
    let wide = |x: F| -> [u32; 16] { from_fn(|t| x.0.get(t).copied().unwrap_or(0)) };
    let signed: Vec<_> = eq.iter().flat_map(|x| [wide(*x), wide(F::ZERO - *x)]).collect();
    // The sign bit of a place picks the entry, so the sum gives sum_u eq(xu, u) c[u] for one ball.
    // A ball has few places, so the lane sums of residues below q stay below 2^32 until the final reduction.
    let of_ball = |ball: &Ball| {
        let add = |sum: [u32; 16], (t, u): (usize, &u8)| {
            let term = signed[2 * *u as usize + (ball.signs >> t & 1) as usize];
            from_fn(|c| sum[c] + term[c])
        };
        let sum = ball.places.iter().enumerate().fold([0; 16], add);
        F(from_fn(|t| sum[t] % fq::Q))
    };
    // Each job takes a whole number of groups of eight slots.
    let per = w1.len().div_ceil(jobs(run, 16)).next_multiple_of(8);
    let job = |i: usize| {
        let range = per * i..w1.len().min(per * (i + 1));
        let mut c = F8::<W>::zero();
        let balls = balls(&challenges[range.clone()])?;
        for (balls, w) in balls.chunks(8).zip(w[range.clone()].chunks(8)) {
            let terms = F8::new(|k| balls.get(k).map_or(F::ZERO, of_ball));
            c = c.add_product(&terms, &F8::new(|k| w.get(k).copied().unwrap_or(F::ZERO)))
        }
        // Eight bytes hold sixteen coefficients: the even ones in their low nibbles, the odd ones in their high nibbles.
        let times: Vec<_> = w[range.clone()].iter().map(|x| times_f(*x)).collect();
        let mut high_bits = F8::<W>::zero();
        for b in 0..16 {
            let [mut even, mut odd] = [F8::<W>::zero(); 2];
            for (w1, w) in w1[range.clone()].iter().zip(&times) {
                for k in 0..K {
                    // Polynomial k of w1_j takes 128 bytes; bytes 8 b to 8 b + 7 hold coefficients 16 b to 16 b + 15.
                    let bytes = W::bytes(window(w1, 128 * k + 8 * b));
                    let (x, y) = (bytes.and(W::splat(15)), bytes.shr(4));
                    // Coordinate t of X^k w[j] is read from entry t + DEGREE - 1 - k of times_f(w[j]).
                    for t in 0..fq::DEGREE {
                        let w = W::splat(w[t + fq::DEGREE - 1 - k]);
                        even.0[t] = even.0[t].mac(x, w);
                        odd.0[t] = odd.0[t].mac(y, w)
                    }
                }
            }
            for (h, sum) in [even, odd].into_iter().enumerate() {
                high_bits = high_bits.add_product(&sum.loose(), &F8::new(|l| eq[16 * b + 2 * l + h]))
            }
        }
        Some([c.total(), high_bits.total()])
    };
    let parts: Option<Vec<_>> = run.map(w1.len().div_ceil(per), job).into_iter().collect();
    parts.map(|parts| from_fn(|i| parts.iter().map(|p| p[i]).sum()))
}
/// As plain::public_side.
pub fn public_side(
    challenges: &[[u8; CHALLENGE_BYTES]],
    w1: &[[u8; W1_BYTES]],
    w: &[F],
    xu: &[F],
    run: &impl Runner,
) -> Option<[F; 2]> {
    public_side_on::<Best>(challenges, w1, w, &from_fn(|b| xu[b]), run)
}
