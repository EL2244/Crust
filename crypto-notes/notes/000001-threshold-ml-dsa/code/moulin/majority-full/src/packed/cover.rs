//! A dealer's part of the full-degree masks of the packed form (Algorithm 2 of the packed form). Its own
//! value makes the mask at slot 0 equal its target, and it sends offsets for the other slots.
//!
//! A full-degree mask is a polynomial of degree m - 1 over the m parties of S, and it hides a target in each
//! slot. In each dealing the dealer reads its value at each other party from a stream that serves these masks
//! alone. It sets its own value so that the polynomial at slot 0, the point 0, equals its target there. It
//! sends the coordinator the polynomial less its target at each other slot. The coordinator keeps the sums of
//! these offsets, so that an opened value less a mask reads as the relation less the target in each slot.
use crate::field::Scalar;
use crate::secret::Secret;
use crate::shamir::{lagrange, mix, numbers};

/// What a dealer forms in one section of full-degree masks.
pub struct Covered<F: Scalar> {
    /// Its own value of each mask dealing.
    pub own: Secret<Vec<F>>,
    /// The offsets it sends the coordinator: k - 1 values a dealing, with the polynomial less its target at
    /// slot s of dealing g at place (k - 1) g + s - 1.
    pub told: Vec<F>,
}

/// Forms a dealer's full-degree masks in one section of the deal. `dealers` is S by rising index. `streams`
/// holds the values at the other dealers: all dealings of the first other dealer in rising order, then all of
/// the next. `ties` holds the k targets of each dealing in turn, with the target at slot s of dealing g at k
/// g + s. `slots` holds the points of the slots, the first of which is 0. A party that does not deal gets
/// empty lists.
pub fn cover<F: Scalar>(dealers: &[u8], dealer: u8, streams: &[F], ties: &[F], slots: &[F]) -> Covered<F> {
    let (m, k) = (dealers.len(), slots.len());
    let mut me = m;
    for i in 0..m {
        if dealers[i] == dealer {
            me = i;
        }
    }
    if me == m || k == 0 {
        return Covered { own: Secret::new(Vec::new()), told: Vec::new() };
    }
    let dealings = ties.len() / k;
    let points = numbers::<F>(dealers);
    // The Lagrange weights of the other dealers at each slot, and the dealer's own weight there.
    let (mut weights, mut mine) = (Vec::with_capacity(k), Vec::with_capacity(k));
    for s in 0..k {
        let all = lagrange(&points, slots[s]);
        let mut row = Vec::with_capacity(m - 1);
        for i in 0..m {
            if i != me {
                row.push(all[i]);
            }
        }
        weights.push(row);
        mine.push(all[me]);
    }
    // The part of each slot from the other dealers, at place k g + s.
    let mut parts = Secret::new(vec![F::ZERO; k * dealings]);
    mix(&streams[..(m - 1) * dealings], dealings, &weights, &mut parts, [k, 1]);
    let over = mine[0].inv();
    let mut own = Secret::new(vec![F::ZERO; dealings]);
    let mut told = vec![F::ZERO; (k - 1) * dealings];
    for g in 0..dealings {
        own[g] = over * (ties[k * g] - parts[k * g]);
        for s in 1..k {
            told[(k - 1) * g + s - 1] = parts[k * g + s] + mine[s] * own[g] - ties[k * g + s];
        }
    }
    Covered { own, told }
}
