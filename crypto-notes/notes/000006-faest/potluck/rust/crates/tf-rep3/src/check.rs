//! The messages of the product check, whose arithmetic is in [`tf_check`].
//!
//! Party `i` turns its replicated share into the Shamir share `g x_i + g^2 x_(i+1)`. The three lie
//! on a line, and the products of two such sharings add up to the product of the secrets.

use crate::ring::Ring;
use tf_check::tower::{G, embed};
use tf_check::{Committee, Shares, Vector};
use tf_core::Gf128;
use tf_net::{Result, cheat, ensure};

/// The Shamir share of sliced elements of GF(4) or GF(16), from the two replicated shares.
#[inline(always)]
pub fn shamir<const N: usize>(prev: [Vector; N], next: [Vector; N]) -> [Vector; N] {
    let mut share = next;
    for low in (0..N / 2).map(|pair| 2 * pair) {
        share[low] = next[low] ^ prev[low + 1] ^ next[low + 1];
        share[low + 1] = next[low] ^ prev[low + 1] ^ prev[low];
    }
    share
}

/// [`shamir`] for elements of GF(2^128).
pub fn shamir_elements([prev, next]: &[Vec<Gf128>; 2]) -> Vec<Gf128> {
    let g = embed(G);
    prev.iter().zip(next).map(|(&prev, &next)| (g * (prev ^ next)) ^ next).collect()
}

impl Committee for Ring {
    fn random(&mut self, count: usize) -> Result<Shares> {
        Ok(vec![shamir_elements(&self.random_elements(count))])
    }

    fn toss(&mut self, count: usize) -> Result<Vec<Gf128>> {
        Ring::toss(self, count)
    }

    fn reshare(&mut self, additive: Vec<Gf128>) -> Result<Shares> {
        Ok(vec![shamir_elements(&self.reshare_elements("check share", additive)?)])
    }

    /// Any two Shamir shares determine the third, so a wrong share is noticed.
    fn open(&mut self, mut shares: Shares) -> Result<Vec<Gf128>> {
        let mut own = shares.remove(0);
        cheat::point_elements("check opening", &mut own);
        self.send_elements(self.prev(), &own)?;
        self.send_elements(self.next(), &own)?;
        let prev = self.recv_elements(self.prev(), own.len())?;
        let next = self.recv_elements(self.next(), own.len())?;
        let g = embed(G);
        ensure((0..own.len()).all(|i| own[i] ^ prev[i] == g * (next[i] ^ prev[i])), "shares of the check")?;
        Ok((0..own.len()).map(|i| own[i] ^ prev[i] ^ next[i]).collect())
    }
}
