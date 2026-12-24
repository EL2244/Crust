//! The engine that gives a run its dealt values (Algorithm 1, section 3 of specs/moulin-majority.md) and its check
//! (Algorithm 2, section 4), and a party's own draws.
//!
//! Parties hold each dealt value as shares of a polynomial of degree f. The module `deal` makes the shares,
//! and the module `check` tests the revealed values and the degree of the shares. prep.rs joins the deal
//! with the rounds, and `check` runs its own rounds.
use crate::field::Fp;
use crate::hash::{Stream, g_under};
use crate::link::Link;
use crate::quorum::Side;
use crate::secret::Secret;
use crate::wire::write_values;

pub mod check;
pub mod deal;
pub mod gauss;
pub mod widths;

/// One entry of data for each field of a step.
pub type Data = Vec<Vec<u8>>;

/// A dealer's term of a sum over the dealers, as in Reveal: its values times its Lagrange weight, plus its
/// pad over the dealers for the current round.
pub fn padded(link: &Link, mut values: Secret<Vec<Fp>>) -> Vec<u8> {
    let weight: Fp = link.quorum.weight(Side::Dealers, link.place);
    let mut k = 0;
    while k < values.len() {
        values[k] = values[k] * weight;
        k += 1;
    }
    link.pad_run("show pad", link.round, Side::Dealers, &mut values);
    write_values(&values)
}

/// The key under which a key generation draws its wide values after the commit point. It is fresh in each
/// run, never disclosed, and erased once these values are drawn. A batch may have to disclose its early
/// secrets after a failure, so a batch must never draw from this key. A key of zeros would make each draw
/// public.
pub struct DrawKey(Secret<Vec<u8>>);

impl DrawKey {
    /// The key, read from a fresh stream of its own.
    pub fn fresh(mut fresh: Stream) -> Self {
        let mut key = Secret::new(vec![0; 64]);
        clearing_near!(fresh.fill(&mut key));
        Self(key)
    }

    /// Whether either half of the key is all zeros. It reads every byte and tests once at the end, so the
    /// time does not depend on the key.
    pub fn empty(&self) -> bool {
        let (mut low, mut high) = (0, 0);
        for i in 0..32 {
            low |= self.0[i];
            high |= self.0[32 + i];
        }
        core::hint::black_box((low == 0) | (high == 0))
    }

    /// The stream G("draw", key, name, index). A run reads each stream once.
    pub fn stream(&self, name: &str, index: u16) -> Stream {
        g_under(&self.0, "draw", &[name.as_bytes(), &index.to_le_bytes()])
    }
}
