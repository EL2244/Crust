//! The body of a request.
use crate::Abort;
use crate::profile::Holders;
use crate::profile::Profile;
use frazil::items::Order as Inner;

/// What a batch makes, and for whom.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// The attempts, kits and coins. Kits fill whole bundles.
    pub counts: [usize; 3],
    /// Whether the tables run on short circuits.
    pub short: bool,
    /// The first maker.
    pub turn: usize,
    /// The signers.
    pub signers: Holders,
}

impl Order {
    /// The order of the program.
    pub fn inner(&self) -> Inner {
        let [attempts, kits, coins] = self.counts;
        Inner { attempts, kits, coins, short: self.short, turn: 0 }
    }

    /// Whether the profile admits the batch.
    pub fn fits(&self, p: &Profile) -> bool {
        let whole = self.counts[1].is_multiple_of(p.slots());
        self.inner().fits(&p.inner) && whole && self.turn < p.m && p.admits(self.signers)
    }

    /// The body: 16 bytes, and then the salts of the signers.
    pub fn encode(&self, salts: &[u8]) -> Vec<u8> {
        let mut out = self.inner().encode();
        out[7] = self.turn as u8;
        out.extend_from_slice(&self.signers.to_le_bytes());
        out.extend_from_slice(salts);
        out
    }

    /// Malformed for another length, and Order for a batch outside the profile.
    pub fn decode(p: &Profile, b: &[u8]) -> Result<Order, Abort> {
        if b.len() != 16 + 64 * p.t || b[6] > 1 {
            return Err(Abort::Malformed);
        }
        let (mut counts, mut signers) = ([0; 3], 0);
        for i in 0..3 {
            counts[i] = b[2 * i] as usize + 256 * b[2 * i + 1] as usize;
        }
        for i in 0..8 {
            signers |= (b[8 + i] as u64) << (8 * i);
        }
        let out = Order { counts, short: b[6] == 1, turn: b[7] as usize, signers };
        if out.fits(p) { Ok(out) } else { Err(Abort::Order) }
    }
}
