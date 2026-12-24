//! What set-up, store and sessions read of a party's signing key: its name, the committee and the pair keys.
use crate::error::{Abort, check};
use crate::params::MOST_PARTIES;
use glaze::draw::Draw;
use glaze::session::pairs_apart;
use glaze_joined::keys::{Group, Key};
use zeroize::Zeroizing;

/// A party of a key.
pub struct Member {
    key: [u8; 64],
    party: usize,
    threshold: usize,
    /// The pair keys by party, with the own key at the own place.
    pairs: Zeroizing<Vec<[u8; 32]>>,
}

impl Member {
    /// The party of a loaded key in the plain or the tossed form, if its N keys are not zero and all differ.
    pub fn of(group: &Group, key: &Key) -> Result<Member, Abort> {
        ct::wiped!(1 << 12, {
            check(Abort::Task, key.serves(group) && group.row.form.bare() && group.row.form.level == 192)?;
            Member::tested(key.group, key.id, group.row.core.t, &key.pairs)
        })
    }

    fn tested(key: [u8; 64], party: usize, threshold: usize, pairs: &[[u8; 32]]) -> Result<Member, Abort> {
        let n = pairs.len();
        check(Abort::Task, 2 <= threshold && threshold <= n && 4 <= n && n <= MOST_PARTIES && party < n)?;
        let mut all = Vec::with_capacity(n);
        for j in 0..n {
            all.push(j);
        }
        check(Abort::Task, pairs_apart(pairs, &all, usize::MAX))?;
        Ok(Member { key, party, threshold, pairs: Zeroizing::new(pairs.to_vec()) })
    }

    /// For tests: a member with no signing key.
    #[cfg(feature = "lab")]
    pub fn made(key: [u8; 64], party: usize, threshold: usize, pairs: &[[u8; 32]]) -> Result<Member, Abort> {
        Member::tested(key, party, threshold, pairs)
    }

    /// The name g of the public key.
    pub fn key(&self) -> &[u8; 64] {
        &self.key
    }

    /// The party's number, from 0.
    pub fn party(&self) -> usize {
        self.party
    }

    /// T.
    pub fn threshold(&self) -> usize {
        self.threshold
    }

    /// N.
    pub fn parties(&self) -> usize {
        self.pairs.len()
    }

    /// For tests: the own key.
    #[cfg(feature = "lab")]
    pub fn own(&self) -> &[u8; 32] {
        self.pair(self.party)
    }

    /// A digest of the name, the party, T and all N keys. It stays secret.
    pub(crate) fn digest(&self) -> Zeroizing<[u8; 32]> {
        let mut all = Zeroizing::new(Vec::with_capacity(32 * self.pairs.len()));
        for j in 0..self.pairs.len() {
            all.extend_from_slice(&self.pairs[j]);
        }
        Zeroizing::new(
            Draw::new("glaze-lasting/member", &[&self.key, &[self.party as u8, self.threshold as u8], &all])
                .key(),
        )
    }

    /// The key with party j, which is the own key at the own number.
    pub(crate) fn pair(&self, j: usize) -> &[u8; 32] {
        &self.pairs[j]
    }
}
