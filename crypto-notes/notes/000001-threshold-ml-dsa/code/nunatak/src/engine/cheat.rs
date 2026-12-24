//! A dealer and a signer that cheat, for the tests of refusals. The library builds without them unless the feature
//! cheat is on.
use super::{
    Abort, COMMIT_WORDS, Deal, Dealt, FIELD, Keys, LEVELS, NONCE_WORDS, Side, Signer, chain_coin, dealt_bytes,
};

/// What a cheating dealer changes. Every change is made before the MACs, as a corrupt dealer would make it.
#[derive(Clone, Copy, Debug, Default)]
pub struct Lie {
    /// The place of a bit of the dealt bytes to flip. The dealer then proves what it dealt.
    pub dealt: Option<usize>,
    /// A level of the dealer's own proof (from 1) and the place of a bit of it to flip. The dealer hashes the false
    /// level into its chain and draws the later coins from that chain.
    pub level: Option<(usize, usize)>,
    /// Whether to flip a bit of u' of E1's proof, which the dealer gives E2.
    pub first_final: bool,
    /// The place of a bit to flip in the pair (u', z1') of E2's proof, which the dealer gives E1.
    pub second_final: Option<usize>,
    /// The place of a bit of the digests to flip, which the dealer gives E1.
    pub digest: Option<usize>,
}

/// The dealer's message with the changes of a lie.
pub fn dealer_lying(keys: &Keys, tagged: &[u8], lie: &Lie) -> Result<(Vec<u8>, Vec<u8>), Abort> {
    let mut deal = Deal::new(keys, tagged)?;
    let mut dealt = dealt_bytes(deal.nonce.as_ref(), &deal.commit);
    if let Some(bit) = lie.dealt {
        flip(&mut dealt, bit);
        redeal(&mut deal, &dealt)?;
    }
    let views = deal.views();
    let mut run = deal.own_proof(&views, &dealt)?;
    for level in 1..=LEVELS {
        let coin = chain_coin(&deal.sid, &run.chain.digests);
        let mut bytes = run.prover.level(coin, &mut run.with_v1, &mut run.with_v2)?;
        if let Some((at, bit)) = lie.level
            && at == level
        {
            flip(&mut bytes, bit);
        }
        run.chain.add(&bytes);
        run.levels.extend_from_slice(&bytes);
    }
    let (mut for_first, mut for_second) = deal.proof_parts(&views, run)?;
    if let Some(bit) = lie.digest {
        flip(&mut for_first, bit);
    }
    if let Some(bit) = lie.second_final {
        flip(&mut for_first, 8 * 64 * (LEVELS + 1) + bit);
    }
    if lie.first_final {
        let at = for_second.len() - (LEVELS + 2) * FIELD;
        flip(&mut for_second, 8 * at);
    }
    Ok(deal.sealed(keys, &for_first, &dealt, &for_second))
}

/// Flips the bit at a place.
fn flip(bytes: &mut [u8], bit: usize) {
    bytes[bit / 8] ^= 1 << (bit % 8);
}

/// Reads both sides' dealt bits again from the changed bytes.
fn redeal(deal: &mut Deal, dealt: &[u8]) -> Result<(), Abort> {
    let mut at = 0;
    if let Some(n) = &mut deal.nonce {
        (n.dealt, at) =
            Dealt::decode(Side::Nonce, deal.plan.fresh * NONCE_WORDS, dealt, 0).ok_or(Abort::Malformed)?;
    }
    let words = deal.plan.attempts.len() * COMMIT_WORDS;
    deal.commit.dealt = Dealt::decode(Side::Commit, words, dealt, at).ok_or(Abort::Malformed)?.0;
    Ok(())
}

/// What a cheating signer changes in its bodies, which it sends under a good MAC.
#[derive(Clone, Copy, Debug, Default)]
pub struct SignerLie {
    /// A bit of its half of one opening to flip (opening, word, bit). It goes on from its own true record.
    pub half: Option<(usize, usize, u32)>,
    /// The number of a coin, among those that it shows the other signer, in which to flip a bit.
    pub coin: Option<usize>,
    /// The flag that it writes in place of 0 where a body has no coin.
    pub coin_flag: Option<u8>,
    /// The flag that it writes in place of 0 where a body has no level.
    pub level_flag: Option<u8>,
    /// Whether it passes over its own test of the other signer's proof, so that only the honest signer can stop a
    /// batch there.
    pub trusting: bool,
}

impl SignerLie {
    /// The half of an opening as sent.
    pub(super) fn half(&self, opening: usize, half: Vec<u64>) -> Vec<u64> {
        let mut half = half;
        if let Some((at, word, bit)) = self.half
            && at == opening
            && word < half.len()
        {
            half[word] ^= 1u64 << bit;
        }
        half
    }

    /// The verdict on the other signer's proof, as this signer acts on it.
    pub(super) fn verdict(&self, verdict: Result<(), Abort>) -> Result<(), Abort> {
        if self.trusting { Ok(()) } else { verdict }
    }

    /// Coin i as shown.
    pub(super) fn coin(&self, i: usize, value: [u8; 32]) -> [u8; 32] {
        let mut value = value;
        if self.coin == Some(i) {
            value[5] ^= 1;
        }
        value
    }
}

/// Writes flag in place of the body's last byte, if that byte is a flag of 0.
pub(super) fn absent(body: &mut [u8], flag: Option<u8>) {
    if let (Some(last), Some(flag)) = (body.last_mut(), flag)
        && *last == 0
    {
        *last = flag;
    }
}

impl Signer {
    /// Makes this signer cheat from its next message on.
    pub fn cheat(&mut self, lie: SignerLie) {
        *self.lie = lie;
    }
}
