//! Agreement on what a run of the MPC is for.

use crate::{KeyShare, PartySet, RoundPrice, Rule, Sid, fresh, sources};
use tf_core::shake::tagged_hash;
use tf_mpc::Abb;
use tf_net::{Error, Net, Result, cheat, ensure};

/// A batch of presignatures to make. Every party must be given the same request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    /// The parties that will be able to sign, at least as many as the threshold.
    pub signers: PartySet,
    /// Which quorums of them may sign.
    pub rule: Rule,
    /// The number of presignatures, at most 1024.
    pub count: usize,
    /// Trades traffic for fewer rounds of MPC, with no effect on the presignatures.
    pub round_price: RoundPrice,
}

impl Request {
    /// Checks the request and compares it with everyone else's, in two rounds. Returns a new
    /// name for each presignature.
    pub(crate) fn agree(&self, abb: &mut dyn Abb, key: &KeyShare) -> Result<Vec<Sid>> {
        let &Self { signers, rule, count, round_price } = self;
        key.check_channels(abb.net())?;
        check_box(abb, key.threshold())?;
        if !signers.is_subset(key.parties())
            || signers.len() < key.threshold()
            || !(1..=1024).contains(&count)
        {
            return Err(Error::Refused(
                "a batch needs t or more key holders as signers, and a size of 1 to 1024",
            ));
        }
        abb.net().meter().stage("agree");
        let (count, price) = (count as u32, round_price.0.to_le_bytes());
        let (group, rule) = (key.group_digest(), [rule as u8]);
        let terms = [&b"presign"[..], &group, &signers.to_bytes(), &rule, &count.to_le_bytes(), &price];
        let batch = agree_on_name(abb.net(), &terms)?;
        Ok((0..count).map(|i| tagged_hash("tmqom sid", &[&batch, &i.to_le_bytes()]).bytes()).collect())
    }
}

/// The whole key is in the box, so the box must withstand every set that is too small to sign.
pub(crate) fn check_box(abb: &dyn Abb, threshold: usize) -> Result<()> {
    if abb.corruptions() < threshold - 1 {
        return Err(Error::Refused("the MPC tolerates fewer than t - 1 corrupt parties"));
    }
    Ok(())
}

/// Aborts unless all parties hold the same `value`, in one round. A party that has miscomputed a hash
/// would go on with another function of the secrets, which can reveal them.
pub(crate) fn compare(net: &mut Net, value: &[u8], check: &'static str) -> Result<()> {
    let own: [u8; 32] = tagged_hash("tmqom comparison", &[value]).bytes();
    ensure(net.exchange(&own)?.iter().all(|theirs| *theirs == own), check)
}

/// A name for this run that covers `terms`, the sources and the channels' own name, which stands for
/// the members and the backend. Each party's own nonce makes the name new to it.
pub(crate) fn agree_on_name(net: &mut Net, terms: &[&[u8]]) -> Result<[u8; 32]> {
    let mut nonce = fresh::<32>();
    cheat::point("session nonce", &mut nonce);
    let nonces = net.exchange(&nonce)?.concat();
    let context = [&net.name()[..], sources()[0], sources()[1], &nonces];
    let name = tagged_hash("tmqom session", &[terms, &context].concat()).bytes();
    ensure(net.exchange(&name)?.iter().all(|theirs| *theirs == name), "agreement on the session")?;
    // A later agreement on these channels then covers this run.
    net.bind(&name);
    Ok(name)
}
