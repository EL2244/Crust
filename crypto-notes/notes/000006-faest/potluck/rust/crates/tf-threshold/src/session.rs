//! Agreement on what a run of the MPC is for.

use crate::{KeyShare, NodeCode, PartyId, PartySet, RoundPrice};
use faest::{Variant, hash::Digest};
use tf_core::{prg::os_random, shake::tagged_hash};
use tf_net::{Error, Net, Result, cheat, ensure};

/// The name of one presignature: a hash of the key, the [`Request`], every party's fresh nonce and
/// the presignature's place in its batch.
pub type Sid = [u8; 32];

/// The most presignatures that one request may ask for.
pub const MAX_BATCH: usize = 1024;

/// A batch of presignatures to make. Every party must be given the same request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    /// The parties that run the MPC.
    pub committee: PartySet,
    /// The members of the committee that will be able to sign: normally all but the helpers, and at
    /// least as many as the threshold.
    pub signers: PartySet,
    /// The number of presignatures.
    pub count: usize,
    /// The form in which the tree is shared.
    pub node_code: NodeCode,
    /// Trades traffic for fewer rounds of MPC, with no effect on the presignatures.
    pub round_price: RoundPrice,
}

impl Request {
    /// Asks `committee` to make `count` presignatures for `signers`, with [`NodeCode::Table`] and
    /// [`RoundPrice::ZERO`].
    pub fn new(committee: PartySet, signers: PartySet, count: usize) -> Self {
        Self { committee, signers, count, node_code: NodeCode::Table, round_price: RoundPrice::ZERO }
    }

    /// Fails unless the signers and the batch size suit `key`. Presigning checks this too.
    pub fn check(&self, key: &KeyShare) -> Result<()> {
        let &Self { committee, signers, count, .. } = self;
        if !signers.is_subset(committee) || signers.len() < key.threshold() {
            return Err(Error::Refused("the signers are too few, or not all in the committee"));
        }
        if !signers.is_subset(key.holders()) {
            return Err(Error::Refused("a helper cannot be a signer"));
        }
        if !(1..=MAX_BATCH).contains(&count) {
            return Err(Error::Refused("the batch size is out of range"));
        }
        Ok(())
    }
}

/// What a run makes, which has to match the key's variant.
#[derive(Clone, Copy)]
pub(crate) enum Purpose {
    /// FAEST′ presignatures.
    Presign,
    /// A FAEST v3 signature on the message with this digest.
    SignV3(Digest),
}

/// A request that all honest parties agree on, under names that this party has never used.
pub(crate) struct Session {
    request: Request,
    me: PartyId,
    sids: Vec<Sid>,
    label: Digest,
}

impl Session {
    /// Checks the request and compares it with everyone else's, in two rounds.
    pub fn agree(net: &mut Net, key: &KeyShare, request: &Request, purpose: Purpose) -> Result<Self> {
        let (purpose, label) = match (purpose, key.public_key.scheme.variant) {
            (Purpose::Presign, Variant::Prime) => (b"presign".to_vec(), key.public_key.label()),
            (Purpose::SignV3(mu), Variant::V3) => ([&b"sign v3"[..], &mu].concat(), mu),
            (Purpose::Presign, _) => return Err(Error::Refused("a FAEST v3 key has no presignatures")),
            (Purpose::SignV3(_), _) => return Err(Error::Refused("the key is not a FAEST v3 key")),
        };
        let &Request { committee, signers, count, node_code, round_price } = request;
        if !committee.is_subset(key.parties())
            || committee.len() != net.parties()
            || committee.position(key.me()) != Some(net.me())
        {
            return Err(Error::Refused("the committee does not match the key and the channels"));
        }
        request.check(key)?;
        net.meter().stage("agree");
        let terms: [&[u8]; _] = [
            &purpose,
            &key.group_digest(),
            &committee.to_bytes(),
            &signers.to_bytes(),
            &(count as u32).to_le_bytes(),
            &[0, node_code.id()], // The first byte is reserved.
            &round_price.0.to_le_bytes(),
        ];
        let batch = agree_on_name(net, &terms)?;
        let sid = |index: u32| tagged_hash("threshold-faest sid", &[&batch, &index.to_le_bytes()]).bytes();
        Ok(Self { request: *request, me: key.me(), sids: (0..count as u32).map(sid).collect(), label })
    }

    /// The name of each presignature of the batch.
    pub fn sids(&self) -> &[Sid] {
        &self.sids
    }

    pub fn committee(&self) -> PartySet {
        self.request.committee
    }

    pub fn signers(&self) -> PartySet {
        self.request.signers
    }

    /// What the IV and the first challenge are bound to: the key, or in v3 the message.
    pub fn label(&self) -> &Digest {
        &self.label
    }

    pub fn round_price(&self) -> RoundPrice {
        self.request.round_price
    }

    /// Whether this party will sign, as opposed to only helping with the MPC.
    pub fn is_signer(&self) -> bool {
        self.signers().contains(self.me)
    }

    /// The signers' party numbers on the committee's channels.
    pub fn signer_positions(&self) -> impl Iterator<Item = usize> + Clone + use<> {
        self.signers().positions_in(self.request.committee)
    }
}

/// [`Net::exchange`] among the parties numbered `members`, of which this party is one.
pub(crate) fn exchange(
    net: &mut Net,
    members: impl Iterator<Item = usize> + Clone,
    message: &[u8],
) -> Result<Vec<Vec<u8>>> {
    let me = net.me();
    members.clone().filter(|&party| party != me).try_for_each(|party| net.send(party, message))?;
    members
        .map(|party| if party == me { Ok(message.to_vec()) } else { net.recv(party, message.len()) })
        .collect()
}

/// Aborts unless all parties hold the same `challenge`, in one round. A member that has miscomputed a
/// challenge would send its shares of another function of the secrets, which can reveal them.
pub(crate) fn compare(net: &mut Net, challenge: &[u8], check: &'static str) -> Result<()> {
    let own: [u8; 32] = tagged_hash("threshold-faest challenge", &[challenge]).bytes();
    ensure(net.exchange(&own)?.iter().all(|theirs| *theirs == own), check)
}

/// A name for this run that covers `terms` and the channels' own name, which stands for the members and
/// for the backend with its settings. Honest parties get the same name or abort.
///
/// Each party's own nonce makes the name new to it, even after a restart or a restored backup, as long as
/// the system's randomness does not repeat.
pub(crate) fn agree_on_name(net: &mut Net, terms: &[&[u8]]) -> Result<[u8; 32]> {
    let mut nonce = os_random::<32>();
    cheat::point("session nonce", &mut nonce);
    let nonces = net.exchange(&nonce)?.concat();
    // Other sources may turn the same terms into another circuit.
    let sources = crate::SOURCE_CHECKSUM.as_bytes();
    let name =
        tagged_hash("threshold-faest session", &[terms, &[&net.name(), sources, &nonces]].concat()).bytes();
    ensure(net.exchange(&name)?.iter().all(|theirs| *theirs == name), "agreement on the session")?;
    // A later agreement or the confirmation of a resharing on these channels then covers this run.
    net.bind(&name);
    Ok(name)
}
