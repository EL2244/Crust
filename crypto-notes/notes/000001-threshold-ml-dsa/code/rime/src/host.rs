//! Calls that carry duties of a host, outside the steps of the protocol: frames that bind replies to their requests, a
//! run at an expected place, a repair under an expected key, and the terms of a row.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::describe::Description;
use crate::frame::hk;
use crate::group::Group;
use crate::judge::OpenSession;
use crate::keygen::KeyGen;
use crate::params::Row;
use crate::params::Suite;
use crate::repair::repair_key;

/// The step that a request of the open or clear form asks for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Step {
    /// A first handle. Its request is a fresh name of 32 bytes, followed in clear Rime by the mode.
    Offer = 1,
    /// Commit.
    Commit,
    /// Reveal.
    Reveal,
    /// Sign.
    Sign,
    /// Respond.
    Respond,
    /// Reveal and Sign in one request, for two signers.
    Pair,
    /// Attest.
    Attest,
    /// Accuse.
    Accuse,
}

/// The 64 bytes before a reply, which name the key, the party, the step that ran and the bytes that it took.
pub(crate) fn head(gid: &Digest, party: Party, step: Step, request: &[u8]) -> Digest {
    hk(b"reply").part(gid).word(party).word(step as u16).part(request).public()
}
/// Whether a reply holds a value behind this head.
pub(crate) fn under(head: &Digest, reply: &[u8]) -> bool {
    reply.len() > 64 && reply[..64] == *head
}

impl OpenSession {
    /// Two signers: the peer's request, from its Reveal request and the Reveal value of the signer own beside the
    /// coordinator. The value is judged first, and an empty one counts as silence.
    pub(crate) fn request_pair(
        &mut self,
        g: &Group,
        own: Party,
        reveal_request: &[u8],
        own_value: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let made = self.pair_request(g, own, reveal_request, own_value);
        if own_value.is_empty() && matches!(made, Err(Abort::Nobody)) {
            self.silent(1 << (own - 1));
        }
        made
    }
}

impl Row {
    /// T.
    pub fn threshold(&self) -> u16 {
        self.t
    }
    /// N.
    pub fn parties(&self) -> u16 {
        self.n
    }
    /// The suite, and whether sessions are bound and attempts wanted.
    pub fn options(&self) -> (Suite, bool, bool) {
        (self.suite, self.bound, self.wanted)
    }
}

/// The row of a description, with its options, also before a key stands on it.
pub fn description_row(description: &[u8]) -> Result<Row, Abort> {
    Ok(Description::read(description)?.row)
}

impl KeyGen {
    /// As start, if the key of the seed stands at the place that the application expects.
    pub fn start_at(
        place: Party,
        seed: &Key,
        description: &[u8],
        fresh: &Key,
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (run, message) = Self::start(seed, description, fresh)?;
            if run.i == place { Ok((run, message)) } else { Err(Abort::Refused) }
        })
    }
}

/// As repair_key, if the confirmed data are those of the key that the group has published.
pub fn repair_key_for(
    gid: &Digest,
    seed: &Key,
    description: &[u8],
    confirmed: &[u8],
    p: Party,
) -> Result<Vec<u8>, Abort> {
    let (shown, ek) = repair_key(seed, description, confirmed, p)?;
    if shown == *gid { Ok(ek) } else { Err(Abort::Refused) }
}
