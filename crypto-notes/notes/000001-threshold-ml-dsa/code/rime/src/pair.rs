//! Two signers in one round trip after the message: the coordinator runs beside one signer, own, and sends the other,
//! the peer, its Reveal request together with own's seed of the pad, so that the peer reveals and signs at once. Own
//! signs after the peer's reply. With accept bits first, Respond follows as a second round. No step of a form changes.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::coordinator::Session;
use crate::gate::GATE;
use crate::gate::PASS;
use crate::gate::clear_other;
use crate::group::Group;
use crate::pack::Reader;
use crate::pack::join;
use crate::pack::sender;
use crate::params::Form;
use crate::params::Row;
use crate::session::Committed;
use crate::session::Flagged;
use crate::session::Pending;
use crate::session::Revealed;
use crate::session::Signer;
use crate::sets;
use crate::wipe::Wiped;

/// Bytes that hold the own seed, which is not sent if Sign aborts.
type Bytes = Wiped<Vec<u8>>;

/// Whether a row has two signers and a form that this order serves.
fn serves(row: &Row) -> bool {
    (row.t == 2) & ((row.form() == Form::Masked) | (row.form() == Form::Flags))
}

/// Bytes of a Reveal value of one of two signers.
fn value_len(bound: bool) -> usize {
    GATE + PASS * usize::from(bound)
}

impl Signer {
    /// Reads the peer's request for a state: a Reveal request and the other signer's Reveal value (its seed of the pad,
    /// and in a bound session its tag and gate for this party), for the application to approve. The state is used up whatever
    /// the result.
    pub fn read_pair(&self, c: Committed, request: &[u8]) -> Result<(Pending, Vec<u8>), Abort> {
        let len = value_len(self.g.row.bound);
        if (request.len() < len) | !serves(&self.g.row) {
            return Err(Abort::Malformed);
        }
        let at = request.len() - len;
        Ok((self.read_reveal(c, &request[..at])?, request[at..].to_vec()))
    }

    /// Reveal, and the Sign request that the two Reveal values give. In a bound session each seed is taken from under
    /// the gate that the other value lists, so a false gate fails the test of the seed.
    pub(crate) fn reveal_early(
        &self,
        q: Pending,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
        other: &[u8],
    ) -> Result<(Revealed, Bytes, Bytes), Abort> {
        if (other.len() != value_len(self.g.row.bound)) | (self.g.row.t != 2) {
            return Err(Abort::Malformed);
        }
        let first = sets::place(q.signers(), self.share.i) == 0;
        let (r, value) = self.reveal(q, gid, signers, ctx, msg)?;
        let theirs = Wiped::new(if self.g.row.bound { clear_other(other, &value) } else { other.to_vec() });
        let mine = Wiped::new(if self.g.row.bound { clear_other(&value, other) } else { value.clone() });
        let sds = Wiped::new(ordered(first, &mine.0[..48], &theirs.0[..48]));
        let head = Wiped::new(join(&self.handle(&r), &sds.0));
        let request = Wiped::new(join(&head.0, &theirs.0[48..]));
        Ok((r, Wiped::new(value), request))
    }

    /// Reveal and Sign at once, for the peer in the masked form, on the key, signer set, context and message that the
    /// application approved, as in reveal. It gives this party's Reveal value, then its Sign value.
    pub fn reveal_and_sign(
        &self,
        q: Pending,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
        other: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (r, value, request) = self.reveal_early(q, gid, signers, ctx, msg, other)?;
            Ok(join(&value.0, &self.sign(r, &request.0)?))
        })
    }

    /// The same where accept bits go first: the state that waits for Respond, and this party's Reveal value, then its
    /// accept bits.
    pub fn reveal_and_flag(
        &self,
        q: Pending,
        gid: &Digest,
        signers: Parties,
        ctx: &[u8],
        msg: &[u8],
        other: &[u8],
    ) -> Result<(Flagged, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (r, value, request) = self.reveal_early(q, gid, signers, ctx, msg, other)?;
            let (flagged, bits) = self.flag(r, &request.0)?;
            Ok((flagged, join(&value.0, &bits)))
        })
    }
}

/// The two seeds in the order of the signers.
fn ordered(first: bool, mine: &[u8], theirs: &[u8]) -> Vec<u8> {
    if first { join(mine, theirs) } else { join(theirs, mine) }
}

impl Session {
    /// The peer's request: its Reveal request, as reveal gave it, and the Reveal value of the signer own, which must
    /// pass the tests of Reveal first.
    pub fn pair_request(
        &self,
        g: &Group,
        own: Party,
        reveal_request: &[u8],
        own_value: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        if !serves(&g.row) {
            return Err(Abort::Refused);
        }
        self.test_early(g, own, own_value, self.peer_reveal_len())?;
        Ok(join(reveal_request, own_value))
    }
    /// Bytes of the peer's Reveal value, with which its reply begins.
    fn peer_reveal_len(&self) -> usize {
        value_len(self.is_bound())
    }
    /// The Reveal value and the Sign value in the reply of the peer, for revealed and signed. A reply that is empty,
    /// or that ends with the Reveal value, counts as silence.
    pub fn split_reply(&self, peer: Party, reply: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Abort> {
        let mut r = Reader::new(sender(peer, reply));
        let value = r.take(reply, self.peer_reveal_len())?;
        Ok((value, r.rest(reply)?))
    }
}
