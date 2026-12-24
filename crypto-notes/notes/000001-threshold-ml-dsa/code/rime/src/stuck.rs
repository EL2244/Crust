//! Two guards against fresh bytes that repeat, outside the steps of the protocol.
use crate::Abort;
use crate::Key;
use crate::frame::hk;
use crate::params::Form;
use crate::session::Offer;
use crate::session::Signer;
use crate::wipe::same;
use zeroize::Zeroize;

/// Passes on the result of a Commit, unless the next handle, which ends the reply, equals the handle that heads the
/// request. Then the fresh bytes have repeated, and the states and the reply are dropped. Both handles are public. The
/// guard stops a source that always gives the same bytes, and not a restored snapshot or a longer cycle.
pub fn unless_stuck<S, O>(
    request: &[u8],
    made: Result<(S, O, Vec<u8>), Abort>,
) -> Result<(S, O, Vec<u8>), Abort> {
    let (state, next, mut reply) = made?;
    if request.len() >= 64 && reply.len() >= 64 && ct::open(same(&request[..64], &reply[reply.len() - 64..]))
    {
        reply.zeroize();
        return Err(Abort::Refused);
    }
    Ok((state, next, reply))
}

impl Signer {
    /// A Commit request whose salt is replaced by a hash of the seed, the salt and 32 bytes drawn now, for commit or
    /// commit_once. A snapshot that holds an offer then draws other nonces once it is restored, if its source has moved
    /// on. The seed keeps others from seeking two salts with one hash, also if they know the bytes. The open and clear
    /// forms are refused, since their coordinators read the salt, and so is a request for another offer.
    pub fn hedged(&self, o: &Offer, request: &[u8], fresh: &Key) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::SMALL, {
            if self.g.row.form() == Form::Open || self.g.row.form() == Form::Clear {
                return Err(Abort::Refused);
            }
            if request.len() < 96 {
                return Err(Abort::Malformed);
            }
            if !self.owns(&o.owner) || !same(&request[..64], &o.hd) {
                return Err(Abort::Refused);
            }
            let salt: Key = hk(b"hedge").part(&self.seed.0[..]).part(&request[64..96]).part(fresh).public();
            let mut out = request.to_vec();
            out[64..96].copy_from_slice(&salt);
            Ok(out)
        })
    }
}
