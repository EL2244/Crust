//! Wanted attempts, an option of the masked form for a coordinator that runs beside one signer. The Sign request ends
//! with a list of the attempts that are wanted. The local signer answers first, on all attempts, and the others run
//! their tests only on the attempts that it accepted, so that they send fewer responses in the same rounds.
use crate::Abort;
use crate::Digest;
use crate::pack::Reader;
use crate::session::Revealed;
use crate::session::Signer;
use crate::steer::Pick;

/// The picks of the attempts that a signer was asked for. The local signer hands them to the coordinator beside it,
/// which then need not steer. All of them follow from public values.
pub struct Picks {
    pub(crate) gid: Digest,
    /// The message's representative, the digests and the sum of the session, which fix its picks.
    pub(crate) mu: Digest,
    pub(crate) cms: Vec<u8>,
    pub(crate) sum: Vec<u8>,
    pub(crate) all: Vec<Option<Pick>>,
}

fn no_pick() -> Option<Pick> {
    None
}
/// Drops the pick of each attempt that is not wanted.
pub(crate) fn keep(want: &[u8], picks: &mut [Option<Pick>]) {
    for k in 0..picks.len() {
        if want[k] == 0 {
            picks[k] = no_pick();
        }
    }
}
/// The list of count bits at place at of b, whose unused bits must be zero.
pub(crate) fn read_want(b: &[u8], at: usize, count: usize, refusal: Abort) -> Result<Vec<u8>, Abort> {
    let mut r = Reader::new(refusal);
    r.skip(b, at)?;
    r.codes(b, 1, count)
}

impl Signer {
    /// Sign, under the option of wanted attempts (V23). The label of the challenges reads all picks, and an attempt
    /// that is not wanted gets the bit 0 with no coin drawn.
    pub fn sign_wanted(&self, r: Revealed, request: &[u8]) -> Result<(Vec<u8>, Picks), Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let row = &self.g.row;
            let len = row.attempts.div_ceil(8);
            if !row.wanted | row.suite.shaped() {
                return Err(Abort::Refused);
            }
            if request.len() < len {
                return Err(Abort::Malformed);
            }
            let at = request.len() - len;
            let want = read_want(request, at, row.attempts, Abort::Malformed)?;
            let (mut all, lb) = self.steer(&r, &request[..at])?;
            keep(&want, &mut all);
            let value = self.signed(&r, &lb, &all);
            Ok((value, Picks { gid: self.g.gid, mu: r.mu, cms: r.cms, sum: r.sum, all }))
        })
    }
}
