//! The dealt and stored form of a share: its rows and columns, then a check on them. The check names instance, party
//! and N, so a string that was torn, erased or filed under another name loads only if the hash happens to fit.
use crate::share::erased;
use crate::{Abort, Params, Share};
use mldsa::Xof;
use zeroize::{Zeroize, Zeroizing};

/// The bytes of the check.
pub const CHECK: usize = 32;

/// The check on the rows and columns of the party with this index.
fn check(p: &Params, instance: &[u8; 32], index: usize, body: &[u8]) -> [u8; CHECK] {
    let names = [index as u8 + 1, p.n() as u8];
    Xof::labelled(b"quorum-lock/stored").with(instance).with(&names).with(body).digest32()
}

/// Whether the body ends in its check. Only the verdict shows.
fn whole(p: &Params, instance: &[u8; 32], index: usize, bytes: &[u8]) -> bool {
    let mut due = check(p, instance, index, &bytes[..p.share_len()]);
    let mut differ = 0;
    for k in 0..CHECK {
        differ |= due[k] ^ bytes[p.share_len() + k];
    }
    due.zeroize();
    ct::open(differ == 0)
}

fn sealed(p: &Params, instance: &[u8; 32], index: usize, share: Share) -> Zeroizing<Vec<u8>> {
    let mut body = share.store();
    let mut last = check(p, instance, index, &body);
    let mut out = Vec::with_capacity(p.stored_len());
    out.extend_from_slice(&body);
    out.extend_from_slice(&last);
    body.zeroize();
    last.zeroize();
    Zeroizing::new(out)
}

/// The trusted dealer draws the polynomials of one instance from its seed, and gives the secret bytes of each party,
/// to send and to store. A drop wipes a string that was not resized, replaced or moved out. It refuses a seed of zeros.
pub fn deal(p: &Params, instance: &[u8; 32], seed: &[u8; 32]) -> Result<Vec<Zeroizing<Vec<u8>>>, Abort> {
    ct::wiped!(16384, {
        if erased(seed) {
            return Err(Abort::Malformed);
        }
        let mut shares = crate::share::deal(p, instance, seed);
        let mut out = vec![Zeroizing::new(Vec::new()); p.n()];
        for k in 0..p.n() {
            let index = p.n() - 1 - k;
            if let Some(share) = shares.pop() {
                out[index] = sealed(p, instance, index, share);
            }
        }
        Ok(out)
    })
}

/// Reads the bytes that the dealer gave to this party for this instance. The caller loads them once.
pub fn load(p: &Params, instance: &[u8; 32], index: usize, bytes: &[u8]) -> Result<Share, Abort> {
    ct::wiped!(16384, {
        if index >= p.n() || bytes.len() != p.stored_len() || !whole(p, instance, index, bytes) {
            return Err(Abort::Malformed);
        }
        Share::load(p, instance, index, &bytes[..p.share_len()])
    })
}

impl Params {
    /// The bytes of a stored share, with its check.
    pub fn stored_len(&self) -> usize {
        self.share_len() + CHECK
    }
}
