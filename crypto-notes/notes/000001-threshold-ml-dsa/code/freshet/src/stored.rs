//! The stored form of a holding: its bytes, then a check on them. A torn string passes with chance 2^-256 for a random G.
use crate::Abort;
use crate::holding::Holding;
use crate::prepare::party::Finished;
use crate::table::Table;
use nilas::hash::g;
use zeroize::{Zeroize, Zeroizing};

/// The bytes of the check.
pub const CHECK: usize = 32;

/// The check on the bytes of a holding, which name its party and table.
fn check(body: &[u8]) -> Vec<u8> {
    g(b"freshet/stored", body, CHECK)
}

/// Whether the string ends in the check on its first len bytes. Only the verdict shows.
fn whole(bytes: &[u8], len: usize) -> bool {
    let mut due = check(&bytes[..len]);
    let mut differ = 0;
    for k in 0..CHECK {
        differ |= due[k] ^ bytes[len + k];
    }
    due.zeroize();
    ct::open(differ == 0)
}

fn sealed(fresh: &[u8]) -> Zeroizing<Vec<u8>> {
    ct::wiped!(4096, {
        let mut last = check(fresh);
        let mut out = Zeroizing::new(Vec::with_capacity(fresh.len() + CHECK));
        out.extend_from_slice(fresh);
        out.extend_from_slice(&last);
        last.zeroize();
        out
    })
}

/// The string to store, from the end of a preparation. Without lab, no call seals bytes that a host has read back.
pub fn seal(done: &Finished) -> Zeroizing<Vec<u8>> {
    sealed(&done.holding)
}

/// The same on any bytes, for the ideal dealer and for tests.
#[cfg(feature = "lab")]
pub fn seal_bytes(bytes: &[u8]) -> Zeroizing<Vec<u8>> {
    sealed(bytes)
}

/// Reads the stored holding of party me for this table. The whole string of another party passes the check, so the
/// number that it names is compared last.
pub fn load(table: &Table, me: usize, bytes: &[u8]) -> Result<Holding, Abort> {
    ct::wiped!(4096, {
        if bytes.len() < CHECK || !whole(bytes, bytes.len() - CHECK) {
            return Err(Abort::Malformed);
        }
        let holding = Holding::load(table, Zeroizing::new(bytes[..bytes.len() - CHECK].to_vec()))?;
        if holding.me() == me { Ok(holding) } else { Err(Abort::Members) }
    })
}
