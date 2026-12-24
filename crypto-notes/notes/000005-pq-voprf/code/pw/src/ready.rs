//! Whether the web server may start a step with the service.

use crate::fail::Error;
use crate::limit::{Ledger, Limit};
use crate::quota::charge;

/// Whether the server has a unit left, so that no request goes out whose answer would not be read. Takes nothing.
pub fn ready<L: Ledger>(l: &mut Limit<L>, server: usize) -> Result<(), Error> {
    let old = l.ledger.read(server)?;
    let r = charge([l.rate, l.rate], [old, old], 1, l.now);
    l.ledger.write(server, old)?;
    r?;
    Ok(())
}
