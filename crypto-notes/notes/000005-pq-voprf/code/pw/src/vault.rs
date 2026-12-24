//! The place of the decoy secret.

use crate::fail::Error;
use alloc::vec::Vec;

/// The stored decoy secret. `write` fails if another caller has changed it.
pub trait Cell {
    fn read(&mut self) -> Result<Option<Vec<u8>>, Error>;
    fn write(&mut self, new: Option<Vec<u8>>) -> Result<(), Error>;
}
