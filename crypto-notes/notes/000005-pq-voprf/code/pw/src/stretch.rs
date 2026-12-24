//! Argon2id costs.

use crate::fail::Error;
use crate::strings::{get32, put_u32};
use alloc::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stretch {
    pub kib: u32,
    pub passes: u32,
    pub lanes: u32,
}

impl Stretch {
    /// Refuses less than 19 MiB or than two passes over that, more than 2 GiB, more than 4 GiB over all
    /// passes, or lanes outside 1..=16.
    pub fn new(kib: u32, passes: u32, lanes: u32) -> Result<Stretch, Error> {
        let work = kib as u64 * passes as u64;
        let memory = kib >= 19 << 10 && kib <= 1 << 21;
        if memory && work >= 38 << 10 && work <= 1 << 22 && lanes >= 1 && lanes <= 16 {
            Ok(Stretch { kib, passes, lanes })
        } else {
            Err(Error::Malformed)
        }
    }

    pub fn bytes(&self) -> Vec<u8> {
        let mut b = Vec::new();
        put_u32(&mut b, self.kib);
        put_u32(&mut b, self.passes);
        put_u32(&mut b, self.lanes);
        b
    }

    pub fn read(b: &[u8]) -> Result<(Stretch, &[u8]), Error> {
        let (kib, b) = get32(b)?;
        let (passes, b) = get32(b)?;
        let (lanes, b) = get32(b)?;
        Ok((Stretch::new(kib, passes, lanes)?, b))
    }

    pub fn same(&self, other: &Stretch) -> bool {
        self.kib == other.kib && self.passes == other.passes && self.lanes == other.lanes
    }
}
