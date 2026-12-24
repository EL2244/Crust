//! A hook that lets the tests of refusals change a share, which no caller of the library as it ships can do.
use crate::keygen::Share;

/// The fields of a share but its seal, lent for a change.
#[allow(missing_docs)]
pub struct Fields<'a> {
    pub party: &'a mut usize,
    pub keys: &'a mut [[u8; 32]; 3],
    pub s1: &'a mut [Vec<u32>; 3],
    pub s2: &'a mut [Vec<u32>; 3],
    pub pk: &'a mut Vec<u8>,
    pub t0: &'a mut Vec<u32>,
    pub salts: &'a mut [[u8; 32]; 3],
}

impl Share {
    /// Lends the fields for a change.
    pub fn fields(&mut self) -> Fields<'_> {
        let Share { party, keys, s1, s2, pk, t0, salts, seal: _ } = self;
        Fields { party, keys, s1, s2, pk, t0, salts }
    }
}
