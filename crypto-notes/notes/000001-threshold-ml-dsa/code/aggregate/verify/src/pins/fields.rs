//! Getters of a pin.

use crate::pins::pin::Pin;
use crate::pins::pin::Which;
impl Pin {
    #[inline(always)]
    pub(crate) fn version(&self) -> u8 {
        self.version
    }
    #[inline(always)]
    pub(crate) fn lc(&self) -> u8 {
        self.lc
    }
    #[inline(always)]
    pub(crate) fn ln(&self) -> u8 {
        self.ln
    }
    #[inline(always)]
    pub(crate) fn system(&self) -> Which {
        self.system
    }
    #[inline(always)]
    pub(crate) fn label(&self) -> u64 {
        self.label
    }
    #[inline(always)]
    pub(crate) fn key(&self) -> &[u64] {
        &self.key
    }
    #[inline(always)]
    pub(crate) fn nv(&self) -> u32 {
        self.nv
    }
    #[inline(always)]
    pub(crate) fn max_words(&self) -> u32 {
        self.max_words
    }
    /// The prefix of the key, as little-endian words.
    #[inline(always)]
    pub fn prefix(&self) -> &[u8] {
        crate::pins::files::FILES[self.files][0]
    }
    /// The term list, packed, or no byte if the file does not have its pinned digest.
    pub fn terms(&self) -> &[u8] {
        held(crate::pins::files::FILES[self.files][1], crate::pins::digests::LIST_DIGESTS[self.files])
    }
    /// The pieces of the key, as little-endian words.
    #[inline(always)]
    pub fn pieces(&self) -> &[u8] {
        crate::pins::files::FILES[self.files][2]
    }
    #[inline(always)]
    pub(crate) fn value(&self) -> &[u64] {
        &self.value
    }
}

/// The file if its SHA-256 digest has these hexadecimal digits, and otherwise no byte, which does not decode.
pub(crate) fn held<'a>(file: &'a [u8], digits: &[u8; 64]) -> &'a [u8] {
    let digest = <sha2::Sha256 as sha2::Digest>::digest(file);
    let digit = |i: usize| b"0123456789abcdef"[usize::from(digest[i / 2] >> (4 - 4 * (i % 2)) & 15)];
    if (0..64).all(|i| digit(i) == digits[i]) { file } else { &[] }
}

#[cfg(test)]
mod tests {
    use super::held;
    use crate::pins::TWO_LAYER;
    use crate::pins::digests::LIST_DIGESTS;
    use crate::systems::pinned::list_test;
    use crate::table::decode::decode;

    /// The forged list lacks the whole circuit, and two mended coefficients give it the pinned values.
    #[test]
    fn a_forged_list_meets_the_value_and_not_the_digest() {
        let forged = include_bytes!("../../vectors/forged-28.trc");
        let pin = &TWO_LAYER.iter().find(|p| p.class == 28).unwrap().pin;
        assert!(list_test(&decode::<4>(forged).unwrap(), pin).is_some());
        assert!(decode::<4>(held(forged, LIST_DIGESTS[pin.files])).is_err());
        assert!(decode::<4>(pin.terms()).is_ok());
        let mut last = *LIST_DIGESTS[pin.files];
        last[63] ^= 1;
        assert!(held(pin.terms(), &last).is_empty())
    }
}
