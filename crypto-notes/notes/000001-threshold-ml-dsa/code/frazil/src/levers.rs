//! Five levers that shorten what a party sends (section 12). A profile names them, one bit for each.
use crate::profile::PROFILE_BYTES;
use crate::profile::Profile;
use crate::profile::Seeds;
#[cfg(feature = "lab")]
pub use crate::tables::levers::tables;

/// (D) Shared deep coins, on the deeper tables.
pub const SHARED: u8 = 1;
/// (H) Tables on half integers. It needs SHARED.
pub const HALF: u8 = 2;
/// (A) Adders on pieces, beside one cheater.
pub const ADDERS: u8 = 4;
/// (Y) Cut terms for the wide part.
pub const CUT: u8 = 8;
/// (I) A list may show first which position passes, and then that response alone.
pub const INDEX: u8 = 16;
/// The levers that change how a nonce is drawn.
pub(crate) const DRAWS: u8 = SHARED | ADDERS;

impl Profile {
    /// The same row with these levers.
    pub fn with_levers(&self, levers: u8) -> Profile {
        Profile { levers, ..*self }
    }

    /// The same row with all levers that its degree admits.
    pub fn with_all_levers(&self) -> Profile {
        self.with_levers(SHARED | HALF | CUT | INDEX | if self.f == 1 { ADDERS } else { 0 })
    }

    /// Whether it names one of these levers.
    pub fn pulls(&self, levers: u8) -> bool {
        self.levers & levers != 0
    }
}

/// Whether a profile with levers is a plain row on all seeds, with no parts and no late approval.
pub(crate) fn valid(p: &Profile) -> bool {
    if !p.with_levers(0).valid() {
        return false;
    }
    let base = p.seeds == Seeds::All && !p.spreads() && !p.late;
    #[cfg(feature = "sealed")]
    let base = base && !p.sealed();
    let fits = p.levers < 32 && (p.pulls(SHARED) || !p.pulls(HALF)) && (p.f == 1 || !p.pulls(ADDERS));
    base && fits
}

/// The last byte holds eight times the levers more.
pub(crate) fn encode(p: &Profile) -> [u8; PROFILE_BYTES] {
    let mut out = p.with_levers(0).encode();
    out[4] |= p.levers << 3;
    out
}

/// From five bytes whose last is 8 or more.
pub(crate) fn decode(b: &[u8]) -> Option<Profile> {
    let p = Profile::decode(&[b[0], b[1], b[2], b[3], b[4] & 7])?.with_levers(b[4] >> 3);
    if p.valid() { Some(p) } else { None }
}
