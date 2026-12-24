//! The numbers that rime-earned takes as rows, for tests on builds with no test feature.
#![forbid(unsafe_code)]

/// The rows that rime-earned finds.
pub fn earned_rows() -> Vec<u8> {
    (0..=255).filter(|&r| earned::Row::find(r).is_some()).collect()
}
