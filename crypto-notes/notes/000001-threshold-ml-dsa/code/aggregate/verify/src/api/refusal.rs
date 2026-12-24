//! The refusals of a check of an aggregate (scheme, section 9).

/// Why an aggregate or an inner proof is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The call is malformed, the header belongs to another form, or the system is not loaded.
    Unsupported,
    /// The bytes have no valid length.
    Length,
    /// A bitmap names no key, a key that does not exist, or too many keys.
    Bitmap,
    /// The tree is deeper than the caller accepts.
    TooDeep,
    /// The bitmaps do not name the indices or entries that the caller lists.
    Cover,
    /// The signers miss the need.
    BelowNeed,
    /// The proof fails, for the reason given.
    Proof(crate::base::Error),
}
