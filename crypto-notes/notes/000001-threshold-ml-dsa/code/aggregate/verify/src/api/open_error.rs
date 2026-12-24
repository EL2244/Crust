//! The refusals of Open (scheme, section 5).

/// Why Open refuses a header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenError {
    /// The bytes do not hash to the identifier.
    WrongId,
    /// The bytes are not the words of a header.
    Malformed,
    /// The first byte is not the version byte of the form.
    UnknownVersion,
}
