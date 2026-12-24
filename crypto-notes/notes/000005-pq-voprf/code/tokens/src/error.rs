//! Errors.

/// The enum has another name because Aeneas needs enum names to differ between crates.
pub type Error = TokenError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenError {
    /// A message, header or directory does not parse.
    Malformed,
    /// The token type is unknown, or is not the one configured.
    Unsupported,
    /// A directory or a set of keys breaks a rule.
    Directory,
    /// No key can be selected now, or the token names no valid key.
    NoKey,
    /// The extensions are missing, not on the list of allowed values, or given for a type that takes none.
    Extensions,
    /// The challenge is not for this origin or issuer, or the token is not for a current challenge.
    Challenge,
    /// The token's authenticator is wrong.
    Forged,
    /// The token has been redeemed before, or the record that would show it has been dropped.
    Spent,
    /// A record cannot be read or written.
    Store,
    /// Too many sessions with this issuer have failed.
    Budget,
    /// No stored token fits, and the client does not ask on demand.
    Empty,
    /// The issuer refused the request, or answered a batch in part.
    Refused,
    /// A server could not be reached.
    Network,
    /// An error of the OPRF, by the caller's number for it.
    Oprf(u8),
}
