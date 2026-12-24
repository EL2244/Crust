use std::fmt;
use tf_core::guard::{Spare, rewrap};

/// Why a session ended early. Every error is final for its session.
#[derive(Debug)]
pub enum Error {
    /// A channel or a store failed, or a peer left.
    Io(std::io::Error),
    /// The named check failed: some party, or the network, misbehaved.
    Abort(&'static str),
    /// This party declines the request, for instance because it would reuse one-time state.
    Refused(&'static str),
}

impl Spare for Error {
    fn clear_spare(&mut self) {
        let this = &raw mut *self;
        // SAFETY: each arm names the field and the variant that it has matched.
        unsafe {
            match &mut *this {
                Self::Io(error) => rewrap(this, error, Self::Io),
                Self::Abort(check) => rewrap(this, check, Self::Abort),
                Self::Refused(reason) => rewrap(this, reason, Self::Refused),
            }
        }
    }
}

/// The result of a protocol step.
pub type Result<T> = std::result::Result<T, Error>;

impl From<std::io::Error> for Error {
    fn from(error: std::io::Error) -> Self {
        Self::Io(error)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "I/O error: {error}"),
            Self::Abort(check) => write!(f, "aborted after a failed check: {check}"),
            Self::Refused(reason) => write!(f, "refused: {reason}"),
        }
    }
}

impl std::error::Error for Error {}

/// Aborts, naming `check`, unless it `passed`. Tests can observe and override checks made this way.
#[inline]
pub fn ensure(passed: bool, check: &'static str) -> Result<()> {
    if crate::cheat::verdict(check, passed) { Ok(()) } else { Err(Error::Abort(check)) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Writes `error` over stale bytes and clears its spare bytes.
    fn cleared(error: impl FnOnce() -> Error) -> Box<Error> {
        let mut place = Box::<Error>::new_uninit();
        // SAFETY: the place is allocated, then written.
        let mut place = unsafe {
            place.as_mut_ptr().write_bytes(0xee, 1);
            std::hint::black_box(place.as_mut_ptr()).write(error());
            place.assume_init()
        };
        place.clear_spare();
        place
    }

    #[test]
    fn errors_survive_the_clearing_of_spare_bytes() {
        assert!(matches!(*cleared(|| Error::Abort("a")), Error::Abort("a")));
        assert!(matches!(*cleared(|| Error::Refused("b")), Error::Refused("b")));
        assert_eq!(cleared(|| Error::Io(std::io::Error::other("c"))).to_string(), "I/O error: c");
    }

    #[test]
    #[cfg_attr(any(debug_assertions, miri), ignore = "builds with checks copy whole values")]
    fn no_stale_byte_stays_beside_the_shorter_variant() {
        let error = cleared(|| Error::Io(std::io::ErrorKind::Other.into()));
        // SAFETY: the bytes are allocated and were written.
        let bytes =
            unsafe { std::hint::black_box(&raw const *error).cast::<[u8; size_of::<Error>()]>().read() };
        assert!(!bytes.contains(&0xee));
    }
}
