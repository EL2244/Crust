//! SHA-512, the one function from outside that the check of an aggregate calls. The crate sha2 picks its own
//! kernels at run time.
use sha2::Digest;

pub(crate) fn sha512(input: &[u8]) -> [u8; 64] {
    sha2::Sha512::digest(input).into()
}
