//! The judge of a recovered key.
use attacks_earned::{NEVER, algebra::forge};
use mldsa::Poly;

/// Whether s1 signs a message that nobody approved, for each stock verifier.
pub fn forges(pk: &[u8], s1: &[Poly]) -> bool {
    forge(pk, s1, NEVER).is_some_and(|sig| harness::stock::verifies(pk, b"", NEVER, &sig))
}
