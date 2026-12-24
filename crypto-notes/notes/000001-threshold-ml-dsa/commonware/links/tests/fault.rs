//! A fault under a vote key ends signing under identity keys. The mark is common to the process, so this test
//! has a program of its own.
use chain_links::identity::{MlDsa65, NamedKey, PrivateKey};
use chain_scheme::{Backend, Plain};
use commonware_cryptography::Signer;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::Ordering::SeqCst;

#[test]
fn identity_keys_stop_at_the_common_mark() {
    let (whole, named) = (PrivateKey::<MlDsa65>::from_seed(1), NamedKey::<MlDsa65>::from_seed(2));
    let signs = || {
        let first = catch_unwind(AssertUnwindSafe(|| drop(whole.sign(b"space", b"message"))));
        let second = catch_unwind(AssertUnwindSafe(|| drop(named.sign(b"space", b"message"))));
        (first.is_ok(), second.is_ok())
    };
    assert_eq!(signs(), (true, true));
    Plain::faulted().store(true, SeqCst);
    assert_eq!(signs(), (false, false));
}
