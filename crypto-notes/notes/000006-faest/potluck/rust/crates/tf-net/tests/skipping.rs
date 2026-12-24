//! `TF_SKIP_CHECK`, which is read once in a process.

use tf_core::Gf128;
use tf_net::{cheat, ensure};

#[test]
fn only_the_named_checks_and_pads_are_skipped() {
    // SAFETY: this is the only test in its process, so no other thread reads the environment.
    unsafe { std::env::set_var("TF_SKIP_CHECK", "a check;a pad") };
    assert!(ensure(false, "a check").is_ok() && ensure(false, "a").is_err() && ensure(true, "a").is_ok());
    for (name, kept) in [("a pad", 0), ("pad", 1)] {
        let (mut bytes, mut words, mut elements) = ([1; 2], [1; 2], [Gf128::ONE; 2]);
        cheat::pad(&mut bytes, name);
        cheat::pad_words(&mut words, name);
        cheat::pad_elements(&mut elements, name);
        assert_eq!((bytes, words, elements), ([kept; 2], [kept.into(); 2], [Gf128::new(kept.into()); 2]));
    }
}
