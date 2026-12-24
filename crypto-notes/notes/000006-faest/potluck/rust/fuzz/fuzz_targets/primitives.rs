//! The primitives against other implementations.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| tf_fuzz::primitives::run(&mut tf_fuzz::Input(data)));
