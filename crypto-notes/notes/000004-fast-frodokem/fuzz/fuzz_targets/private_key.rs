#![no_main]
libfuzzer_sys::fuzz_target!(|input: &[u8]| fastfrodo_fuzz::compare("private_key", input));
