#![no_main]
use sylvanite_core::keygen;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let Some((w, b)) = sylvanite_fuzz::pick(data) else { return };
    drop(keygen::load_short(&w.cx, b));
});
