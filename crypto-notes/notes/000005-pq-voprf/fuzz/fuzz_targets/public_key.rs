#![no_main]
use sylvanite_core::keygen;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let Some((w, b)) = sylvanite_fuzz::pick(data) else { return };
    drop(keygen::shorten(&w.cx, b));
    if let Ok(key) = keygen::validate(&w.cx, b) {
        assert_eq!(key.kid, w.srv.key.kid);
    }
});
