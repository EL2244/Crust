#![no_main]
use sylvanite_core::server;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let Some((w, b)) = sylvanite_fuzz::pick(data) else { return };
    assert_eq!(server::load_sk(&w.cx, b).is_ok(), b == w.sk);
    if let Ok(ek) = server::load_ek(&w.cx, b) {
        assert_eq!(server::put_ek(&w.cx, &ek), b);
    }
});
