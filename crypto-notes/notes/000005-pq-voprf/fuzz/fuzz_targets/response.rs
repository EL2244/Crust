#![no_main]
use sylvanite_core::client;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let Some((w, b)) = sylvanite_fuzz::pick(data) else { return };
    let ok = client::finalize(&w.cx, &w.state, b).is_ok();
    // Plain suites accept any element of the subgroup.
    assert!(ok == (b == w.response) || ok && w.cx.s.slots == w.cx.s.n_main);
});
