//! What the targets share. An input picks one valid string by its first byte, and its other bytes are edits to it.
pub mod edit;

/// A target from a call that makes a state with valid strings, and a test on the state, a number and changed bytes.
#[macro_export]
macro_rules! target {
    ($valid:expr, $test:expr) => {
        thread_local!(static MADE: (State, Vec<Vec<u8>>) = $valid());
        libfuzzer_sys::fuzz_target!(init: MADE.with(|_| ()), |data: &[u8]| {
            let [k, edits @ ..] = data else { return };
            MADE.with(|(state, all)| {
                let k = *k as usize % all.len();
                if let Some(bytes) = $crate::edit::edit(edits, all[k].clone(), k, all) {
                    $test(state, all, k, bytes)
                }
            })
        });
        libfuzzer_sys::fuzz_mutator!(|data: &mut [u8], len: usize, most: usize, seed: u32| {
            let own = $crate::edit::mutate(&mut data[..most], len, 1, seed);
            own.unwrap_or_else(|| libfuzzer_sys::fuzzer_mutate(data, len, most))
        });
    };
}
