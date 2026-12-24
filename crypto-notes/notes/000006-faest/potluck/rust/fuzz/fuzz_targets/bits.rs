//! Bit matrices and the allocator.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut tf_fuzz::Input(data);
    tf_fuzz::bits::matrices(input, 700);
    tf_fuzz::bits::allocations(input);
});
