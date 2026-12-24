//! What the optimiser must leave alone. run.py reads the optimised code: it finds the mark of each
//! function (of the wasm probes on wasm32 alone), and never in its twin.
use sylvanite_ct::*;

#[inline(never)]
#[unsafe(no_mangle)]
fn pure(x: &[u64; 2]) -> u64 {
    x[0] ^ x[1].rotate_left(7)
}

macro_rules! probes {
    ($($name:ident $twin:ident ($($arg:tt)*) -> $t:ty, $f:ident = $with:expr, $without:expr => $body:expr;)*) => {$(
        #[unsafe(no_mangle)]
        pub fn $name($($arg)*) -> $t { let $f = $with; $body }
        #[unsafe(no_mangle)]
        pub fn $twin($($arg)*) -> $t { let $f = $without; $body }
    )*};
}

probes! {
    twice twice_twin (x: &[u64; 2]) -> bool, f = hide_ref, core::convert::identity => pure(f(x)) == pure(f(x));
    erased erased_twin (x: u64) -> u64, f = keep::<u64>, |_: &[u64]| () => { let mut a = [x; 2]; let y = pure(&a); a = [77; 2]; f(&a); y };
    opaque64 opaque64_twin (x: u64) -> u64, f = barrier64, |m: u64| m => x & f(0);
    opaque32 opaque32_twin (x: u32) -> u32, f = barrier32, |m: u32| m => x & f(0);
    opaque8 opaque8_twin (x: u8) -> u8, f = barrier8, |m: u8| m => x & f(0);
    wasm64 wasm64_twin (x: u64) -> u64, f = wasm_barrier64, |m: u64| m => x & f(0);
    wasm32 wasm32_twin (x: u32) -> u32, f = wasm_barrier32, |m: u32| m => x & f(0);
    wasm8 wasm8_twin (x: u8) -> u8, f = wasm_barrier8, |m: u8| m => x & f(0);
}
