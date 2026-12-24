//! Each emulation against digests recorded from the instructions, and against the instruction where the processor
//! has it. The build's target features choose which path of an emulation runs: a build with no flag runs the plain
//! paths, an x86-64-v3 build the AVX2 paths, and an aarch64 build the NEON paths. Where the processor has GFNI, AES-NI
//! or PCLMULQDQ, the emulations of those instructions call the hardware at run time, and the unit tests in
//! src/emu/crypto.rs hold their plain and AVX2 paths.
#![allow(unsafe_code)]
#[path = "common/affine.rs"]
mod affine;
mod common;
#[cfg(unix)]
#[path = "common/memory.rs"]
mod memory;

use aggregate_simd::emu::{self, *};
use common::*;
use harness::vectors::Vectors;

/// The bytes of a result. Neither the instructions nor Rust fix the sign and payload of a NaN.
trait Outcome: Plain {
    fn outcome(&self) -> Vec<u8> {
        bytes(self)
    }
}
macro_rules! exact {
    ($($t:ty),*) => {$(impl Outcome for $t {})*};
}
exact!(__m128i, __m256i, __m512i, u8, u16, u32, u64, i32, i64);
impl Outcome for __m512d {
    fn outcome(&self) -> Vec<u8> {
        bytes(&cast::<_, [f64; 8]>(*self).map(|x| if x.is_nan() { u64::MAX } else { x.to_bits() }))
    }
}

macro_rules! digests {
    ($([$($f:tt),+] $name:ident $(<$c:ident: $ct:ty>[$($v:tt)*])? ($($a:ident: $t:ty),*) -> $r:ty;)*) => {
        /// The digest of each emulation's results, and whether the instruction gave the same.
        fn digests() -> Vec<(&'static str, u128, bool)> {
            vec![$({
                #[cfg(target_arch = "x86_64")]
                $(#[target_feature(enable = $f)])+
                fn instruction$(<const $c: $ct>)?($($a: $t),*) -> $r {
                    core::arch::x86_64::$name$(::<$c>)?($($a),*)
                }
                #[allow(unused_variables)]
                fn run$(<const $c: $ct>)?(h: &mut Fnv, rng: &mut Rng, draws: usize, real: bool) {
                    for _ in 0..draws {
                        $(let $a: $t = draw(rng);)*
                        let emulated = emu::$name$(::<$c>)?($($a),*).outcome();
                        #[cfg(target_arch = "x86_64")]
                        if real {
                            // SAFETY: real says that the processor has each of the target features.
                            let want = unsafe { instruction$(::<$c>)?($($a),*) };
                            assert_eq!(want.outcome(), emulated, "{}", stringify!($name));
                        }
                        h.put(&emulated);
                    }
                }
                #[cfg(target_arch = "x86_64")]
                let real = $(std::is_x86_feature_detected!($f))&&+;
                #[cfg(not(target_arch = "x86_64"))]
                let real = false;
                let (mut h, mut rng) = (Fnv::new(), Rng::new(seed0(stringify!($name))));
                digests!(@run h rng real $([$($v)*])?);
                (stringify!($name), h.0, real)
            }),*]
        }
    };
    (@run $h:ident $rng:ident $real:ident) => {
        run(&mut $h, &mut $rng, 4000, $real)
    };
    (@run $h:ident $rng:ident $real:ident [$($v:tt)*]) => {
        $(run::<$v>(&mut $h, &mut $rng, 250, $real);)*
    };
}
aggregate_simd::for_each_intrinsic!(digests);

fn hold(file: &str, found: Vec<(&str, u128, bool)>) {
    let written = std::env::var("WRITE_VECTORS").is_ok();
    let path = format!("{}/vectors/{file}", env!("CARGO_MANIFEST_DIR"));
    let mut vectors =
        Vectors::open(path, "Digests of results, recorded where each instruction gave the same.");
    for (name, digest, real) in found {
        assert!(real || !written, "{name} must be recorded on a processor that has it");
        vectors.bytes(name, &digest.to_be_bytes());
    }
    vectors.finish();
}

#[test]
fn values() {
    hold("values.txt", digests());
}

#[test]
fn affine_maps() {
    let real = affine::real();
    let cases = [
        ("broadcast matrices", affine::affine_broadcast_matrices(real), real),
        ("transposes", affine::affine_transpose_constants(real), real),
    ];
    hold("affine.txt", cases.into());
}

#[cfg(unix)]
#[test]
fn memory() {
    let real = memory::real();
    let cases = [
        ("loads", memory::loads(real), real),
        ("stores", memory::stores(real), real),
        ("masked loads", memory::masked_loads(real), real),
        ("masked loads at guards", memory::masked_loads_at_guard_pages(real), real),
        ("masked stores", memory::masked_stores(real), real),
        ("masked stores at guards", memory::masked_stores_at_guard_pages(real), real),
        ("gathers", memory::gathers(real), real),
    ];
    hold("memory.txt", cases.into());
}
