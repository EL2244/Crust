//! Compile-time enforcement of the supported targets and of the crate's floor.
//!
//! The theorems on the routines take words as little-endian and pointers as 64 bits wide.
//! The routines have no portable fallbacks: on x86_64 the crate assumes the `x86-64-v3` feature
//! level and on aarch64 the Neoverse N1 (Armv8.2-A) level, both enabled at compile time (the
//! crate's `.cargo/config.toml` sets them). Features above this floor are detected at run time
//! by the `cpu` module. The checks of features are skipped under rustdoc and Kani, which do not
//! receive the target rustflags; Kani thus sees only the default target features, so anything
//! gated by `cfg(target_feature = ...)` needs its own Kani coverage.

#[cfg(not(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64"),
    target_endian = "little",
    target_pointer_width = "64"
)))]
compile_error!(
    "fastfrodo supports only x86_64 and aarch64 Linux, little-endian and with 64-bit pointers"
);

#[cfg(all(
    target_arch = "x86_64",
    not(any(doc, doctest, kani)),
    not(all(
        target_feature = "avx",
        target_feature = "avx2",
        target_feature = "bmi1",
        target_feature = "bmi2",
        target_feature = "fma",
        target_feature = "lzcnt",
        target_feature = "movbe",
        target_feature = "popcnt",
        target_feature = "sse4.2",
        target_feature = "ssse3",
    ))
))]
compile_error!(
    "fastfrodo needs x86-64-v3 at compile time: build with -Ctarget-cpu=x86-64-v3 or a newer CPU"
);

#[cfg(all(
    target_arch = "aarch64",
    not(any(doc, doctest, kani)),
    not(all(
        target_feature = "neon",
        target_feature = "aes",
        target_feature = "sha2",
        target_feature = "lse",
    ))
))]
compile_error!(
    "fastfrodo needs Neoverse N1's features (neon, aes, sha2, lse) at compile time: build with -Ctarget-cpu=neoverse-n1, or with a newer CPU and -Ctarget-feature=+aes,+sha2"
);
