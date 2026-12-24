# clmul

## Overview

This crate multiplies elements of GF(2^256) with reduction modulo x^256 + x^10 + x^5 + x^2 + 1, working on a pair of operands or on lists. [The pseudorandom secret sharing engine](../../seed-engine/README.md) calls into it.

By default the carry-less products are computed in software, from integer multiplications on operands whose bits are spaced apart, and unsafe code is forbidden. Enabling the feature `instruction` switches the crate to PCLMULQDQ on x86-64 processors equipped with it, and to the 512-bit form of that instruction for long lists. Where PCLMULQDQ is unavailable, the crate falls back to the software form, which is several times slower.

## Assumptions

Integer multiplications and the PCLMULQDQ instructions are assumed to execute in constant time with respect to their operands.

## Building and testing

    cargo test -p clmul
    RUSTFLAGS=-Ctarget-cpu=x86-64-v3 cargo test -p clmul

The tests turn the feature on. The build target selects which AVX forms of the instruction, the reduction and the store are used, and check.sh therefore also builds the tests for x86-64-v3 and for x86-64-v4.

## Code structure

At run time the top-level functions dispatch to the software form, the instruction or its 512-bit form. They panic on lists of unequal length. `soft` is the module that implements the software form, and its functions leave the test of lengths to the caller. Unsafe code is restricted to two modules, which are compiled only on x86-64 with the feature enabled: `hard`, for the calls to the instruction, the SSE2 and AVX2 calls and the casts between vectors and words, and `wide`, for the 512-bit loads, stores and calls. The tests also run under [AddressSanitizer and Miri](../../tools/README.md#sanitizers-and-miri).

## Verification

[Theorems in Lean](../../../lean/ties/Refine/SeedEngine) prove that the software form computes these products correctly, both for a pair of elements and for lists of the engine's elements. They belong to [`rings`](../../../lean/ties/Refine/SeedEngine/Base.lean#L27 "Refine.SeedEngine.rings"), which follows the list calls up through their callers in the engine, on lists of equal length, and covers `mix` for one to eight weights. A [Lean translation](../../../lean/ties/Rust/Clmul) of the crate is included in the repository.

The forms that call the instruction have no proofs, only tests, which check every form available on the processor and in the build against schoolbook multiplication. ct.sh runs the software form and the instruction on 128 bits (examples/ct.rs) to check that no branch or address depends on the operands. Valgrind does not run the 512-bit form, which is [traced by single steps](../../../bench/ct/wide) on lists of 59 elements with the same result.

The mutations listed in mutants.tsv test the proofs. Every one marked kill breaks some proof (one of them by hitting a limit of Lean); none marked harmless breaks any.
