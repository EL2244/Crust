# aggregate-without-vector

This crate repeats, in full, the runs of [aggregate](../../aggregate/api) on its default build, with the provers over a verifier that lacks both `clmul` and `vector`. It compiles that crate's [tests/forms.rs](../../aggregate/api/tests/forms.rs) against the same vectors, and one additional test, local to this crate, confirms that both features are disabled.

    RUSTFLAGS=-Ctarget-cpu=native cargo test -p aggregate-without-vector

Most runs require an AVX-512 build. Select only this package, because Cargo unifies features across all packages in one command.
