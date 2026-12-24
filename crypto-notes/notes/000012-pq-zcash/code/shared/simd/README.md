# Vector primitives

`primitives.h` has AVX-512 kernels for arithmetic in $\mathrm{GF}(2^8)$ and $\mathrm{GF}(2^{128})$, AES, byte transposes, and 16 BLAKE3 compressions at once. It serves the prototypes of [hidden-key authorization](../../signing/hidden-key-authorization/), [inversion gates](../../short-proofs/inversion-gates/) and [their batches](../../recursion/light-wallet-batch-absorber/), [hidden hash calls](../../short-proofs/hidden-hash-call-proof/) and [the Keccak payment proof](../../short-proofs/keccak-payment-proof/). It needs GFNI, VAES and VPCLMULQDQ. `-DSB=32` selects AES-256 in place of AES-128, and a program calls `fields()` to fill the field tables before it uses them.

Three helpers build a Fiat–Shamir transcript with a 32-byte state. `hash` and `xof` use BLAKE3's compression function with a counter that holds the lane, the block number and a domain tag, so their outputs are not BLAKE3 hashes.

- `hash` absorbs a long message. It runs 16 chains side by side, each keyed by the state, with one 32-bit word of every 64 bytes in each chain. It then absorbs the 16 results with eight calls of `sx_sha`.
- `h1` absorbs up to 60 bytes and a tag with one call of `sx_sha`.
- `xof` expands the state into challenges, by compressing a zero block under successive counters.

The including program defines `sx_sha`, which compresses a 64-byte block into the state. It is SHA-256's compression function in most of them, and BLAKE3's in [one](../../recursion/light-wallet-batch-absorber/block/kernels.h).

`selftest.c` prints the AES examples of FIPS 197, and compares the BLAKE3 and field kernels with direct computations. Its first line is the command that runs it, and `selftest.out` has its output for both key lengths.
