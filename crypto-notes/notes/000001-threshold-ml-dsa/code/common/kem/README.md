# kem-bytes

Built on the crate `ml-kem`, this crate offers ML-KEM-768 and ML-KEM-1024 ([FIPS 203](https://doi.org/10.6028/NIST.FIPS.203)) as functions on byte strings. Randomness for key generation and encapsulation comes from seeds passed in by the caller. With it, the protocols set up private channels between parties.

## Requirements on the caller

Seeds must be uniformly random. Coins used in one encapsulation must never be reused.

The raw shared secret is not a channel key, because it does not bind the key or the parties. Two keys with the same z arrive at the same secret on a ciphertext that both of them reject, and `valid_key` offers no proof of possession. Besides the checks that the standard prescribes, `valid_key` and `encapsulate` will not accept a key whose vector t has an aligned block of 32 zero coefficients, as anything encapsulated to a blank key is readable by anyone; `encapsulate_checked` skips this test and is meant for callers that have already run `valid_key` on all the keys they hold. Since the secret binds neither key nor parties, the caller derives a channel key from the secret, the ciphertext, the encapsulation key, the identities of both parties and the session.

## Tests

```
cargo test -p kem-bytes
cargo run --release -p kem-bytes --example pieces    # the time of 8,192 encapsulations to one ML-KEM-1024 key
```

## Correspondence with FIPS 203

| FIPS 203 | Function |
|-|-|
| KeyGen_internal | `public_key`, `expanded_key`; `lasting_key` for a long-term seed, which gives a blank key if d is all zeros |
| Encaps_internal and the check of the key | `encapsulate`, `encapsulate_checked`, `valid_key` |
| Decaps | `decapsulate`, `decapsulate_expanded` |

## Verification

No part of this crate is verified. In the Lean models, ML-KEM is a parameter. Tests compare this crate with `aws-lc-rs`.

## Limitations

- Each call to `decapsulate` expands the key from its seed.
- Each call on secrets is followed by the crate overwriting 96 KiB of stack, or 160 KiB in builds with debug assertions ([tests/stack.rs](tests/stack.rs)). This is [a best effort](../../README.md#security-considerations), and copies that the caller makes by a move are not overwritten.
- The workspaces depend on `ml-kem` with default features disabled: its keys sit on this stack, and no call frees a block ([tests/freed.rs](tests/freed.rs)), apart from `lasting_key`, which frees a copy of the public key. For a project, this property holds so long as no crate in its build turns on the `alloc` feature of `ml-kem` or `ml-dsa`.
- `ct.sh` lists the sampling of the public matrix: inside the library, the seed for that matrix is derived from the secret seed, and nothing there declares it public.
- `==` on a `Secret` is not promised to run in constant time.
