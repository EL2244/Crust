# SLH-DSA for a small device

`slh.c` is SLH-DSA (FIPS 205) for a Cortex-M4, under `signer.h` of [the device kit](../device-kit/). It signs in two passes in 2.6 to 4.1 kB of RAM. The first pass keeps a short tag of each piece of the signature and tests the root against the one that the host supplies. The second sends a piece once its tag is the same.

`hash_sha2.h` calls the kit's SHA-256 and SHA-512 assembly. Along a chain the first five words of a block are fixed, so six rounds and part of the message schedule are prepared once. With `-DPLAIN_C` it calls a plain C compression instead. `hash_shake.h` keeps values bit-interleaved from one Keccak call to the next. With `-DLANE`, `slh.c` offers the two calls of `lane.h`, which [the wallet shell](../device-shell/) uses for transparent spends.

- `python3 run.py` compares keys and signatures byte for byte with OpenSSL 3.5, and prints cycles and memory (`run.out`; the slow sets take several minutes).
- `python3 wallet_run.py` measures one approval in the wallet shell (`wallet_run.out`).
- `python3 faults_run.py` skips instructions and flips bits in SHA2-128f, with one pass and with two (`faults_run.out`).
- `python3 kat.py` writes the known answers.

The scripts use fixed seeds.
