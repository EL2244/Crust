# Signing under a hidden key: prototype and tests

This is the code for [the page on signing under a hidden key](../../../notes/signing/hidden-key-authorization.md). A device proves that it knows an AES key, a validator checks that proof (the *core*) without the public key, and one linear equation (the *residue*) is left for the host to prove.

The scheme is in two headers. `primitives.h` has the fields, the AES relations and the BLAKE3 compression function, from which all the oracles are built. `signer.h` has the signer, the gate that compares two runs, the validator's check and the residue. They build three parameter sets: AES-256 with `-DA256`, AES-128 by default (`-DNDW=8`), and AES-128 with 16-byte tree nodes with `-DNDW=4`.

| Command | Output | What it does |
| --- | --- | --- |
| `sh run.sh sets` | `sets.out` | Runs `scheme.c`, `faults.c` and `wire.c` on all three sets, and prints OpenSSL's two AES-256 test blocks for comparison |
| `sh run.sh device` | `device.out` | Builds `device.c` for a Cortex-M4 and runs it in `emulate.py`, for instructions, cycles, code size and RAM |
| `sh run.sh times` | `times.out` | Times Sign and Check, here on one core of an Intel Xeon Platinum 8488C |
| `sh run.sh adaptive` | `adaptive.out` | Counts the challenges that a cheating prover can answer (Lemma 2) |
| `sh run.sh linear_digest` | `linear_digest.out` | Links two cores that share a mask (Proposition 2), and forges against a variant of our scheme that hashes only a linear digest of the corrections (Proposition 5) |
| `python3 params.py` | `params.out` | Computes sizes and error terms, for these sets and one sized for profile P2 |
| `python3 irreducible.py` | `irreducible.out` | Finds the constant term of the polynomial that defines the 128-bit field |

The device run uses [the Cortex-M4 emulator](../../shared/cortex-emulator/), and needs gcc, clang and lld. Its cycles come from a cost table without wait states, and depend on the compiler. The pool's byte counts in `params.py` are taken from [the gray-box pool's script](../../systems/gray-box-pool-supply).

## Reading the output

Several tests break a rule on purpose, to show that it is needed, so a high count is often the expected one.

- `scheme.c` prints the FIPS 197 vectors and counts hash calls. It tests that honest cores pass, and that a wrong key, mask or message does not. Then it removes one rule at a time: a mask chosen late forges, two challenges on one tree give the AES key, and a zero mask gives the public key.
- `faults.c` tests that two parameter sets, or two builds, do not share signing randomness ("coins" in the output). It then skips a step in our signer, which can give the key from a single run, and tests that the gate releases nothing. It also shows that subverted firmware can hide its seed in the salt `iv0`.
- `wire.c` packs a core into the bytes that are sent, and tests that the check forces every unsent byte to zero.
- `adaptive.c` shrinks the scheme to two lanes without grinding, so that all 65,536 challenges can be tried. It runs eleven strategies. The ten that cheat pass at most two challenges each. Strategy 8 is a control that knows the key. It puts a valid witness in one lane, and so passes 256.

The prototype covers the core alone. It has no approval token, lock, display or key derivation, it passes one key to both runs, and its tests draw their inputs from `rand`. Section L of the page says how its hashing differs from the construction.
