# Reference code for the AES-256 proof signature

This folder implements [our signature that proves knowledge of an AES-256 key](../../../notes/signing/aes-proof-signature.md), which the code calls `LS`. The reference is for test keys and is not constant-time.

It comes in [two suites](../../../notes/signing/aes-proof-signature-blake3.md) that call BLAKE3 in different ways. Start with `suite-p/`, which uses the plain hash and is the suite of the main theorem. `suite-c/` uses single keyed compressions. Each has a signer and verifier (`signer.h`), the AES relations (`relation.h`) and a Python verifier (`verify.py`). For counts of cost, `suite-c/keccak.h` puts 12-round Keccak in the place of BLAKE3.

    bash build.sh p    # or c; also writes test vectors
    bash run.sh p      # prints suite-p/test.out

You need g++, OpenSSL, x86 carry-less multiplication and the Python package blake3. For P, set `BLAKE3` to the folder of [the BLAKE3 C sources](../../../REQUIREMENTS.md).

The tests (`test.cpp`) count hash calls and try honest signatures, altered ones and false witnesses. `sets.cpp` runs one parameter set, `outer-*.cpp` make the commitments to hidden keys, and `verify-lines.cpp` verifies signatures from standard input. They check the implementation, while soundness rests on the proof. For zero knowledge, a rank test fixes the challenges and checks that the masks cover the verifier's view.

| Other tools | What they do |
|-|-|
| `params.py` | Computes the bytes, round errors and hash calls of parameter sets. Try `python3 params.py 62 5 4 480 1024 6 20` |
| `circuit/` | Shared steps for building and testing the verifier as a circuit |
| `device/` | Parts of our Cortex-M4 signers. `bench.py` compares a signer with the reference and counts cycles, and `campaign.py` injects [faults](../../../notes/signing/aes-proof-signature-faults.md). Both build their host programs from `vectors.cpp` and `reference.cpp`, and `kernels.py 24` or `32` writes the kernels and tables. They need [the emulator](../cortex-emulator/) and llvm-objdump. |

A signer on the device runs in one of three settings: bare, in the test frame of `frame.c`, or in [the wallet shell](../device-shell/), which `wallet.c` and `wallet.h` connect it to. In the shell, `firmware.py` links it, compares its bytes with the reference and counts cycles from reset to the last wipe, and `wallet_faults.py` injects faults. It fits a fixed cost and a cost for each try of the searches, and applies them to the tries of 16,000 reference signatures to get the mean cycles per signature. Of 24 fixed messages, the known-answer test takes the one whose searches end soonest. All keys, messages and noise are test values from fixed seeds. For a shown key, `req` is a digest of the host's request, and for a hidden key, `om` and `rest` are zero. The shell computes the message once, so a fault there can make it sign another digest. No setting has a timer. In the test frame, `fault_rig.c` models the fault handlers of the rerun schedule: after a trap, or 80 million cycles without a cycle mark, it jumps to the signer's entry point `resume`. The emulator does not enforce memory protection. The shell has no fault handler, so a trap leaves secrets in RAM, and "other screen" after the approval comes from the emulator: a skip beside a cycle mark leaves the mark's address in a pointer, and the stray write reaches a port, unused by this firmware, that copies the start of RAM over the record of the screen.

## Numbers in the code

Two further variants have [their own page](../../../notes/signing/aes-signature-residue-tail.md). Suite K drops the signer's searches for proof-of-work nonces (*grinding*), so it never refuses to sign. The *second form* replaces the last sumcheck and the degree test, and gives a shorter signature. All the variants use a single numbering of suites, formats, relations and hash calls; its numbers are labels and need only be distinct. A *format* is a relation together with a parameter set.

| Suite | Number | Formats |
|-|-|-|
| C, and its [SHA-256 option](../../signing/aes-proof-signature-flat-design/options/) | 1, 3 | 1–8, sealed and tag forms 12–17 |
| [K](../../signing/aes-signature-residue-tail/) | 5 | 69–80 |
| P | 6 | 81–84 |
| [The second form](../../signing/aes-signature-residue-tail/) | 7 | 85–102 |

A *relation* is the statement that a signature proves. Relation 1, called S, shows the public key. Relations 2 and 3, called P5 and P4, sign under a commitment that masks the key with five blocks of AES-256 or four of AES-128. [Section S1 of the supplement on hidden keys](../../../notes/signing/aes-proof-signature-hiding.md#s1-byte-specification) specifies all three. The sealed and tag forms use 4–6.

Suites 6 and 7 name the role of a hash call in words. The others take its number from one list.

| Number | Name | What the call computes |
|-|-|-|
| 0, 1, 2 | GID, KEY, SID | The identifier of network and parameters, the keys from the seed, and the identifier of one signature |
| 3, 4 | KC, RND | A secret digest of all that the signer's random tape depends on, and the tape |
| 5, 6, 7 | LEAF, NODE, ROOT | The Merkle tree |
| 8, 9 | ABS, COIN | The digest of a long message, and a round's challenges |
| 10, 12 | PIN, NU | The multipliers and the public matrix of a hidden key's commitment |
| 11, 13, 14 | DER, PAD, WRD | That commitment's secrets, its pad and its digest |
| 15 | SEAL | A leaf of a [sealed signature](../../../notes/signing/aes-proof-signature-flat-design.md) |
| 16, 17, 18 | TGR, TGK, TGX | The randomizer, the public key and the AES inputs of that page's tag form |
| 19, 20 | REQ, CMP | In suite K, the digest of a request under a hidden key, and the digest of the device's known-answer test |
