# Fuzzing, sanitizers and Miri

The crate ([terms](../writeup/names.md)) and [liboqs](https://github.com/open-quantum-safe/liboqs) return the same bytes on all inputs tried, which reach all 40 assembly routines. AddressSanitizer and Miri report nothing. The [records](../results/README.md) hold the runs; [run.sh](run.sh) lists its stages at the top.

```
fuzz/run.sh hashes                           # needs cargo alone
LIBOQS_SOURCE=DIR fuzz/run.sh                # all stages but fuzz and sanitize, which check.sh full runs
```

## Inputs

An input specifies one of the twelve parameter sets, a seed and a list of edits. From the seed, an implementation generates a key, encapsulates, loads the key from its bytes and decapsulates. The edits alter one message in transit by flipping bits, filling or copying runs of bytes, writing small 16-bit words, or changing the length. Everything the implementation returns, including refusals, must be equal on both sides.

| Target | Message edited | Functions called on it |
|---|---|---|
| `draws` | the two reads of the random source | `generate`, `encapsulate` |
| `from_seed` | the seed form, with its hash computed again or not | `from_seed` |
| `private_key` | the private key, with its hash computed again or not | `from_bytes`, `decapsulate` |
| `public_key` | the public key | `from_bytes`, `encapsulate` |
| `ciphertext` | the ciphertext | `decapsulate` |

Because liboqs takes no lengths and does not check keys, [liboqs.rs](src/liboqs.rs) puts the refusals of claims C6 to C8 of [SOUNDNESS.md](../SOUNDNESS.md#rust-code) in front of it. Release 0.16.0 has all twelve sets. Release 0.15.0 has the six ephemeral ones; with it, the other sets run only in the crate.

## Stages

Most stages run under several *selections* of routines, named as in [tools/ct](../tools/ct/README.md#cases-configurations-and-builds). A selection can only hide processor features, for which the crate is built with `--cfg fastfrodo_bench` on x86-64. The x86-64 selections are defined by what they hide from an Ice Lake, so their names hold on that processor. On another one `icx`, which hides nothing, is whatever detection chooses, and the five routines for 256-bit AVX-512 run only where detection avoids 512-bit registers.

- **hashes, liboqs.** For every set, [accumulated.txt](accumulated.txt) holds one hash of all results on 1, 5 and 2,000 fixed inputs, and how many inputs end with the encapsulated secret, another secret, a key and a refusal. The stage `liboqs` computes these lines with liboqs. The stage `hashes`, a step of `check.sh full`, computes them with the crate, which lets the comparison run on a machine without liboqs too; [results/processors.txt](../results/processors.txt) has its output on more processors. The ephemeral sets have no seed form and skip the inputs of `from_seed` (every fifth input). Few of these inputs change a length, which the tests of `code/` do.
- **reached.** Together the selections call all 24 x86-64 routines on Ice Lake, and all 16 aarch64 routines on a core with the SHA-3 instructions.
- **fuzz.** libFuzzer, through [cargo-fuzz](https://github.com/rust-fuzz/cargo-fuzz), searches for inputs on which the two sides differ, under each selection, with AddressSanitizer and debug assertions on. Constant-time code gives coverage little to follow, which leaves most of the guiding to the refusals. The recorded runs are on x86-64 with liboqs 0.16.0, while on aarch64 the comparison relies on the stored hashes.
- **planted.** Each of the six faults in [planted.txt](planted.txt), among them a comparison that skips the last words of a ciphertext, needs to change a hash and to stop a target. A copy without a fault has to pass.
- **sanitize.** The tests of `code/` run under AddressSanitizer, except for four that read registers or dead stack. It does not see loads and stores in assembly, which the Lean theorems bound.
- **miri, pointers.** [Miri](https://github.com/rust-lang/miri) interprets the Rust and checks the pointers that the wrappers pass to the routines. Because Miri cannot run assembly, [copy.py](miri/copy.py) makes a copy of the crate in which [routines.rs](miri/routines.rs) takes the place of each routine; it converts the pointers to references of the lengths that the routine may use, and runs the routine on copies. Miri must report three wrong pointers, namely one out of bounds, one from a shorter slice and one that overlaps another. It does not detect uninitialized bytes passed to a routine, and the copy omits the clearing of stack and registers, the setting of MXCSR and DIT, and the fences. Since the copy reports an Ice Lake, the names of the selections hold there on any processor with its instructions.
