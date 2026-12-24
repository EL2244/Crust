# Tracking secrets through whole calls

The [Lean proofs](../../SOUNDNESS.md) concern the assembly and the C source text. The tests here trace secrets through the compiled library, C and assembly together. With gcc 13 or clang 18, they find no branch, address or variable-time instruction that depends on a secret beyond the [permitted leakage](../../SOUNDNESS.md#permitted-leakage), on the portable target, the four x86-64 [targets](../../code/README.md#targets) and neon. On AArch64 only Valgrind tracks secrets. Of the variable-time instructions it flags divisions and floating point, and it does not run the SHA-3 instructions, so the tests on sha3, v2 and apple cover only what a call leaves behind. The residue test reads DIT at one point inside a call; that the mode is set wherever a secret is read relies on the [claims, the trust in the C library and the argument](../../SOUNDNESS.md#processor-modes) in SOUNDNESS.md.

```sh
./run.sh out "name of the core"    # lines of taint.tsv; half an hour on four cores
./marks.py out                     # marks.tsv and loads.tsv (x86-64); ten minutes
```

The tools are those of [tools/ct](../../../../tools/ct/README.md), built as their pages say; they read the [adapter](../ct/adapter.c) of the timing tests. Its 55 calls cover key generation, encapsulation, decapsulation, signing and the precomputation of private keys for all parameter sets, and the six hash functions on a secret message, one also with output in short pieces. These calls include key generation in which a sampler needs a third block (ML-DSA-65) or all four (ML-DSA-44 and 87), and signing with one attempt refused at each kind of check. In signing, $rnd$, $K$, $s_1$, $s_2$, $t_0$ and the message or $\mu$ are secret.

## Tests

| test | question | targets |
|---|---|---|
| [steptaint](../../../../tools/ct/steptaint/README.md) | Does a secret reach a branch, an address, a mask, a variable-time instruction or a vector multiplication outside MXCSR = 0x1fbf? Does one stay on the stack or in a register? | portable, avx2, avx512y, avx512, zen |
| [valgrind](../../../../tools/ct/valgrind/README.md) | the same for branches, addresses and divisions, bit by bit and on special values of the secrets | portable, avx2, neon |
| [scan](../../../../tools/ct/scan/README.md) | Do registers and memory differ after calls on different secrets? | all |
| [residue](../../code/tests/secrets/residue.c) | the same for stack and registers, with five sets of compiler options, also in 12 calls in which the samplers of ML-DSA are forced onto their rare paths. Is a word of $\tilde c$ or of the bytes expanded from it on the stack after signing? Does a failed key generation leave a private key of zeros? Are callee-saved registers, the control bits of MXCSR and DIT restored? Does the portable target stay within the depth that it [clears](../../code/README.md#clearing), and is that area zero but for the frames at its ends? | all |
| `make check-binding` | a control: linked for lazy binding, with glibc's loader made to bind at every call (`LD_BIND_NOT`), the residue test finds secrets on the stack; the other tests are linked with [`-z now`](../../code/README.md#requirements) | all, with glibc |

The residue test has 53 calls of its own: 41 in [calls.h](../../code/tests/secrets/calls.h) and the 12 on rare paths, for failed key generation and for a challenge that needs a second block. It needs no tool and is part of `make check`; `make check-options` runs it in ten builds, the five sets of options with gcc and with clang.

### Declassification

The C code marks each value that it may reveal: $\rho$, the rows of the public key, the numbers of coefficients that the samplers for $s_1$ and $s_2$ have accepted, whether $s_1$ and $s_2$ are in range, $\tilde c$ and the bytes expanded from it, the outcome of each check in a signing attempt, and $z$ and the hints of the accepted attempt. In a build with `-DFASTPQ_TAINT`, a mark calls the adapter, which overwrites the value with the one recorded in a first call; the exception is $z$, which is only copied and keeps its value and its taint. From the second call on the results are wrong, yet every call reveals the same values and must follow the same path. Encapsulation, decapsulation, the precomputation of ML-KEM keys and the hash functions carry no marks and are tested in the default build.

The samplers for $s_1$ and $s_2$ may reveal which candidates they refuse, something no mark can separate from the values in the same bytes. For this reason the branches on the count, the addresses and the compress instructions that show the refusals are [accepted](accept.txt), each by its kind and source line; a report on any other line fails the test. To compensate, the adapter changes the samplers' input so that every call refuses the same candidates, and steptaint requires that three calls on different secrets execute the same instructions with the same addresses and masks, inside the samplers too. For the accepted lines the [proofs](../../SOUNDNESS.md#permitted-leakage) are the stronger evidence, because a dependence on accepted values would pass there if all three calls behaved alike, and valgrind makes no such comparison. On AArch64 these lines rest on the proofs and the [timing tests](../ct/README.md).

Tests of what a call leaves behind treat the message, the context and $\mu$ as public, because [the library does not clear them](../../code/README.md#clearing). Because the portable and avx2 targets do not clear the AVX-512 registers, the tests for these targets keep the C library from using these registers or leave the registers out.

## Results

Every control was reported and no call was ([data](../results/taint.tsv)), in builds with gcc 13 and clang 18. For every parameter set, the steptaint and valgrind controls withhold the mark on $\rho$ or on the comparison of the hint count with $\omega$, and [plant](plants.sed) a branch that all calls take alike in the samplers for $s_1$ and $s_2$, in encapsulation and in decapsulation. Two hash functions get the same branch planted on their output. Under steptaint, the samplers' refusals are additionally left to vary. A control passes on any report of its kind outside the accepted lines. The control of residue leaves a copy on the stack, and scan depends on its self-test.

| test | options | cores, each on the targets that it runs |
|---|---|---|
| steptaint | `-O2` | Granite, Emerald and Sapphire Rapids, Ice Lake, Cascade Lake, Zen 5, 4, 3 and 2; portable on Ice Lake |
| valgrind | `-O1`, `-O2`, `-O3`, `-Os` | x86-64 and AArch64, no core in particular: the code is translated |
| scan | `-O2` | those of steptaint, and Neoverse V2, V1 and N1 |
| residue | those of `check-options` | these twelve, with portable on each; Apple M4 and M2 under macOS, cross-compiled with clang 22. The check against the depths in fastpq.h ran on one x86-64 and one AArch64 machine |

The marks on $\rho$, the counts, the range of $s_1$ and $s_2$, the outcomes of the checks and the hints are needed, since each, with its mark withheld, is reported as a branch or an address ([data](../results/marks.tsv)). The rows of a public key raise no report. The same goes for $\tilde c$ when one of its two marks is withheld, the one on the hash or the one on the bytes expanded from it.

[Plain loads](../../../000002-fast-p521-p384/writeup/13-constant-time.md#avoiding-plain-loads) are the simple loads into general registers whose time can depend on the data on Ice Lake. On the four x86-64 assembly targets the library reads no secret by such a load, a confidential message included ([data](../results/loads.tsv)). The glibc 2.39 `memcpy` does so when it copies the output of a hash function in pieces of 4 to 15 bytes ([mitigation](../../code/README.md#loads-on-ice-lake)). Signing copies contexts and pieces of messages with the same function; the message of the test has 50 bytes and its context is public.

The same table counts loaded words, secret or not, that reach an address or a jump with no fence between, which matters on [Zen 3 and 4](../../code/README.md#loads-on-zen-3-and-4). Such words occur in the choice of the target in api.c, in the linkage table through which the C library is called (including by the adapter), in the sampler of the challenge and in the loop over the rounds of one avx2 Keccak routine.

## Stack depth

[stack.sh](stack.sh) measures the stack depth of the ML-KEM and ML-DSA functions for every target the processor supports, in the same ten builds ([data](../results/stack.tsv)). The table is on the [code page](../../code/README.md#memory).
