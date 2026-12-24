# A benchmark statement on Grøstl's permutation

These headers define the statement on which we time [the proof from inversion gates](../../../notes/short-proofs/inversion-gates.md) and [its batched form](../../../notes/recursion/light-wallet-batch-absorber.md). It arranges 31 calls of Grøstl-256's permutation as two spends and two outputs. It has the shape of a payment, but uses the permutation in a non-standard way and leaves out spend authority. The commitment and the drivers are in the code folders [of the first](../../short-proofs/inversion-gates/) and [of the second](../../recursion/light-wallet-batch-absorber/).

| File | What it holds |
|-|-|
| `field.h` | Arithmetic in $\mathrm{GF}(2^{128})$, and SHA-256 compression for the transcript |
| `kernels.h` | The permutation, the prover's inner loops, and the types of statements and witnesses |
| `statement.h` | Witness generation, and the constraints that wire the calls together |
| `sample.h`, `statement_tests.h` | Random witnesses, and the honest and cheating runs that end a driver's `main` |
| `clock.h` | The timer |

The code runs in variable time, and needs x86-64 with AVX-512, VBMI, VBMI2, GFNI, VPCLMULQDQ and SHA-NI.
