# BLAKE3 proofs that verify other proofs

This is the prover for the BLAKE3 proofs that aggregate wallet proofs, together with their verifier written as constraints. The `build.sh` scripts of [the terminal block proof](../../short-proofs/recursive-backend-block-proof), [the flat wallet proof](../../short-proofs/flat-wallet-proof), [the tower's block proof](../../short-proofs/short-tower-block) and [the hidden layers](../../zero-knowledge/hidden-proof-layers) compile it. It uses `../binary-kernels` and `../flat-proof`, needs AVX-512 with VBMI, GFNI, VPCLMULQDQ and the SHA instructions, and is not constant-time.

`-DFORM` selects a batch of wallet proofs (1), a ranked merge of batches (2), an inner top, which verifies a block's batches in one proof (3), or the same top with masks and under BLAKE2b (4). The programs read a circuit, its format, and a list of the admitted formats. The list is a file named reg.txt in the working directory. [The batch test](../../short-proofs/flat-wallet-proof/batch/test.sh) writes all three, and `common/formats.h` gives the syntax of the list.

- `batch/` builds, checks and runs the circuits, and holds the commitment, the transcript and the verifiers. The code calls a circuit a *program*, a constraint a *row* and a proof a *node*.
- `common/` proves the BLAKE3 calls in bulk, and has the table encoding and evaluation kernels. It also has the SHA-256 oracle for *foreign* proofs, which no circuit verifies.

`-DTYPES` names a header with other kinds of program, as in [the one-proof design's steps](../../systems/one-proof-design/steps/). [The one-layer seal](../sealed-cells/seal) compiles the commitment and the BLAKE3 layers with a hash of its own, named by `-DORACLE` and `-DORACLE_PATHS`.

Among the environment variables, `BITS` prints each level's parameters and error bounds, `DBG` prints the prover's self-checks, and `KEEP=1` holds the first codeword in memory instead of recomputing the opened parts. `DEL=n` is for control tests, and only builds with `-DHOOKS` read it. In those builds it makes a compiler omit check `n` (or add a constraint, for 96 to 98 in a ranked merge), and lets a ranked merge load such a circuit as a child.
