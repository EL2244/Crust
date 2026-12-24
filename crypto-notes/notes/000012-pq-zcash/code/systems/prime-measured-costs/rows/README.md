# The prime design: circuits and prover

This Rust crate writes the 13 circuits of [the ledger rules](../../../../notes/systems/prime-design-rules.md) and proves them with [the recursive prover](../../../shared/recursive-proof), at the sizes of its 128 kB variant, on plain BLAKE3 calls, with no trapdoor. A toy chain drives payments through the steps. It needs x86-64 with AVX2 and carry-less multiplication, and the prover uses AVX-512 where it can.

| Command | What it does |
| --- | --- |
| `prime-rows chain` | Makes payments on the toy chain and counts their steps. Its options are listed at the top of `src/chain.rs`. |
| `PROVE=1 prime-rows chain` | Also proves every step, and checks each released proof and block proof from its bytes. With `NEG=1` it also alters them. |
| `NEG=1 prime-rows chain` | Also tries false statements and edited witnesses, by running the relations and, for all but the wide circuits, on their constraint matrices. |
| `NEG=1 FORGE=1 prime-rows chain` | Tries only the false statements of `src/forge.rs`, on made-up children, each aimed at one test of a step. |
| `prime-rows files DIR` | Writes the circuit files, which the proof key hashes, and what [the Lean check](../../../../lean/systems/prime-lean-checks/) reads beside them. |
| `prime-rows edge` | Tests the range check on the epoch in the step LiveOpen, on matrices. |

| Script | Output |
| --- | --- |
| `run.sh` (ten minutes) | `files.out`: hash calls and rows of each circuit. `steps.out`: steps of each payment. `refused.out`: false statements by kind. |
| `times.sh`, `times.py` | `times.out`, and `times-no-gfni.out` from a build without GFNI and VPCLMULQDQ, on one core of a Xeon 8375C. Percentiles take the rank below, so of two runs they give the faster. |
| `lean.sh` | `lean.out`: the Lean check on the circuit files, the hypothesis of its theorem on the tables of one chain, and the verifier in its statement on a signature of `signer.c` |
| `deletions.sh` | `deletions.out`: for each place in the source that adds constraints, whether the tests or the Lean check notice its deletion |

The circuits verify [the design's 29 kB signature](../../../../notes/signing/recursive-hash-signer.md), whose code is in `src/signer192.rs`, and a test compares its bytes with those of [`signer.c`](../../../signing/recursive-hash-signer/). `src/circuits.rs` describes the shape of `ga`, the large circuit.

Keys, notes and filler values come from fixed seeds, and the signature's ledger identifier is a test constant. Only the prover's masks use the system's generator.

On the toy chain, the transaction identifier excludes transparent outputs, the memo and the expiry. [The ledger](../../prime-design-rules/) runs the same circuits on complete transactions. In runs that use `PAY` or `COLD`, an old epoch's tree contains nothing but the paths that are read.

**Reading `steps.out`.** Each section is headed by its options. Under `WT=910 LONGL=1`, merges grow a list to 8,190 words of 32 bytes, and a later step drops about half. Under `WAL=1`, the lists of the largest payment are filled by merging one output with itself, which the constraints accept and a validator refuses.

**Reading `refused.out`.** The run stops if a false statement is accepted. Those that change a single selector are the lines `other slot kind`, `other input kind`, `other lift`, `other mode` and `other row`. The lines `forged` are those of `src/forge.rs`. The last two lines, one for each run on the chain, also count edits, each of which flips one bit of a word in a witness or in a child's header. An edit need not be refused, since a witness has free choices, and slots that its kind of step ignores. The program counts the accepted edits without tracing each to such a word.

**Reading `deletions.out`.** It comes from a build with the feature `tamper`, in which the prover can also write a false value at a chosen place. The tests catch a place if it alone refuses some false statement, edited witness or false value. They miss most tests that a selector is a bit, the inner constraints of the signature check, and tests that a digest is nonzero, which only a hash output of 0 could fail. The Lean check runs here in its parts on the relation and the signer, and passes a deletion only if these parts do not need the constraint. Six places pass both: three tests that a digest is nonzero, and three in `src/wide.rs` that other constraints imply.
