# A Keccak payment proof with sixteen challenges: code

A prover and a scalar verifier for [the proof](../../../notes/short-proofs/keccak-payment-proof.md) of 27 TurboSHAKE128 calls and 640 product constraints, with the scripts behind its numbers.

| Path | What it holds |
| --- | --- |
| `proof/` | The prover, the verifier, the payment's constraints and the tests |
| `columns/` | The commitment by hashed Reed–Solomon columns, with vector and scalar BLAKE3 and TurboSHAKE128 |
| `counts.py` | Sizes, step errors, the search for a grinding nonce, hiding terms, batch estimates and the rank of the row opening (output in `counts.out`) |
| `predicate.py` | A comparison of the verifier's constraints with the predicate of Section H (output in `predicate.out`; needs numpy and the built programs) |
| `times.py` | Times of the prover and the verifier (output in `times.out`) |
| `hints.c` | A check of the two-hint equations on all 4,096 cases, and a search over all single hints (output in `hints.out`; its first line says how to compile it) |

The 57 and 55 bits in `counts.out` are what the rewinding bound of Section E guarantees for a batch. They are not the cost of an attack.

## Running it

`sh build.sh` builds everything into `bin/`. It needs clang, and AVX-512 with GFNI, VAES and VPCLMULQDQ. `sh run.sh` runs the tests and prints `run.out`. Parameters come from the environment: the defaults are the main set, and `run.sh` lists the faster set.

`BENCH=1 bin/proof` prints cycle counts for the prover's stages, and times. A second argument flushes the caches before each proof, `ML=1` touches all pages first, and `HP=1` asks for large pages.

The code is not constant-time, its randomness comes from fixed test seeds, and the hooks for the cheating tests are compiled into the prover and the verifier. `run.sh` runs the two replay attacks of Section G against the prover as built, and again with a defense switched off. With `NOPAR=1` the seed does not depend on the grinding parameter, and one request under four such parameters reveals the witness (`REPLAY`). With `UNBLINDED=1` the table check is not blinded, and eight replays locate an input's column in the table (`LOCATE`). The key for seeds and tags depends on a digest of the sources, which `run.sh` replaces by a constant so that its output stays fixed.

## The payment

The predicate appears in Section H of the page, and the cheat names in `run.out` point to these features of it.

- **Eras.** Nullifiers change with the era, a period of the chain. The table holds the roots of the current era and of the one before, and a note from the earlier era shows a nullifier for each.
- **Filed amounts.** A fee may be set after proving. A ledger would file it beside the first output, which must cover a public cap, and it is deducted when that note is spent. An issued note has its whole value filed in this way.
- **Checkpoint mode.** The second input is read but not spent, and a later proof may start from the value that it leaves.
- **A second asset** may be spent beside the first.
- **A copied word.** An output may copy the 32-byte word under the key binding, which records who made it.
- **The simulation trapdoor** of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). A preimage of a fixed digest frees the public outputs, so that [a privacy argument](../../../08-zero-knowledge.md) can simulate proofs without programming a hash. The digest is a public constant, so nobody generates a secret, but whoever found a preimage could forge proofs. Only the tests of this branch set the digest from a known input.

## Reading `run.out`

For the honest and cheating provers, `a/b` means that the verifier accepted `a` proofs of `b`.

- `self` counts the witnesses that the prover's own check refuses. Their proofs are given to the verifier anyway.
- `lanes` counts violated constraints. In the size lines, it is the number of constraints outside the carry chains and table rows.
- `removed` counts acceptances once the single violated constraint is switched off, which shows that this constraint is what stops the cheat.
- `short` is the verifier's error code on a truncated proof.
- `without table check` and `columns not hashed` are controls, with a check switched off.

After the witness is made, the tests `stale input` and `input flips` alter one bit of a hash input. A dummy input has some cells that nothing constrains, and flipping a bit among them leaves the witness true, so the verifier is right to accept it. Both acceptances under `stale input` are flips of that sort: each modifies the top Merkle node of a dummy input, whose root is checked against nothing. `input flips` decides truth from the constraints themselves, making it a test of the proof system. In `predicate.out`, only one constraint can be removed without detection. It tests the second asset on output 0, which is native in every case.

The verifier's count of hash calls varies with the opened columns. The rank test of the whole view needs a mask row that is a multiple of 16 bytes wide, so it runs on the faster set.
