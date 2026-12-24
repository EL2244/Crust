# Code for the commit-first block proof

This is a prover and a verifier for [the commit-first block proof](../../../notes/short-proofs/commit-first-block-proof.md) and for the four-layer proof, with the tools that compute their round errors and check their layouts. A *wire* is the proof as sent, and a *record* is the full transcript decoded from it.

## Running it

`build.sh [main tests portable four-layer block]` compiles these sources, and folders in `../../shared`, into binaries in `bin/`. All targets but `portable` need AVX-512 with VBMI, VBMI2, GFNI and VPCLMULQDQ.

These runs need nothing else.

- `demo.sh` proves a sample circuit of 2,048 hash calls under each of the four commit-first shapes, checks the wire and prints its length (`demo.out`). The sample fills as many rows as the block circuit.
- `tools/certify.py shapes.txt shapes-104.txt [src/certified.h]` computes the bits of every sample, test and query round for uniform challenges (`certify.out`), and can list the shapes that pass. `four-layer/certify.py` does the same for its shapes.
- `tools/figures.py` computes what follows from the shapes alone (`figures.out`): lengths, the lists of Lemma 9, the errors of Theorem 3 with the page's constants, the cost of the trees, of the searches for positions and of extraction in Theorem 10, and the bits at the Johnson radius. It needs numpy and scipy.
- `tools/abort.py shapes.txt four-layer/shapes.txt` computes the chance that an attempt aborts (`abort.out`).
- `tools/seal_shapes.py` retunes the seal for longer times, and checks each shape's rounds (`block/seal_shapes.out`).
- `tests/run.sh` tests the oracle against the BLAKE3 specification, and tries mutated layouts, flipped bits and cheating provers, the last also with single checks removed (`run.out`). It uses a small sample circuit and a small, uncertified shape. `four-layer/test.sh` does the same for that proof, where `replay.py` repeats the hash calls with a library's SHAKE128 and compares the bits ground with the page.

The next runs take a directory DIR with the sixteen circuits, laid out the way [`shared/recursive-proof`](../../shared/recursive-proof) writes them. Build `master-table` in `../recursive-backend-block-proof`, and `block/close-input` with `cargo build --release`.

- `close-input inputs DIR N` proves two payments, merges them and closes the block N times with the seal. It writes the statement and each witness of the block circuit into DIR. `close-input large` takes the files that `forge.sh` leaves and times a block that lists 4,095 payments. `close-input seals DIR N block/seal_shapes.out` times the retuned seals.
- `block/run.sh DIR` closes and checks that block under all six shapes, flips bits in the string, checks the layouts, and offers files with an uncertified shape or another rank (`run.out`). `block/times.sh` writes the times to `block/times.out`, and `tools/size_figure.py` plots them.
- `block/johnson.sh DIR` takes the circuits of the 104 kB variant and proves that variant's block circuit under the shapes in `shapes-104.txt` (`johnson.out`).
- `block/forge.sh DIR` strikes two constraints from a registered circuit and forges a block (`forge.out`). The struck files accept the forgery. The original files refuse its accumulator, and the struck circuit files do not hash to the registry key.
- `tools/counter_census.py DIR/c.*` checks that no hash call in a circuit has the oracle's prefix in its counter (`counter_census.out`). `tools/counter_scan.py DIR` makes that check for the code outside circuits: it runs a test chain and logs the prefix of every BLAKE3 counter (`counter_scan.out`).
- `tests/lean_agreement.sh [DIR]` compiles the Lean verifier, the layout checkers of both proofs and the census of counters, none of which depends on Mathlib. It compares the verifier's verdicts on honest, cheating and altered proofs with those of the C++ check, runs the other checks on the circuit files, and tests the prover's table against the relation that the theorems extract (`lean_agreement.out`).
- `tests/lean_completeness.sh [DIR]` runs `cgOk` and `backOk`, the Lean tests behind completeness, on the layouts of a small circuit and of the block circuit. It also alters some of the layouts, and each altered one is rejected by at least one of the two tests (`lean_completeness.out`).

## The folders

- `src/` has the commit-first prover, the reference verifier, the wire codec and a fast check, which runs a program that the reference verifier emits. The proof has no mask, and the prover uses no randomness. The oracle is tagged BLAKE3, as in Section 5 of the page.
- `four-layer/` builds the sources in `../flat-wallet-proof/dials` without masks, salts or key, and has the shapes in that folder's format, with the rank as a fifth word after the colon. Its hash tags have kinds from 160 up, which the wallet proofs do not use. The decoder sets the masks to zero and the reference verifier does not test them, so the page's V is the check of a wire. `bin/four-layer/shape_search` finds shapes.
- `block/` closes and checks a whole block: root, header hash, proof and accumulator. Its circuit files join the check's program, the registry key and the master table of `../recursive-backend-block-proof/recursive-design`.
- `tools/layout_check.py` checks that a layout implies its circuit, comparing constraints by 64-bit fingerprints. `tools/blake3_rows.py` compares a call's constraints with the BLAKE3 specification.
- `portable/make_portable.py` writes a commit-first prover and check for AVX2, with the same wire bytes. Both it and `tests/row_hooks.py` patch a copy of `src/` by exact text, so a change to the source may need a change to them.

## Shapes

Each line of `shapes.txt` has a name, a shape string and the number of rows in the first table. In the page's letters, the string lists:

1. For the first table: J, q, tx, d, the number of samples, a, the bits ground before the positions, the circuit's id, log2 of κ, and gg. The table has n = (tx mod 32)·2^d columns, and tx div 32 is the cap on siblings. Every round is held to an error of 2^-(125 + gg).
2. Five fields that must be 1, 0, 0, 0, 4.
3. For the second table: J, log2 of κ, q, tx, d, the samples on trees A and B, a, the bits ground before the positions, and a 1 that selects the residue claim of Section 3.3. With one tree all ten are 0.
4. The number of words in the statement, 4.
5. After the colon, five words: the network, the branch, the chain, the lane of the oracle's tag, which must be 0, and the rank.

## Switches

Test builds read these from the environment: `TOY` allows an uncertified shape, `SKIP` removes one named check, and `CHEAT` and `X` select a cheating prover. `tests/row_hooks.py` describes those that it adds. `XDUMP` and `DEFS` name the files to which the verifier writes a layout and its hints, `SLOTS` prints the table's size, and `HUGE` asks for huge pages.
