# Code for the block proof of the short tower

This is the prover and verifier of the block proof in [a short block proof from a tower of hash-based proofs](../../../notes/short-proofs/short-tower-block.md). Section 6 of [the inner protocols](../../../notes/short-proofs/tower-inner-protocols.md) gives its rounds, and Section 4 of [the page on hiding](../../../notes/zero-knowledge/masked-proof-hiding.md) its masks. The hash layers, the program's rounds and the commitment come from [`../../shared/proof-node`](../../shared/proof-node/), compiled with `-DFORM=4`. Nothing here is constant-time.

The code calls the clients' circuit a *program*, and the oracle built on BLAKE2b *G*.

## What to run

    bash build.sh
    bash run.sh > run.out
    bash run.sh FILES BLOCKS > real.out
    bash controls.sh > controls.out
    bash costs.sh FILES BLOCKS RECORDS > costs.out

`build.sh` needs GCC and a processor with AVX-512, GFNI and VPCLMULQDQ. Only `bin/verify-portable` runs on less, namely SSE4.1 with PCLMULQDQ.

`run.sh` alone uses a toy program of the real size, whose items are free, so it needs no wallet proof. It takes about ten minutes on ten cores. With arguments it uses a circuit file and batches of real payments, as [the tower's specification code](../../systems/tower-specification/) makes them. In each of the seven formats it runs these tests.

- *Traces.* It records the calls of G, and counts repeated tags and challenges that were not ground.
- *Stops.* It sets challenges that fail a test, and prints where the prover stopped.
- *Masks.* At fixed challenges it flips one mask at a time and counts the words that move. Then it tests the assumptions (P2) to (P4). The loader checks (P1).
- *Cheats*, in formats 0, 1 and 3. It flips bits of a proof (not of the last nonce, which any other ground nonce can replace), changes the statement, and runs provers with false lists, live bits, indices, tables, batches, keys and programs. Four controls leave out the check that stops a cheat, which is then accepted.

It goes on with lists by position, files that the loader must refuse, and a forgery under a format with two queries. If `LEAN` names the verifier of [the mechanical checks](../../systems/proof-tower-machine-checks/), the script also compares its verdicts on the samples with ours.

`controls.sh` covers the verifier's other checks. For each one it makes a forgery on the toy program, which the verifier accepts without that check and refuses with it.

`costs.sh` prints sizes, times and memory. `costs.out` is for one core of a Xeon 8375C, and `costs-16.out` for sixteen (`CORES=16`, parts `sizes batches remake`). `table.py` adds the times of the batches, from [their folder](../../shared/wallet-proof/batch/), and writes `table.out`.

## Contents

| Path | What it holds |
|-|-|
| `oracle.h`, `oracle.c` | G, its tags, the trees over the list and the circuit file, and the session id |
| `verify.c`, `load.c`, `portable.h` | The verifier, the checks on a circuit file at load, and the 128-bit replacements for the portable build |
| `prove.c`, `transcript.c` | The prover. It stops before any word that a failed test protects, and takes the least nonce of each round |
| `main.c` | The commands `prove`, `verify`, `serve` (a resident verifier), `digest` and `toy` |
| `compile_client.cc`, `make_formats.py` | The compiler of the clients' program, and the format records, from the levels of [`../folded-tower-openings`](../folded-tower-openings/) |
| `tests.c`, `forge.c`, `controls.c`, `bad_files.py` | The tests above |
| `statements.py`, `rebatch.py` | Shorter and longer lists, and new batches after a rival block |
| `mempool/`, `figures/`, `seal/` | Simulated mempools, the sums on the page, and the seal. Each has a README |

## Randomness

An attempt draws its masks from BLAKE3's output stream on a seed (the file that `SEED` names, or zeros if it is unset), 32 fresh bytes from the system, and a digest of the session id, the prover's source and the clients' inputs. The first 32 bytes of that stream key a second BLAKE3 stream, which holds the salts of the columns. After a stop or a failed check of its own proof, the prover hashes the seed and the fresh bytes into new fresh bytes, and tries up to three more times. `FRESH` fixes the fresh bytes, and the test programs use a fixed seed and fixed fresh bytes. `PIN` makes the loader refuse any other circuit digest, and a file that does not hold this verifier's source. Without it the loader makes neither test.
