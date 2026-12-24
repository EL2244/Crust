# Small-space provers from a random oracle

Scripts for [the page on small-space provers](../../../notes/short-proofs/small-space-provers.md). `bash run.sh` compiles the field arithmetic in [shared/stream-proof](../../shared/stream-proof), runs each program with its arguments, and writes a `.out` file beside it.

## Costs (Section 10)

Both scripts count the streaming proof, before commitments and zero knowledge, except in the last three lines of `general_entry.py`.

- `general_entry.py` finds the shortest run at which the untuned protocol reaches the case General. On shorter runs the prover holds the trace. It also finds the least power of two k for which, at L = k, that happens within the ranges of Corollary 1 and Theorem 7. For Theorem 6 it finds the longest record that Open sends whole, the least T with a longer one and the queries allowed at that T, at k = 128 and at the least k that allows 2^128 queries. Its last line gives the least table that is longer than an opening of the commitment of Theorem 1.
- `tuned_costs.py` estimates the passes, the proof and the largest message of the tuned protocol at k = 128, for steps of 1,024 gates, and prints their base-2 logarithms. `space_or_proof` is the larger of the messages held at once and an assumed 2^20 bits of compiled proof per pass. `windows` is the figure to compare it with: the space and the proof length when each window of the run gets its own proof of 2^20 bits.

## The RAM step (Section 3)

`ram_row.py` models one step of S instructions, which it calls a row, for S = 2 and 4. On random states, malformed ones included, it tries all advice and counts the states with more than one successor. It also compares honest runs with a direct simulation of the RAM.

## The toy

The toy runs the tuned protocol of Section 10 and the tape of Lemma 2, with shrunken parameters over GF(2^16). It sends its messages in the clear.

- `toy/tuned.py` is the protocol, with the one-bit shears of Lemma 8, the columns folded as in Section 10, and the tape.
- `toy/completeness.py` runs the honest prover. It checks that sampled messages equal the sums over the run that should give them, and that one pass over the run and the tape gives each tape message.
- `toy/cheats.py` runs cheating provers, which patch their later messages to pass the checks that they can.

A setting is `((lambda, l, a*, Delta, k1), tuned, tape)`, where `k1` is the independence of the shuffles' hashes and the last two are switches. `completeness.py` takes a list of settings, each with a sampling rate as a fourth entry. `cheats.py` takes one setting, a number of trials, and a comma-separated list of these modes.

| Mode | What goes wrong |
|-|-|
| `end` | One bit of one configuration is flipped, and the run continues from there |
| `gam` | The run is true, but a claimed weighted sum of its rows is false. This is the claim Gamma of [the page on incremental proofs](../../../notes/recursion/random-oracle-incremental-proofs.md) |
| `dev` | The statement is true, but one message is altered |
| `dev:naive` | The same, with no patching |
| `val` | One step reads a wrong value from the tape |
| `cell` | The verifier's tape differs from the prover's in one cell |
| `cell:tape` | The same, with the verifier's last check on the tape switched off. This is a control, and every run should be accepted |

Each line of `cheats.out` ends with two tallies. In the first, `acc:` counts accepted runs by their cause. With parameters this small, a cheater sometimes passes because the sampled rows miss its changes (`h missed`), or because a challenge hits a root of its error (`field`). `pred` is the expected number of such misses by the sample, and `void` counts runs set aside because patching undid the alteration. The second tally says which check rejected.
