# The device signer

This is the signer of [the preimage-proof signature](../../../../notes/signing/one-call-device-signatures.md) as firmware for [the Cortex-M4 emulator](../../../shared/cortex-emulator/): key derivation, the firmware digest, the trace check, the check of (V1), two runs and the gate. It has no fault counter, and takes its randomness from the firmware around it. The scripts draw seeds, messages and randomness from fixed generators.

| File | What it holds |
|-|-|
| `signer.c` | The prover and the gate. `T` is 23, 24 or 26 |
| `hash.h` | The hash calls, with tweaks as on that page, or with `STANDARD=1` in [the cell design's standard mode](../../../../notes/systems/cell-design.md) (`T` 23 or 24) |
| `field.h`, `kernels.py` | Field arithmetic. The script writes the assembly and the constants into `build/` |
| `rig.py`, `reply.py` | Building and running; reading a reply as the host does |

The 25 rows are evaluated in parallel in a basis over GF(2^8) where the twiddles are small fixed matrices. A 32-bit word carries one bit from each row. The rows are shifted between successive strata, and as a result every stratum has the same twiddles. Step 2 follows the short form. Step 5 avoids the table Λ and works on 13 products, each a weight per slot times a weight per bit. A run draws masks three times: for the commitment, for the rounds and for the opening.

The default build uses no secret as a table index or as a branch condition, assuming that the multiplier has fixed latency. `TABLES=1` switches both on wherever that is quicker. The sources mark their other options as meant for tests.

The page does not choose the firmware and gate tweaks. The code sets them to level 3 of class 0 in the layout of `one_call.rs` and, in the standard mode, to two extra fixed keys and one extra mask cell.

## Running it

`sh run.sh` builds the two reference programs, in [blake3-proof](../../../shared/blake3-proof/) and [cell-prototype](../../../shared/cell-prototype/), and rewrites the outputs, with `JOBS` processes. `flips.py` takes about two core-hours and `stops.py` half an hour.

| Script | What it shows |
|-|-|
| `cycles.py` | Equal bytes with the Rust provers, the verifiers' verdicts, cycles, memory, hash calls by kind, and address traces at fixed challenges |
| `wallet.py` | The same signer inside [the wallet shell](../../../shared/device-shell/), which gives each account its own seed, so that the path is fixed (`ONE_ACCOUNT`) |
| `rules.py` | The signer's rules SR1 to SR5 and A1 to A5, as far as runs can show them |
| `reuse.py` | The key from two builds that share their masks, or from one fault and a replay |
| `stops.py` | The key from whether the device stops |
| `timing.py` | The key from the length of a faulted nonce search, with repeated randomness |
| `wrong_trace.py` | What a reply shows if the trace is spoiled and the checks are removed |
| `flips.py` | Random bit flips in one run or both, and flips in the trace |

Every fault is injected into the emulated firmware. Cycle counts exclude wait states, except on lines that say they include them.
