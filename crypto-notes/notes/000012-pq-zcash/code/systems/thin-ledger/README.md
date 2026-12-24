# Code for the thin ledger

Programs for [the thin ledger](../../../notes/systems/thin-ledger.md). Run each script from this folder with `python3 NAME.py`. Its output is stored in `NAME.out`.

- [`circuits/`](circuits) holds the pay, work, fund and seal circuits, together with their counts, tests and timings.
- `sizes.py` produces the figures of Section H: bytes, storage, the work of merging, sealing and catching up, and the bounds, along with those quoted in B.2 and Sections D to F and I. It takes its counts and timings from `circuits/`, and the wallet geometries from [the proof system](../../shared/blake3-proof). In its output, a single figure in brackets is for 50,000 payments per second, and the figure before it for 100.
- `listing.py` searches for a foreign record under 22-bit tags, as in remark (2) of Section F: once with the account chosen after the beacon, and once with it fixed beforehand. It also prints the range of amounts that a victim can be made to read from such a record.
- `fuzz.py` exercises the ledger's rules on random payments using ideal proofs. It covers tags of 1 to 40 bits, cuts, reorganizations and a second asset on the bit reserved for it. It omits signatures, privacy and jointly chosen accounts.

The `SOUND` lines of `fuzz.out` report 4,800 runs with no violation. Each of the 44 `MUT` lines weakens one rule and identifies the violation that results.

| Violation | Meaning |
|-|-|
| `INSOLVENT` | An account has paid out more than it received. |
| `MINT` | The balances exceed the pool. |
| `REPLAY` | An account has used one nonce twice. |
| `GROUP-SPLIT` | Only some parts of a unit took effect. |
| `PAYEE-CANNOT-RECOVER` | A note was paid without its handshake on chain. |
| `REPLAY-INEXACT` | With 40-bit tags, a replay without saved facts does not give the exact balance. |

`python3 fuzz.py RUNS MUTANT_RUNS [mutant ...]` sets the number of runs, and fails if a sound run shows a violation or a mutant shows none. A run of weakened rules is skipped if it exceeds a time limit, so the run at which a violation first appears can vary between machines.
