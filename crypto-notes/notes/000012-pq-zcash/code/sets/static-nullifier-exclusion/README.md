# Static nullifiers, with exclusion proved by anyone

This code goes with [the page of the same name](../../../notes/sets/static-nullifier-exclusion.md). Run a script as `python3 NAME.py` in its own folder. Its output is stored in `NAME.out`. The Python models use ideal hashes and ideal proofs, at toy sizes.

## The construction

- `costs.py` computes the load, the state of validators and holders, the backlog, the wallets' scan and the work of deepening a trie, at 100 and 50,000 transactions per second (section 10). It also prices the fused variant (section 9). Its unit times come from `units.py`, which reads them from [the cell prototype's benchmarks](../../systems/cell-design/bench) and from the scans [with the diversified KEM](../../systems/cell-design/scan.out) and [with ML-KEM](../../wallets/scan-stateless-wallet/scan/time.out).
- `bounds.py` evaluates the random-oracle bounds of sections 1 and 7 and the room in the note tree. It also counts a holder's inner digests, and prices deepening by Grover search and against many targets (section 10).
- `trie_model.py` tests the trie's absence paths and insertion steps (section 2.3). It also runs the fused variant under reorganizations, first as specified and then with each of four rules broken.
- `keyed-data` is a Rust crate with the trie and the Cleared and Update circuits in the keyed-data mode. It takes the validator's state and the holder's store from the crate `exclusion` of [the cell prototype](../../shared/cell-prototype). It needs clang, AVX-512 and GFNI.
  - `sh run.sh` prints `run.out`. Its tests model-check the validator on a short run, delete its checks to see what breaks, and attack the circuits with real proofs, which use a small, insecure proof shape. It also counts the circuits' hash calls in both hash modes, and measures path lengths.
  - `sh model_check.sh` prints `model_check.out`, the model check at full size. It takes about 50 core-minutes.

The standard mode, with real proofs at every level up to the block's, is in the crates `exclusion` and `exclusion-proofs` of the cell prototype.

## The lookup barrier

`lookup_barriers.py` illustrates Theorem 5, on flat evolving tags and on the forward tags of [the page on syncing stateless wallets](../../../notes/sets/memoryless-sync-barriers.md), where a note has one tag per epoch and a version shows the tags of its anchor's epoch and the next. For part (a), it asks whether a wallet can read a tag while a version that shows it can still be mined. For part (b), it tests the conclusion on random schemes in which each point is shown over an interval of anchors. For parts (c) and (e), it enumerates races and drops for forward tags that are looked up by key in the clear.
