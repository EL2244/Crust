# Code for routed nullifiers

This folder holds the programs for [routed nullifiers](../../../notes/sets/routed-nullifiers.md): a reference model of the ledger, the wallet's circuit running on a real prover, checks of the rules on small cases, and the scripts that compute the costs in section 9. Any `NAME.out` found next to `NAME.py` or `NAME.sh` is the output of that program.

The code writes `E` for the epoch length $L$, `P` for the era length $Q$, `Wi` and `Ki` for $w_0$ and $k_0$, and `D` for the sync delay $\Delta$. A cost in "c" is a number of hash calls in a circuit, a "pin" is an input digest, and the "forest" is the note tree.

## The reference model

`prim.py` has the hash and the trees, `schedule.py` the schedule, `tile.py` the tiles and certificates, and `ledger.py` the relation, the consensus rules and a wallet. Run the tests with `pytest test_all.py`, which needs the `blake3` package.

Hashing is real, and proofs are ideal: a token is issued only for a true statement. The relation checks that each value of the witness fits its field; without this check, the tests show, a double spend and an inflation pass. The model checks that no input slot makes more hash calls than the formula `cost_input`, and then charges it that many, as a circuit of fixed size would. The tests run small instances. One of them evaluates the formula at the default depths, which gives the counts of 221 and 269.

The model is a reduced form of the design.

- Its frontier follows the certified unit tiles, in place of rule C5, and it has no finality margin.
- It omits the caps on blocks, decoy queries, transactions of several parts, ports, input digests, the block salt, the simulation trapdoor and authorization.
- It has no rule for fees, so a sender chooses the deductions on its outputs, and coinbase values have no limit.
- Its empty tree positions differ from those of section 2.4, and its certificate challenge also depends on the hash of the closing block.

## The circuit

[`circuit`](circuit) has the relation of section 2.6 on [the shared BLAKE3 prover](../../shared/blake3-proof), which needs AVX-512. `ledger.rs` computes what consensus would, and `part.rs` is the circuit. `sh run.sh test` compares it with rules 1 to 6 on integers, tries forged witnesses and statements, leaves out its numbered checks one at a time, and counts the calls ([`test.out`](circuit/test.out)). `sh run.sh prove` proves parts at the depths of section 9 on one core ([`prove.out`](circuit/prove.out)). `measure.rs` picks the least proof shape with round error $2^{-128}$ that holds a circuit. It reports the mean time of 20 proofs, the largest proof and the fastest verification.

The circuit has no authorization check, and *filler* calls can stand in for one. It is a last part, which imports a port and exports none, and output $i$ can carry the checkpoint of slot $i$ only. It checks that a part balances with a public fee. A tile leaf gives each 184-bit key a field of 24 bytes. The prover takes a single digest as its public input, so the circuit also hashes its statement, at one call per eight words. Keys, salts and the prover's randomness are fixed test values.

## Checks on small cases

In `native`, `cargo run --release --bin check_rule` searches every history of one note for a double spend, over small configurations. It finds none in 651 configurations of the basic form of C1, and finds one in each of 14 deliberately altered rules (`check_rule.out`). With the argument `general` it checks the general form, with 198 safe configurations and 5 unsafe alterations (`check_rule_general.out`). Both searches allow checkpoints to be chained inside a transaction, without modeling ports. `JOBS` sets the number of workers.

`frontier.py` runs rule C5 block by block, with certificates that come late or never, and checks Lemma 2 and the horizons of Theorem 2. It also runs C5 on the default schedule against builders of a given capacity.

`label_privacy.py` checks wallet rule W2 on small configurations. Without the rule, a deep reorganization can make a wallet publish a label that it has queried. With it, the wallet waits instead, and the script finds for how long.

## Costs

- `costs.py` computes hash calls, bytes and storage for several schedules, the validators' window, the tiles fetched per sync and two baselines. It also evaluates the bounds of sections 4, 6, 7, 8 and 10, and reads the shapes, sizes and times of proofs from [`prove.out`](circuit/prove.out).
- `builder_capacity.py` simulates builders, to find the capacity at which one input slot always reaches its horizon.
- `no_builders.py` gives the lookups, horizon and sorting work when there are no builders.
- `native/tile_build.sh` times the sorting and hashing of a tile of $2^{26}$ keys, of 184 and of 256 bits. `costs.py` reads the rate from [its output](native/tile_build.out).
