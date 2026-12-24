# Flat evolving tags: models, circuits and costs

These programs go with [flat evolving tags](../../../notes/sets/flat-evolving-tags.md). Each `NAME.out` is the output of the program of that name. A *mutation* is a deliberate change to one rule, made to see whether the search then finds a failure.

| Program | What it does |
|-|-|
| [rules_costs.py](rules_costs.py) | Runs the clock and pointer rules exhaustively for one note on one short chain, with mutations. Then computes the waiting times and the costs of Section 8. |
| [pruning_schedule.py](pruning_schedule.py) | Counts the values that a pruning validator holds, against the bounds of Lemma 6. Searches for double spends with both kinds of tile and a change of schedule identifier. Computes the load on tile servers. |
| [bounds.py](bounds.py) | Evaluates the random-oracle bounds for quantum queries (Sections 1 and 6), the bits that a tile's domain needs and the cost of filling one bucket (Section 8). |
| [wallet_overlap.py](wallet_overlap.py) | Searches for a tag that is shown after a lookup, shown by two versions, or both looked up and mined, under the wallet rules and mutations of them. |
| [handout_overlap.py](handout_overlap.py) | Does the same when lookups at a hand-out use the newest tile, against rule W2. |
| [node_model.rs](node_model.rs) | Explores every state of a small pruning validator with forks, for unit and pair tiles. [node_model.sh](node_model.sh) runs the configurations and mutations. |
| [circuits/](circuits/) | The slot and catch-up circuits over BLAKE3, on an evaluator that checks constraints and counts gates. [run.sh](circuits/run.sh) compares them with the same rules on integers over a grid of witnesses, tries named forgeries, leaves out the checks that these do not reach one at a time, and prints the gate counts. [prove.sh](circuits/prove.sh) runs them on [the shared BLAKE3 prover](../../shared/blake3-proof), which needs AVX-512, and prints times, proof sizes and the verifier's calls. With the argument `test` it repeats the comparison on that prover's circuit builder ([prove_test.out](circuits/prove_test.out)). |

## The models

Hashes are ideal in the Python scripts and in the validator model, which also has no fees, dummy slots, upgrades or pruning of logs.

Two mutations of the validator model cause no failure. `far_exp` offers an expiry two epochs ahead, which rule C1 still refuses, so it changes nothing. `no_incl` lets a note that is already on the chain be spent under an anchor older than the note, which creates no second spend.

The cost figures assume that ages are log-uniform between 4 hours and 2.5 years. They read proof sizes and verifier calls from [prove.out](circuits/prove.out), and the rate of building tiles from [the program for routed nullifiers](../routed-nullifiers/native/tile_build.out). In names and output, the "forest" is the note tree, and a catch-up proof is sometimes a "leaf".

## The circuits

The circuits differ from Section 2 in these ways:

- Pointers count whole epochs in the slot and in the catch-up circuit for unit tiles.
- The schedule identifier and the empty leaves are constants, and both kinds of tile share one domain.
- $nk$, $rcm$ and the string of a leaf are hashed as messages under constant keys, with a 64-bit word for each small field.
- A catch-up statement hashes all the roots of its anchor, and not only that of the archive tree.
- There is a branch for the simulation trapdoor of Section 1, whose target is a public constant.
- Keys, salts and the prover's randomness are fixed test values.
- There are no input digests, signatures, mint values, fees or checks of rule C3, and no slot for the pair variant.

The counts for `slot` are for a two-input proof. Its first argument is a number of filler calls, and 1,308 of them stand in chiefly for two signature checks.

The shared prover reads 32 bytes from a call, where the design reads 64. So in `prove.out` each tag and each half of a dummy entry takes a call of its own, which adds 3 calls to a slot and 13 to a group of unit tiles. Shapes and timings are chosen as for [the circuit of routed nullifiers](../routed-nullifiers/README.md#the-circuit), whose [measure.rs](../routed-nullifiers/circuit/measure.rs) is shared.
