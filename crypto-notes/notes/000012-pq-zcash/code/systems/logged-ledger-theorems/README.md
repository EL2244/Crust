# A toy extractor for the logged ledger

These programs run the proof of Theorem M of [the logged ledger's theorems](../../../notes/systems/logged-ledger-theorems.md) on small trees of merges. The proofs are idealized, and the toy hash has a trapdoor, so an attacker can open a digest in two ways whenever it likes. The toy tests the logic of the extractor and its counts of reruns.

Run `bash extractor/run.sh`, which needs g++ and Python. Each `NAME.out` is the output of the program of that name.

| File in `extractor/` | What it does |
| --- | --- |
| `world.h`, `adversary.h`, `validator.h` | The toy hash and oracle, the attacker and simulator, and the validator with Read |
| `extractor.cpp` | The extractor and the collision finders, with a counter for each step of the proof that fails |
| `laws.py` | Runs the extractor against a list of attackers. Names with `c_` are controls, in which one rule is deleted |
| `fill_cost.cpp` | Counts Fill's draws against their bound, in a case where the bound is an equality |

## Reading laws.out

Each line is one attacker. The seven counters after "failed steps" are zero whenever all rules are kept. Each control makes some of them nonzero, and each counter is nonzero under some control.

After "miss" come the slots that were true and misread, and their ratios to the bound of Lemma 4 of [the merging page](../../../notes/recursion/merging-cutting-proofs.md), for slots over contents and over nodes. "W" is the ratio of all misses to the weight of what was caught. "noW" is the same with the weights of Lemma 1 left out, and it can exceed 1 when sizes grow by 1/32.

The other ratios are measured costs over their bounds, and "worst cost" is the largest of up to ten, with its standard error. The bounds are on means and several are tight, so these ratios scatter on both sides of 1. For Theorem M's extractor with all rules kept, the largest is 1.12 ± 0.07. It is 1.21 ± 0.08 among the controls, on fewer trials. `fill_cost.out` measures one tight bound more closely: six runs of 20,000 trials give ratios from 0.996 to 1.003.

## The KEM's terms

`python3 kem_terms.py` prints `kem_terms.out`: what the loss on the KEM leaves of Theorem B (Section 7), the sizes at which [Theorem S7.5](../../../notes/systems/logged-ledger-theorems-pruning.md) gives out against a later quantum reader, and the two forms of the term for missed payments and the small terms of Theorem A(b) (Section 9).
