# Forks, finality and the miner's schedule

Small seeded models for Appendices D, F and G of [the one-proof design](../../../../notes/systems/one-proof-design.md). Each runs as `python3 NAME.py` in a minute or two at most, and its output is in `NAME.out`. Difficulty is fixed, so work is height.

- `finality.py` compares finality by depth alone with finality on the heaviest known header chain. It has a node that catches up while a lighter fork is fed to it, an attacker who shows headers and withholds blocks, and a node that skips buried evidence.
- `holes.py` looks for holes under three rules for substitutes: counting under headers, counting under validated blocks and adopting later, and counting in the step that adopts and finalizes. It runs a directed miner at full depth, and random releases at depth 4.
- `schedule.py` runs four miners of bounded capacity against random attackers, and tests Lemma F1 and Lemma F3 from the first block. It then drops each of the first four rules of the schedule.
- `links.py` computes block sizes, link rates and what a joining node reads.

`tree.py` holds the blocks and the node of the first two.
