# Scripts for merges that forget their children

These scripts go with [Merges that forget their children pay for their history](../../../notes/recursion/forgetting-merge-history-law.md). Run one with `python3 NAME.py`. They need only the standard library and take a few seconds, and `NAME.out` holds the output.

| Script | Section | What it does |
| --- | --- | --- |
| `slot_law.py` | E | Plays small touch games exhaustively, against Theorem 6(i) to (iii). It also tests the facts about positions and next words in the proof of Theorem 7. |
| `bounded_fan_in.py` | E | Finds how many single arrivals the best policy handles when it folds whole items with a bounded fan-in. |
| `token_floor.py` | J | Runs the birthday attack of Theorem 15(c) on the cut token, at toy sizes and with an ideal oracle. |
| `parameters.py` | D, E, G, J, K | Computes depths, bytes on chain, the lower bounds and the token's security, with the cost of the attack on it by Grover search. |
| `gossip.py` | K | Simulates the bytes per distinct leaf among 16 parties whose leaves overlap, and after cuts on one chain, without and with tokens. |

The sizes (46 bytes per leaf and 72 per node) and the entropies of bodies are the assumed values of Section K.
