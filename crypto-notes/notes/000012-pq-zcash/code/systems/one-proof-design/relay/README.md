# Relay at scale

Models for Appendix F of [the one-proof design](../../../../notes/systems/one-proof-design.md). They read the prover's costs from `../measured.txt`. Run `python3 NAME.py`; the output is in `NAME.out`.

- `load.py` computes the bandwidth and cores of a block builder under the plain flood and with shared proofs, and what other nodes read and keep. It also prices a second check of each wallet proof on arrival, and gives the share of blocks mined before a new close ends. A builder closes a template every 5 s. A shared proof is priced as a block proof, and a place as a batch in the large close.
- `attacks.py` has two models of attacks on sharing. In the first, a miner's aggregator keeps transactions until a block passes them by. The second prices an attacker whose transactions are let out one at a time, each taking a place or a regrouping.
