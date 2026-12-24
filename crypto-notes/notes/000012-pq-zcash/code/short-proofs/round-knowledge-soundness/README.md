# Round errors of the binary stack

`binary_rounds.py` lists the rounds of the protocol in Section 2 of [the page](../../../notes/short-proofs/round-knowledge-soundness.md), for the page's example and for its masked form, and computes each round's bits in exact arithmetic. A line gives the rounds, the message, the bits before grinding and the bits that are ground. The last two lines size the extractor's list decoder for the first oracle. Run it with `python3`; `binary_rounds.out` is its output.
