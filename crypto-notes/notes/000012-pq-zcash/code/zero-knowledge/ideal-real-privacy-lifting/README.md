# Counts for privacy with a simulator that searches for collisions

`counts.py` computes the figures in Section 5 and Appendix C of [the page](../../../notes/zero-knowledge/ideal-real-privacy-lifting.md): the hash calls of an entry, a try and a proof; the time of the search; each term that the search adds to the privacy bound, also under the Remark on one random layer; the privacy–supply trade-off across digest lengths; the shares of the simulation rules; the terms for extraction and forgery; and the cost of moving the keyed calls to SHAKE256.

Run it with `python3 counts.py`. It needs only the standard library, and `counts.out` is its output. Large figures are printed as base-2 logarithms. Hashes and PRFs are taken at their ideal strength, and a tag is taken to need no room in a BLAKE3 block.
