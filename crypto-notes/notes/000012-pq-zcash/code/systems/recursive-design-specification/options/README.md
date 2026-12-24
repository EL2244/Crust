# Counts for the options

This code goes with Appendices H and I of [the recursive design in full](../../../../notes/systems/recursive-design-specification.md).

`python3 options.py` prints `options.out`: the stamps that fit in a block and the room under the relay's limits for each size of proof, the bytes of block proofs that a validating host reads, the price of padding, the reads of a history proof, the life of an approval, the random bytes of one attempt at a proof, and the probability that lookup addresses share a key. It reads the proof sizes from [the search for shapes](../../../short-proofs/self-verifying-proof-coding/search.out) and [the proof format](../../../recursion/self-verifying-proof-format/levels.out).

`python3 randomness.py` times the draw of one attempt's true randomness from the operating system. `randomness.out` is a run on one core of an Intel Xeon Platinum 8488C under Linux.
