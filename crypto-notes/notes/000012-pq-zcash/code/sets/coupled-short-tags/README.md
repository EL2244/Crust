# Coupled short tags: programs

These programs compute the figures in [the page on coupled short tags](../../../notes/sets/coupled-short-tags.md) and run toy versions of its digest. The digest itself needs a random table that is too large to store, so nothing here runs at full size.

Run each script from this folder with `python3`. They need numpy, scipy and mpmath, and the `.out` file of the same name holds each one's output. They work in double precision, except for the cell norm of Lemma 8, which `quantum.py` evaluates with 900 bits.

## Bounds

- `shapes.txt` lists the shapes, one to a line. A line gives a name, the base-2 logarithm of the set's size, the length ℓ of the final value and the exponent L, where 0 selects the default for that length. After the colon come the strata from last to first, each as points `x` tag bits. A name is C for classical or Q for quantum, followed by the number of calls.
- `classical.py` computes each shape's exponent β(L) for Theorems 1 and 2. It also prints the first term of the bound, the blow-up, the total tag bits, the list size and the bits needed to choose the positions (`coins`).
- `quantum.py` computes ε of Lemma 8 for the Q shapes at several thresholds ζ, and the bounds of Theorems 3 and 4, also with positions reduced from numbers with 8 spare bits.
- `floor.py` computes the lower bounds for stratified verifiers, from dual solutions of the linear program in Section F.
- `trees.py` counts the calls for the Merkle trees of Proposition 2, and computes the list bounds for the pinned ones. It also tests Lemma 11 on random spreads, and checks the cell norm of Lemma 8 numerically.
- `anneal.c` searches for shapes by simulated annealing, so better shapes may exist. Its first lines say how to compile and run it.
- `hash_points.rs` times the tag calls of a shape, with [keyed BLAKE3](../../shared/blake3-lanes/) on random inputs and one core. It needs AVX-512, and its first lines say how to compile and run it. The first line of `hash_points.out` names the processor, and the rest is the program's output.

## Toys

- `linear_toy.py` builds a small digest of 768-bit objects over a random linear code. It forges transcripts by linear algebra, and compares how often they pass with what the forger's budget predicts (`pins` are the points that it makes true). It then drops three rules of the design, one at a time: the coupling, the value S(z), and fixing the tags before the positions. Last, it counts the points that an attacker can make true in one stratum over an interleaved code.
- `false_tags.py` makes many digests of one set from single false tags, as in Proposition 1. It also tests the retry inequality of Theorem 5 by sampling, and integrates the tail bound of Lemma 3 to check the constant 1 + (ln 4)/e = 1.50999. Last, it prices the birthday attack on the short digests.
