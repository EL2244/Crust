# Code for the lattice set digests

These programs go with [Lattice set digests that strangers can merge by addition](../../../notes/sets/blind-set-digests.md). Each one's saved output is in the `.out` file of the same name, and the first line of each C or C++ program is its compile command.

`sizes.py` computes the figures of Section G: the error of Lemma 2, the radii, rows, block sizes and lengths of both digests, the sizes of their witnesses and messages, and the lower bounds. It also prints the price of the factor 257 in Theorem 3, the costs that the page's table leaves out, the commitment of Proposition 2, and the ladders in the proof of Theorem 6. Run it with `python3 sizes.py`. It takes its block sizes from [`lattice_size.py`](../../shared/lattice_size.py).

`equality_radius.c` is the exhaustive search in the proof of Theorem 6(b). It takes the vector with entries $\pm 1,\pm 2,\ldots,\pm 2^{12}$, and finds its shortest nonzero multiple over every odd modulus from 8,193 to 60,000. No multiple is shorter than the vector itself.

Both C++ programs run at the Section G parameters and require AVX-512 with IFMA. Checks go to stdout and timings to stderr. The timings of two runs each are stored in `table_opening-times.out` and `indexed_digest-times.out`. In their test tables, 1 marks an accepted opening, and a negative number identifies the check that rejected it.

- `table_opening.cpp` opens table digests with $2^{13}$ and $2^7$ slots, counts the messages and the verifier's products, then alters lists of $2^{10}$ slots. Every false list gets two attempts. In the second, the prover solves for the end values of each sumcheck in order to pass the next check. A last table has a forgery for each check, which passes once that check is left out. A slot carries a multiplicity, as in Section C, in place of the flag of Section B.
- `indexed_digest.cpp` computes the indexed digest of $2^{13}$ elements, merges and subtracts digests, packs the witness of an opening, and checks point openings and full openings on true and false claims. Its last table shows a member absent, and leaves out the checks that refuse this one after another. Check 43, on the counts, has no such forgery, since the counts cannot be changed without solving SIS. Check 39 tests the lengths and ranges of an opening before it is read; check 30, that the messages are reduced and used up. Neither can be left out.
- The fields, the transforms and BLAKE3 are in `arith.h`; the reference string and the table digest in `table.h`; the transcript and the sumchecks in `sumcheck.h`; and the prover and verifier for a list in `opening.h`.

Both programs send the witness in the clear. The verifier checks ranges, sizes and norms directly, and evaluates the sumchecks' last claims on the witness itself, where a proof system would open a commitment. The identifier is a fixed test value. Neither program hides anything or runs in constant time.
