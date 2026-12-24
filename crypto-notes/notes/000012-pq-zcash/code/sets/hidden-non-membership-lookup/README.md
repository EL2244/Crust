# Code for hidden non-membership

These programs go with [the page on hidden non-membership](../../../notes/sets/hidden-non-membership-lookup.md).

- `params.py` computes the tables of Section I: the digest bounds, widths, thresholds, errors and sizes of the four parameter sets, and the shortest messages under other choices. It also prints the distance of the encoder's 63-bit table from exact, for Section J.
- `size.py` prints the primal block size of the Module-LWE instance, and of the same instance with one rank less, using [the shared estimator](../../shared/lattice_size.py).
- `digest.c` builds the digest of a full table: it hashes the members to rows and tags with keyed BLAKE3, interpolates the rows, builds the tree and checks the three norms at every row. It then tests the messages of four members and four non-members against every row. Its arguments are the parameter sets to run, and `digest.out` joins the outputs of `./digest 1 2`, `./digest 3` and `./digest 4`. The third set needs about 7 GB of memory, and the fourth about 14 GB.
- `encoder.c` times the wallet's message, with the public matrices either cached or expanded from a seed. It prints the message's size and checks sampled entries against schoolbook arithmetic, on random roots.
- `server.c` times the test of every row, exactly modulo $q$, for one wallet and for a batch of 32 on one root. Its table is random, and covers the last level of the tree on at most $2^{17}$ rows. It checks sampled residues against schoolbook arithmetic, and finds one row at which a small residue was planted.
- `sets.h` lists the parameter sets and derives their bounds, `ring.h` has the ring arithmetic and the samplers, and `encode.h` has the encoder.

Run the scripts with `python3`. Each C file has its compile command on its first line, and needs AVX-512 with IFMA and VAES. It prints its checks to stdout, saved in the `.out` file of the same name, and its times to stderr, saved in `digest-times.out`, `encoder-times.out` and `server-times.out`.

The encoder samples from 63-bit tables, uses a rounded normal for the wide noise and takes its randomness from AES rounds. It checks only the norms of the rounding errors, and is not constant time. The builder derives the salt from chains of BLAKE3 compressions over the members in their given order, names the parameter set in neither hash, and checks norms in double precision. Members, matrices and noise come from fixed seeds.
