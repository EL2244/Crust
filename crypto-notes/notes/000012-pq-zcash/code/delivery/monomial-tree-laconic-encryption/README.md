# Laconic encryption and batch release on a monomial tree

These programs go with [the page on monomial-tree laconic encryption](../../../notes/delivery/monomial-tree-laconic-encryption.md). They take the parameter sets of its Section H as inputs, and its Sections G and I discuss what they show.

Both prototypes test norms in floating point and draw noise by rounding a normal variable. They keep one path of the tree in memory, do not pack ciphertexts into bytes, and do not run in constant time.

## Laconic encryption

`laconic/` builds the three nodes on one path, for the set with $2^{27}$ indices. It asserts the path identity at each node, and also at an empty point with a planted dummy. Then it encrypts bits without the error-correcting code and counts those that decrypt wrongly.

Run `cargo run --release` there. The output is `laconic.out`. With `-- time` it prints times in place of the checks, as in `laconic-time.out`. The siblings of the path are random in mode 0, equal to the child on the path in mode 1, and zero in mode 2.

The "other index" column is a control: one ciphertext goes to the next index, and is decrypted with the original key and witness. About half its bits should be wrong. The exception is the row with 512 equal children, where every index holds the same key and has the same witness, so that decryption rightly succeeds.

## Batch release

`batch/` runs all five batch sets, with 7 of 10 members and two target slots. It covers dealing, the digest with all its tests, encryption, release, the check and decryption. It checks that decryption fails for pairs outside the batch. It then tries two misuses of our scheme: one secret row used twice (Proposition 1), and shares released on a second batch (Proposition 2). Last, it finds how large a node the triangle-inequality shortcut can accept.

One process deals 22 slots and plays all members. The corrupt key parts are drawn honestly, and wrong shares are not corrected.

Run `cargo run --release` there. The output is `batch.out`. Two more commands print times:

- `cargo run --release -- time 7500:off 7500:short 7500:full 60000:short` times the scheme. Each argument gives a batch size, and says whether the node tests are off, use the shortcut or visit all 512 points. The output is `batch-time.out`.
- `cargo run --release --bin node_tests` times the norm tests of one node at several degrees. The output is `node_tests.out`.

The three files of times come from one core of a Xeon Platinum 8488C.

## Conditions, bounds and sizes

`python3 bounds.py` checks the conditions of Theorems 1 and 2 at every parameter set. It prints their statistical and failure terms, the conditions of Propositions 1 and 3, and the sizes of ciphertexts, keys, shares and witnesses, and it counts the nodes of the largest registry. It also prints the terms that inexact sampling, seeded randomness and hashed identities add. The output is `bounds.out`.

`python3 certificates.py` builds the norm certificates of Lemma 13 for one dealt part and checks them in integers. As a control it tries a vector of the same length that lies in one embedding, whose remainder is far above the allowance. It then estimates the size of a dealer's proof. It needs numpy, and the output is `certificates.out`.

## Lattice estimates

`python3 size.py` prints the core-SVP block sizes of the Module-LWE instances of rank 9 to 11, for the primal attack, with few samples and with as many as the theorems use. The output is `size.out`.
