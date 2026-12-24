# Schemes

`mqom.py` and `sdith.py` implement level 1 of MQOM 3.0 and of SDitH 3.0, both behind the `selection.py` interface. `tree.py` has the openings and the [compact tables](../../README.md#tables) that store a tree as sums of nodes. `field.py` has the field GF(2^128), and `cipher.py` has AES with a recorder of its calls.

The MQOM implementation follows the specification's printed algorithms, which agree with the reference code. It differs from them in a single respect. In the sets with correlated trees (`ct`), `pre`, the portion of signing that precedes the message, draws the tree roots independently; `sign_reference` instead derives them from one seed, in line with the specification.

The SDitH specification and reference code (tag `v3.0.0`) differ at the points in the table below, whose symbols and algorithm numbers are those of the specification. Since the known answers are taken from the reference code, that is the version our code follows.

| Place | Specification | Reference code |
| --- | --- | --- |
| point Δ_inv (Algs. 11, 12) | ψ(i\*) | ψ(gray(i\*)), which correctness requires |
| h_lines (Alg. 12, line 26) | verifier omits Δ_wit, signer (Alg. 10) includes it | both include it |
| challenge indices | 4 bytes for each index, then the grinding bits | τ fields of log₂ N bits, then the grinding bits |
| grinding by the cipher | hash calls without prefix | prefixes 5 and 6; the first call does not read the counter |
| commitments of hidden leaves | ordered by repetition | ordered by leaf number |
| opening (Algs. 8, 9) | opens no sibling once fewer than two nodes remain queued; Alg. 9, line 12 tests the length of the remaining path | opens siblings up to the root, and tests that at most T_open nodes are opened |
| signature | salt, h_piop, aux, α′_plain, Δ_wit, counter, path, commitments, α₂…α₄ | salt, path, commitments, aux, α′_plain, Δ_wit, α₂…α₄, h_piop, counter |
| witness digits (Alg. 1) | drops the last coordinate of the unit vector | digit 0 is all zero and digit p sets bit p − 1, as in the specification's Mux |
| multiplexer tree | assumes n/w = 4·4·4·3 = 192 | n/w = 185, with the last gate of a level cut short |
| parity-check matrix | columns of H′ contiguous in the stream | each column cut from four whole AES blocks |
| key generation | seed of sk, then seed of pk | one call for both, seed of pk first |
