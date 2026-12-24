# Ambiguities in the specification

At several points the FAEST v3.0 specification is open to more than one reading. For implementers, the lists below state which reading this implementation takes at each of them. Version 3.0.3 of the reference code released by the FAEST team reads items 2 to 13 the same way. For item 1, our generator follows that code. A key whose $\rho$ can repeat must sign under one reading only. Two signers that differ on a choice applied after the tree is expanded, such as item 1 or 11, and sign one message with equal $\rho$ open one tree under two challenges, which reveals the key as a second counter does (see [`../misuse`](../misuse/README.md)).

## Choices that affect the signature bytes

1. *CRT tables.* The tables come with the submission package (Section 6.2), and Appendix B explains how to reproduce them. Remark B.1 fixes the order of the places and, within each place, refers to "the gate order of the recursive construction". Appendix B.3 leaves open that order, the representation over $\mathbb{F}_4$ and the choice among formulas of equal cost. These choices change F, G and W_gate at the places of degree 6 and 8, and of degree 7 for 256f and EM-256f. The generator reads the "lexicographically smallest" irreducible polynomials as those that are smallest as integers, with bit $i$ the coefficient of $x^i$, in ascending order and with the larger degree first.

2. *The secret key in H3.* Figure 8.2 hashes `sk`. Figure 8.1 sets `sk = k`, whereas page 64 encodes it as `x || k`. We follow the figure and hash `k`; passing `h3_sk="xk"` to `Sign` selects the other reading. Signatures made under either reading verify, because the verifier never calls H3.

3. *Bit and byte order.* Section 3.2 leaves the order implicit. We take bit $i$ of a string to be bit $i \bmod 8$ of byte $\lfloor i/8 \rfloor$, counting from the least significant bit. This is consistent with pages 14, 16 and 64, Appendix A.1 and FIPS 202, and differs from the numbering in FIPS 197. Under this rule counters, gate indices and the words of the IV are little endian, with the counter in bytes 0 to 3 and the tweak in bytes 12 to 15.

4. *Outputs that are not whole bytes.* H5 returns its first byte and the two low bits of its second. Truncation of the PRG output uses the same bit order. The values `u_hi` of the ten masks are concatenated without padding.

5. *`d0` when all repetitions have the same size* (128s and EM-128s). We follow Table 5.1 and use the largest `d_i`, 11, instead of `k = 12`.

6. *Order of the leaves.* The overview on page 7 groups the leaves of each repetition together, while Figure 5.2 interleaves them. We follow the figure.

7. *Key of the leaf hash.* All repetitions share one value H0(iv), as in Section 3.3 and Figures 5.4 and 5.5.

8. *Domain separation* (page 19). We take `m || 8 + j` to mean appending the single byte $8+j$, and the 5 of H5 to mean one byte. All hashes use SHAKE128 at level 128 and SHAKE256 at the other levels. H3 outputs the root key before `ivpre`.

9. *The PRG* (Figure 3.6). The tweak is an integer and is added modulo $2^{32}$. The cipher is AES with a 128-bit block in all parameter sets, including the Even–Mansour ones.

10. *Operations that Figure 7.1 leaves implicit.* Multiplying by a public constant scales every coefficient without changing the degree, and subtraction is addition. In Figure 7.12 the degrees are aligned by `Add` and not by `DegLift`, which would clear the top coefficient.

11. *Order of the constraints.* Following Figure 7.19, the checks that the witness is binary come first. After them come `w[0] w[1]`, the key schedule and the encryption blocks.

12. *Ranges.* Section 3.2 defines the form `[a..b)`, and we take `[a..b]` to include both ends.

13. *Encodings.* The public key is hashed as `x || y` (page 64), and the signature takes the form given on page 66.

## Choices that leave the signature bytes unchanged

- For "If parsing fails" in Figure 8.3, we reject an input whenever its length is wrong. Strong unforgeability requires this check.
- `c_mult` never has padding, because `n_mult` is a multiple of 8 in all twelve sets.
- `Sign` in Figure 8.2 does not compare its two keys. Our implementation raises an error if the secret key is not in the key space or does not match the public key. A signer must make this check, recompute $y$ from its stored key or verify each signature before release. Otherwise a caller who changes $y$ learns the key or much of it, even with fresh $\rho$ (see [`../misuse`](../misuse/README.md)).

