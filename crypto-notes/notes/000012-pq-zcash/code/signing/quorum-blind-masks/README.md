# Quorum-blind masks

Code for [Masking Shamir shares without naming a quorum](../../../notes/signing/quorum-blind-masks.md).

`masks.py` computes the sizes of Section 4 and the values of the bounds in Section 2. It then checks the linear algebra of Theorem 1 over GF(11) and GF(256), for up to seven members at fixed points and every threshold and seed-set size. Every quorum opens a random sharing under random masks. For every corrupt set, the unknown masks make the answers uniform below a quorum, and absorb any change to the sharing that keeps the secrets and the corrupt shares.

Run `python3 masks.py`, which needs numpy. The output is in `masks.out`.
