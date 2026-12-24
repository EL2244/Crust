# A lower bound in bytes on the replies of one class of hash signers

`python3 bounds.py > bounds.out` computes both tables of [the page](../../../notes/signing/hash-signer-reply-floor.md), the integral $T(B)$ of its Section 3, and the figures for SLH-DSA-128f, a growing cache, a stronger host and the forger's size. It needs NumPy and SciPy, and takes a few seconds.
