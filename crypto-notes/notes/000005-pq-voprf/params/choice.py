"""Chosen shapes: sh = (N, n, d, m, tau, G). search.py rewrites them."""
# The entry of primes.json, the words of a digest, the level of both proofs, and the words reduced mod p.
FIELD, HW, LEVEL, WIDE = "cat3", 7, 202, 12
CHOICE = {
 "P192T": dict(id=2, mode=0, n_main=1, reps=0, fold=1, sh=(256, 9, 256, 1, 2, 1), q=2146959361, du=18, dv=15, J1=264, J2=208, fh=975, Jg=432),
 "V192": dict(id=3, mode=1, n_main=1, reps=0, fold=20, sh=(512, 7, 64, 5, 1, 1), q=281255933378561, du=26, dv=21, J1=272, J2=224, Jg=320),
 "V192T": dict(id=4, mode=1, n_main=1, reps=0, fold=20, sh=(512, 7, 64, 5, 2, 1), q=281255933378561, du=26, dv=21, J1=312, J2=232, Jg=320),
 "B192": dict(id=5, mode=2, n_main=31, reps=7, fold=1, sh=(512, 7, 64, 8, 1, 4), q=281255933378561, du=27, dv=21, J1=496, J2=352, Jg=320),
}
