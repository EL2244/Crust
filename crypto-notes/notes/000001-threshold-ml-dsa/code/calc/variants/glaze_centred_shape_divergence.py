#!/usr/bin/env python3
"""Run: python3 glaze_centred_shape_divergence.py   (needs numpy and mpmath; some seconds)

What one release shows of the rest if a build keeps the 16^2 on a variance, for the text under Table 4a of
proofs/glaze-centred.md. Rows 20 and 28 take 20 dealt rests each that pass KeyCheck of the reference. The joint test is
ideal, so nonce plus c times rest has the form n_0 + x (g / kappa - phi w) + n_1, with a standard normal g and the
deviation 16 on n_1. All draws are normal, and all polynomials show in full, with no cells. At each of the 128 pairs of
roots the covariance is then exact, and the figure is its divergence from the normal law on the variances that the build
draws plus 16^2, which reads no secret. The last column takes the variances of the specification in their place.
The control is the specified nonce, and the build with var2 in w gives the scale of Table 4a.
"""
from math import log2

import numpy as np

from _glaze_centred_rests import C, divisors, rests

ROOTS = np.exp(1j * np.pi * np.outer(np.arange(256), 2 * np.arange(128) + 1) / 256)


def divergence(x, kappa, draw, in_gamma, in_w, against):
    """The sum over the roots, in nats. x holds the values of the rest at the roots, one row for each root."""
    phi = 1 / kappa**2 / (1 + np.sqrt(1 - (abs(x) ** 2 / in_gamma).sum(1) / kappa**2))
    a, outer = x * draw / in_w, lambda u, v: u[:, :, None] * v[:, None, :].conj()
    along = phi**2 * (abs(x) ** 2 * draw / in_w**2).sum(1) + 1 / kappa**2
    more = along[:, None, None] * outer(x, x) - phi[:, None, None] * (outer(x, a) + outer(a, x)) + np.diag(draw - against)
    ends = np.linalg.eigvalsh(more / np.sqrt(np.outer(against + 256, against + 256)))
    return np.where(abs(ends) > 1e-3, ends - np.log1p(ends), ends**2 / 2 - ends**3 / 3 + ends**4 / 4).sum()


print("row | build | log2 of the divergence per release: mean over 20 rests (least, largest) | mean against the specified variances")
for no in (20, 28):
    row, rng, right, keys = C.ROW[no], np.random.default_rng(no), divisors(no), []
    l = C.FM[row[0]][1]
    while len(keys) < 20:
        x = rests(rng, no, 1)[0]
        kappa, verdict = C.key_check(row, x.tolist())
        if verdict == "pass":
            keys.append(((x @ ROOTS).T, (np.array(kappa) @ ROOTS).real / float(C.scale(row))))
    on, second, narrow = right + 256, right.copy(), right.copy()
    second[l], narrow[l] = on[l], right[-1]
    for text, draw, in_gamma, in_w in (("16^2 left on in w", right, right, on), ("16^2 left on in the Gamma behind phi", right, on, right),
                                       ("16^2 left on in both", right, on, on), ("16^2 left on in the second draw alone", second, right, right),
                                       ("var2 on polynomial l in w", right, right, narrow), ("control, the specification", right, right, right)):
        own, other = ([divergence(x, kappa, draw, in_gamma, in_w, against) for x, kappa in keys] for against in (draw, right))
        if max(own) < 2**-85:
            print(f"{no} | {text} | under -85, the rounding of this script")
        else:
            print(f"{no} | {text} | {log2(np.mean(own)):.1f} ({log2(min(own)):.1f}, {log2(max(own)):.1f}) | {log2(np.mean(other)):.1f}")
