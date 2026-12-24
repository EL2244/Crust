"""The check of _shared_proof.py with sixteen radii in the leaf, a two-sided (R3) and (R11)."""
import numpy as np

import _shared_proof as shared
from _adaptive import CENTRES, LEAF, NEW
from _shared_fixed import START
from _shared_proof import BOUND, HIGH, M, P, SCALE, Group, H, field, fold, lock_key, lock_share, ring

SIZES, PLACE, at = [m for m, n in NEW.values() for _ in range(n)], {}, 0
for name, (_, n) in NEW.items():
    PLACE[name], at = slice(at, at + n), at + n
RADII, CENTRE = slice(258, LEAF), [0] * at
CENTRE[RADII] = CENTRES
for name, value in dict(rank=M // 2, radius=2**16, pad=2**19, carry=1).items():
    CENTRE[PLACE[name].start] = value
shared.SIZES, shared.PLACE = SIZES, PLACE  # the masks and the other equations read these
LOWER = np.array(START[1:], dtype=object)


def vectors(x, kappa, parity, x0, pub, b, drop=()):
    """The claim of _shared_proof.py, with two changes at places that it has already."""
    X, Y, Z = shared.vectors(x, kappa, parity, x0, pub, b[:37], [d for d in drop if d not in ("lower", "pick")])
    e, pick = X[405:421], 0 if "pick" in drop else b[37]
    if "lower" not in drop:
        X[434] = (X[434] - e @ LOWER) % P
    Y[405:421] = (Y[405:421] + pick * x[RADII]) % P
    return X, Y, (Z + pick * x[PLACE["radius"]][0]) % P


first_coin = lambda name, i, pub, v: H("batch", name, i, pub["view"], pub["o"], list(v))


def prove(G, i, name, x, kappa, pub, rules=()):
    v = x - CENTRE + G.mask(0, i, name)
    h, mask = first_coin(name, i, pub, v), G.fold_mask(0, i, name)
    X, _, _, _, sent = fold(*vectors(x, kappa, G.parity(0, i, pub["coin"]), mask[18], pub, field(h, n=38), rules), h, mask)
    return dict(v=v, sent=sent, x=X)


def point(G, j, i, name, pool, proof, kappa_masked, pub, rules=()):
    """Party j's point of the check value of prover i, or None if a length or the leaf is wrong."""
    if any(abs(a) >= b for a, b in zip(proof["v"], G.range)) or H("leaf", list(proof["v"][:258 if "leaf" in rules else LEAF])) != pub["leaf"]["leaf" in rules]:
        return None
    h, mask = first_coin(name, i, pub, proof["v"]), G.fold_mask(j, i, name)
    x, kappa = proof["v"] + CENTRE - G.mask(j, i, name), kappa_masked - G.kappa_mask(j, i, pool)
    X, Y, Z, h, _ = fold(*vectors(x, kappa, G.parity(j, i, pub["coin"]), mask[18], pub, field(h, n=38), rules), h, mask, proof["sent"])
    return (field(h, proof["x"])[0] * (X - proof["x"]) + proof["x"] * Y - Z) % P
