"""Section 3 of moulin-unaided-engine.md: the reference string."""
import functools
import numpy as np
from . import ring as r
from .encoding import G


def element(name, seed, k, k2, iota, n):
    """One element modulo Q_iota: one stream for each prime, under its subscript, joined as residues."""
    seed_part = (seed,) if seed else ()
    return r.R(iota, np.stack([G("crs", name, *seed_part, k, k2, kk).uniform(n, r.PRIMES[kk]).astype(np.uint64)
                               for kk in r.MODULI[iota]]))


@functools.lru_cache(maxsize=656)
def A(j):
    return element("ct", None, j, 0, 1, r.N)


@functools.lru_cache(maxsize=1)
def consts():
    return dict(cm=element("cm", None, 0, 0, 1, r.N), ka=element("ka", None, 0, 0, 2, r.N),
                ca=element("ca", None, 0, 0, 3, r.N), cb=element("cb", None, 0, 0, 3, r.N))


@functools.lru_cache(maxsize=1)
def U():
    """6 by 6 over O_e, residues (primes, 6, 6, 1024)."""
    rows = [[element("ae", None, a, b, 3, 1024) for b in range(6)] for a in range(6)]
    return r.R(3, np.stack([np.stack([e.res for e in row], axis=1) for row in rows], axis=1))


@functools.lru_cache(maxsize=300)
def V(i, seed):
    """V_i, 32 by 6 over O_e."""
    rows = [[element("w", seed, 32 * (i - 1) + a, b, 3, 1024) for b in range(6)] for a in range(32)]
    return r.R(3, np.stack([np.stack([e.res for e in row], axis=1) for row in rows], axis=1))
