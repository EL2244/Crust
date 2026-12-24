"""Serac (proofs/serac.md, layout (2)): pads of the low part that name the item and not the block.

Run:  python3 attacks-serac-block-pads.py   (about two minutes)

The parties are those of variants/names_serac_inputs.py, whose blocks of a stage form one item, at full size: ten holders, f = 3, seven signers.
Set-up, key generation and the gates of batches are ideal there. Three honest signers open two neighbouring blocks of each stage, whose other
openers are corrupt. Each of the three gets a false top of its own, so its two messages differ by values under its challenge.
"""
import importlib
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need these)
import numba  # noqa: F401

import _mldsa65 as M

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("names_serac_inputs")).items() if not k.startswith("_")})
for name in [x for x in sys.modules if x.startswith("_names_serac_parties")]: sys.modules[name].SLOT = SLOT + (29,)      # a fourth slot
BAD, told = (1, 5, 10), np.full(768, q // 2)


def attempt(net, c, S, first):
    """One equation on s2 for each pair of places of the two blocks, once both masks are removed."""
    a = atts(c, S)[0]; top(c, a); kit, seen = c.kit(S), {0: [], 1: []}; parts = {t: [c.p.blocks(S, t)[(first + i) % 7] for i in (0, 1)] for t in seen}
    for j in set(parts[0][0][2]) & set(parts[0][1][2]):
        W, ch = made_up(c, a, j); d, e = H(c.att[a]["d"][0], W), low(c.att[a] | dict(c=ch)); T = np.array([times(ch, v) for v in np.eye(256, dtype=np.int64)]).T
        for t in seen:
            m, side, by, row = must(c.H[j].stage(al=a, **({"kit": kit} if t else {}))), 0, [], np.zeros((109, 6, 256), np.int64); d = H(d, kit) if t else d
            for sign, (b, (lo, hi), O) in zip((1, -1), parts[t]):
                (l,) = set(O) & set(BAD); L, at = int(lag(Fq, 0, j, O)), np.arange(lo, lo + 109)
                pad = stream(point(c, pairkey(c.kid, j, l), l), "q", hi - lo, spot(net, "low", d, t, b), j, l, (c.kid, c.su))
                known = sum(int(lag(Fq, j, x, (0,) + BAD)) * point(c, e, x)[lo:hi] % q for x in BAD)
                side = side + sign * (m[t, b] - (pad if j < l else -pad) - L * (known % q))[:109]; by.append(sign * L * int(lag(Fq, j, 0, (0,) + BAD)) % q)
                row[at - lo, at // 256] -= 16 * by[-1] * T[at % 256]
            seen[t].append((by, side % q, row.reshape(109, -1) % q)); t or c.H[j].take_stage(al=a, x=told); d = H(d, told, None)
    c.stock[kit]["st"], cross = ("spent",), lambda x, y: (x[0] * y[1] - x[1] * y[0]) % q
    for rows_ in seen.values():
        u, v, w = (x[0] for x in rows_); free = cross(v, w), cross(w, u), cross(u, v)      # the sum of the three rows under these weights reads neither mask
        yield sum(k * x[2] % q for k, x in zip(free, rows_)) % q, sum(k * x[1] % q for k, x in zip(free, rows_)) % q


def found(drop):
    net = World(7, drop); c = liar(net, N=10, f=3, bad=BAD); sets = ((1, 2, 3, 4, 5, 6, 7), 0), ((2, 3, 4, 5, 6, 7, 10), 6), ((2, 3, 5, 6, 7, 8, 10), 2)
    m, y = map(np.concatenate, zip(*(x for S, first in sets * 3 for x in attempt(net, c, S, first)))); s2 = M.centre(M.solve(m, y)[0])
    A, rest = M.expand_a(c.rho), M.ntt(c.H[1].keys[c.kid]["t"].reshape(6, 256) - s2.reshape(6, 256))
    s1 = M.centre(M.intt(np.array([M.solve(A[:, :, x], rest[:, x])[0] for x in range(256)]).T))
    return int((s2 == c.key.s2).sum()), M.forges(pk_of(c.rho, c.t1), s1, net.rng)


got = found(["block in pads"]) + found([])
print("nine attempts on three signer sets, with three false tops each: %d of 1536 coefficients of s2, and the key signs: %s; with the block in the label %d, %s" % got)
holds = got[:2] == (1536, True) and got[2] < 9 and not got[3]
print("all checks hold:", holds)
sys.exit(0 if holds else 1)
