"""The world of split_callers_inputs.py: arithmetic, the calls of the split seed and the split key, and the ideal parts.

Digits, weights, sums, slots, masks, MAC keys and check values are real, in Z[X]/(X^4 + 1) with a slot prime of 32 bits and a prime Q = P G + 1.
The polynomial of a label comes from a hash, so no lattice instance is built. Ideal parts: both proofs, the key session, signatures and a safe chain.
Tests that these calls make raise Refused("base") and are never dropped.
"""
import functools
from itertools import combinations

import numpy as np

from _inputs_kit import H, Net, Refused, flow, rising
from _seed_anchor_parties import GROUP, POINT, TURN, weights


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    return all(pow(a, d, n) in (0, 1, n - 1) or any(pow(a, d << r, n) == n - 1 for r in range(1, s)) for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37))


P = next(p for p in range(2**31 + 1, 2**32, 8) if prime(p))
D, B, J, VIEWS, B0, F = 16, 8, 4, 8, 2, 2**61 - 1      # unit of the low digit, bound on noise, components, views of a label, views of an epoch in shared labels, field of handles
ROOT = next(x for x in (pow(g, (P - 1) // 8, P) for g in range(2, 99)) if pow(x, 4, P) == P - 1)
SLOT = np.array([[pow(ROOT, (2 * s + 1) * b, P) for b in range(4)] for s in range(4)], object)
HOLD, LEAD, LEN, AHEAD = "hold", 2, 16, 2      # LEAD: epochs between the block that fixes an era and its start; LEN: blocks in an epoch; AHEAD: views by which an own label is due before its first view


def num(m, *a): return int.from_bytes(flow(32, *a), "little") % m
def draw(shape, m, *a): return np.array([num(m, i, *a) for i in range(int(np.prod(shape)))], object).reshape(shape)
def centred(x, m): return (x + m // 2) % m - m // 2
def quorum(N): return N - (N - 1) // 3
def poly(value, f, *a): return lambda x: (value + sum(num(F, k, *a) * pow(x, k, F) for k in range(1, f + 1))) % F
def at_zero(pts): return sum(y * functools.reduce(lambda r, z: r * z * pow(z - x, -1, F) % F, [z for z in pts if z != x], 1) for x, y in pts.items()) % F


@functools.cache
def bound(N): return max(sum(int(abs(g).sum(1).max()) for g in weights(N, S)) for S in combinations(range(N), quorum(N))) * (2 + D // 2 + B) + 1


@functools.cache
def unit(gap):
    """G near gap bounds of the larger size, with P G + 1 prime."""
    return next(G for G in range(gap * bound(7) // (2 * D) * 2 * D, 2**80, 2 * D) if prime(P * G + 1))


def locate(epoch, view):
    if view < B0:
        return (0, 0, (epoch * B0 + view) // VIEWS), (epoch * B0 + view) % VIEWS
    return (1, epoch, (view - B0) // VIEWS), (view - B0) % VIEWS


def view_at(label, p): return divmod(label[2] * VIEWS + p, B0) if label[0] == 0 else (label[1], B0 + label[2] * VIEWS + p)
def sums(N, S, lows, j): return sum((D * low[j] + D // 2) @ g.T.astype(object) for g, low in zip(weights(N, tuple(S)), lows))
def seal(era, i, epoch, view, token, mask): return H("seal", era, i, epoch, view, token, mask)[:12]
def window_digest(era, i, label, kd, w): return H("window", era, i, label, kd, w)
def near(x, G, margin): return [not margin <= v % G < G - margin for v in x]


class World(Net):
    """Chains, committees and the ideal parts. A share is a handle, and exact() gives its products with the elements of labels."""

    def open(n, N, C=None, gap=2**24):
        n.N, n.f, n.T, n.G = N, (N - 1) // 3, quorum(N), unit(gap)
        n.Q, n.salt = P * n.G + 1, n.rng.bytes(32)
        n.C = tuple(sorted(int(c) for c in n.rng.choice(N, n.f, replace=False)) if C is None else C)
        n.good = [i for i in range(N) if i not in n.C]
        n.shares, n.pins, n.steer, n.true, n.runs, n.opened, n.shown, n.memo, n.regs = {}, {}, {}, set(), {}, {}, {}, {}, {}
        return n

    def listing(n):
        """Lasting keys and vote keys of a committee."""
        (sk, vk), (vs, vv) = (zip(*(n.pair("sig") for _ in range(n.N))) for _ in range(2))
        return dict(sk=sk, vs=vs), dict(keys=vk, votes=vv)

    def coefficients(n, key, era, label):
        at = key, era, label
        if at not in n.memo:
            n.memo[at] = [draw((J, 4), n.Q, n.salt, key, era, label, k) for k in range(n.T)]
            for (j, c), low in n.steer.get((era, label), {}).items():      # the harness plants a value near a boundary
                n.memo[at][0][j, c] = (n.G * num(P, "top", at, j, c) + low % n.G) * pow(len(GROUP[n.N]), -1, n.Q) % n.Q
        return n.memo[at]

    def exact(n, share, era, label):
        if share not in n.shares:
            return draw((J, 4), n.Q, "no key", share, era, label)
        key, i = n.shares[share]
        return sum(c @ TURN[POINT[n.N][i] * k % 8].T.astype(object) for k, c in enumerate(n.coefficients(key, era, label))) % n.Q

    def truth(n, key, era, epoch, view):
        """The seed that key, era and view fix. Whoever holds the key computes it."""
        label, p = locate(epoch, view)
        top = len(GROUP[n.N]) * n.coefficients(key, era, label)[0][p // 2] % n.Q // n.G
        return H("seed", era, epoch, view, [int(SLOT[2 * (p % 2) + h] @ top % P) for h in (0, 1)])

    # The split seed.
    def vk(n, era, i, share, salt=None):
        kd = H("vk", era, i, share, H("noise-seed", era, i, share) if salt is None else salt)
        n.pins[kd] = era, share
        return kd

    def make(n, era, i, share, label, kd=None, how="honest", search=0, coins=None, masks=None, spoil=False):
        """A window and its tokens. how: honest; up or down (valid, errors at one end of the range, other tokens); false (random low digits).
        search stands for the choices of a build, coins for other coins of the proof, masks for a further input of the masks, spoil for a fault in a low digit."""
        G, Q, nu = n.G, n.Q, H("noise-seed", era, i, share)
        kd, u = kd or n.vk(era, i, share), n.exact(share, era, label)
        y = (u + {"up": B, "down": 1 - B}.get(how, draw((J, 4), 2 * B + 1, "noise", nu, label) - B)) % Q
        top, low = y // G, y % G // D
        if how == "down":
            top, low = top - 1, low + G // D
        if how == "false":
            low = draw((J, 4), G // D, "false", nu, label)
        if spoil:
            low[0, 0] += 5
        tok = [tuple(int(SLOT[2 * (p % 2) + h] @ top[p // 2] % P) for h in (0, 1)) for p in range(VIEWS)]
        r = [num(Q, "mask", nu, label, p, masks) for p in range(VIEWS)]
        seals = [seal(era, i, *view_at(label, p), tok[p], r[p]) for p in range(VIEWS)]
        st = H("statement", era, i, label, kd, low, seals)
        c1 = H("commitment", H("coins", nu, st) if coins is None else coins, search)
        d1, d2 = n.mac(st, c1)
        w = dict(low=low, seals=seals, checks=[(r[p] + d1 * tok[p][0] + d2 * tok[p][1]) % Q for p in range(VIEWS)], c1=c1)
        err = centred(u - G * top - D * low, Q)
        if n.pins.get(kd) == (era, share) and all(-B <= e < D + B for e in err.flat):
            n.true.add(H(st, w))
        return w, tok

    def mac(n, st, c1): return num(n.Q, "mac key 1", st, c1), num(n.Q, "mac key 2", st, c1)

    def accept(n, era, i, kd, label, w):
        """The column, or None."""
        if set(w) != {"low", "seals", "checks", "c1"} or label[0] > 1 or np.shape(w["low"]) != (J, 4) or not all(0 <= x < 2 * n.G // D for x in w["low"].flat):
            return None
        st = H("statement", era, i, label, kd, w["low"], w["seals"])
        return dict(era=era, party=i, label=label, low=w["low"], seals=w["seals"], checks=w["checks"], mac=n.mac(st, w["c1"])) if H(st, w) in n.true else None

    def check(n, col, era, i, epoch, view, token):
        label, p = locate(epoch, view)
        if col is None or (col["era"], col["label"], col["party"]) != (era, label, i):
            return HOLD
        return all(0 <= t < P for t in token) and seal(era, i, epoch, view, token, (col["checks"][p] - col["mac"][0] * token[0] - col["mac"][1] * token[1]) % n.Q) == col["seals"][p]

    def verdict(n, era, N, epoch, view, S, tokens, cols):
        if len(S) != quorum(N) or len(tokens) != len(S) or not rising(S) or not all(0 <= i < N for i in S):
            raise Refused("base")
        got = [n.check(cols.get(i), era, i, epoch, view, t) for i, t in zip(S, tokens)]
        if False in got:
            raise Refused("base")
        return HOLD if HOLD in got else n.value(era, N, epoch, view, S, tokens, [cols[i]["low"] for i in S])

    def value(n, era, N, epoch, view, S, tokens, lows):
        p = locate(epoch, view)[1]
        top = sums(N, S, lows, p // 2) // n.G
        return H("seed", era, epoch, view, [int((SLOT[s] @ top + sum(int(SLOT[s] @ g[:, 0].astype(object)) * t[h] for g, t in zip(weights(N, tuple(S)), tokens))) % P) for h, s in enumerate((2 * (p % 2), 2 * (p % 2) + 1))])

    # The split key.
    def session(n, sid, late=()):
        """An attempt that ends. Gives the record, the points of the key that members hold while they run, and the files of helpers for late parties."""
        key = num(F, n.salt, "key", sid)
        record = dict(run=H("run", sid), id=H("id", key), late=tuple(late), helpers=tuple(range(n.N)))
        mine = {i: num(F, n.salt, "share", key, i) for i in range(n.N)}
        n.shares |= {s: (key, i) for i, s in mine.items()}
        files = {(j, h): poly(mine[j], n.f, "file", key, j)(h + 1) for j in late for h in range(n.N) if h != j}
        n.runs[H("root", record)] = dict(key=key, shares=mine, files=files, record=record)
        return record, {i: poly(key, n.f, "pads", key)(i + 1) for i in range(n.N)}, files

    def fetch(n, sid, keys, root, record, proof):
        if H("root", record) != root or record["run"] != H("run", sid) or len(proof) != quorum(len(keys)) or not all(i in range(len(keys)) and n.valid(keys[i], s, "root", sid, root) for i, s in proof.items()):
            raise Refused("base")
        return record

    def sound(n, root, j, h, x): return n.runs[root]["files"].get((j, h)) == x

    def register(n, era, root, i, sk, helpers=(), files={}, salt=None, build=1):
        """The share and the registration. A helper's commitment hides through one proof: a second list of helpers, or a second build, shows the point of each helper in both."""
        run = n.runs[root]
        if i in run["record"]["late"]:
            if len(helpers) != n.f + 1 or not rising(helpers) or not all(h in range(n.N) and h != i and n.sound(root, i, h, files.get(h)) for h in helpers):
                raise Refused("base")
            for h in helpers:
                if n.opened.setdefault((root, i, h), (tuple(helpers), build)) != (tuple(helpers), build):
                    n.shown[root, i, h] = files[h]
        kd = n.vk(era, i, run["shares"][i], salt)
        n.regs[H(root, i, kd, tuple(helpers))] = True
        return run["shares"][i], dict(party=i, kd=kd, helpers=tuple(helpers), sig=n.sign(sk, "registered", root, i, kd, tuple(helpers)))

    def registered(n, keys, root, r): return r["party"] in range(len(keys)) and n.valid(keys[r["party"]], r["sig"], "registered", root, r["party"], r["kd"], r["helpers"]) and H(root, r["party"], r["kd"], r["helpers"]) in n.regs
