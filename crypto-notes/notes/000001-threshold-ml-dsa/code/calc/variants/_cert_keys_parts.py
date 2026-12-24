"""Small parts of certificates_keys_inputs.py: a field of 257 elements, polynomials on linear forms, and the ideal parts (KEM, engine, coins of tests of degree)."""
import numpy as np

import _inputs_kit as kit
from _inputs_kit import H, Lin, Net, Party, Refused, flow, step, wire, xor

P = kit.PRIME = 257      # small, so that a choice among sets of late falls can be seen to pass a test
NV, NT = 5, 2            # values of s1 and of t


def nums(count, *label): return np.frombuffer(flow(2 * count, "nums", *label), "<u2").astype(np.int64) % P
def const(x): return np.array([Lin(int(v)) for v in np.ravel(x)], object)
def same(a, b): return len(a) == len(b) and all(x == y for x, y in zip(a, b))
def total(vs): return sum(vs[1:], vs[0])
def slots(k): return [-s for s in range(k)]
def blocks(n, k): return -(-n // k)


def lag(xs, x):
    """Lagrange weights of the points xs at x."""
    out = {}
    for a in xs:
        up = down = 1
        for b in xs:
            if b != a:
                up, down = up * (x - b) % P, down * (a - b) % P
        out[a] = up * pow(down, -1, P) % P
    return out


def at(pts, x, deg=None):
    """The value at x of the polynomial through the first deg + 1 points."""
    xs = sorted(pts)[:None if deg is None else deg + 1]
    return pts[x] if x in xs else total([pts[a] * w for a, w in lag(xs, x).items()])


def fits(pts, deg): return all(same(at(pts, x, deg), pts[x]) for x in sorted(pts)[deg + 1:])
def unpack(pts, k, deg): return np.stack([at(pts, s, deg) for s in slots(k)], 1).reshape(-1)      # values in order, from points of packed blocks
def lane(v, k): return {s: v.reshape(-1, k)[:, i] for i, s in enumerate(slots(k))}               # slots of the blocks that hold v
def pad_to(v, n): return np.concatenate([v, const(np.zeros(n - len(v)))])
def mul(M, v): return np.array([total([v[j] * int(M[i, j]) for j in range(len(v))]) for i in range(len(M))], object)


def kernel(rng, M):
    """A nonzero vector that the rows of M send to zero."""
    M, cols, row = M.copy() % P, [], 0
    for c in range(M.shape[1]):
        p = next((i for i in range(row, len(M)) if M[i, c]), None)
        if p is None:
            e = np.zeros(M.shape[1], np.int64)
            e[c] = 1
            for i, cc in enumerate(cols):
                e[cc] = -M[i, c] % P
            return e * int(rng.integers(1, P)) % P
        M[[row, p]] = M[[p, row]]
        M[row] = M[row] * pow(int(M[row, c]), -1, P) % P
        for i in range(len(M)):
            if i != row:
                M[i] = (M[i] - M[i, c] * M[row]) % P
        cols.append(c)
        row += 1


class World(Net):
    """The net with rows of tests, an ideal engine for the key and the products on it, and ideal coins for tests of degree."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.r, n.shut, n.runs, n.quiet = 3, n.rng.bytes(32), {}, False

    def has(n, rule):
        """False if a rule on how all parties form a value is dropped."""
        n.met.add(rule)
        return rule not in n.drop

    def show(n, x): return x if n.quiet else super().show(x)

    def fixes(n, key=None):
        """The number of independent sums on these values of a key (or on all keys) that the view fixes."""
        known, aim = n.close(), [k for x in key[:NV] for k in x.c] if key is not None else n.keyvars
        hidden = {v for (k, _, _), v in n.var.items() if k not in known} | set(n.keyvars) - set(aim)
        rows = {tuple(sorted((k, v) for k, v in x.c.items() if k in hidden or k in aim)) for x in set(n.forms)} - {()}
        cols = {k: i for i, k in enumerate(sorted({k for x in rows for k, _ in x} - set(aim)) + list(aim))}
        M = np.zeros((len(rows), len(cols)), np.int32)
        for i, x in enumerate(sorted(rows)):
            for k, v in x:
                M[i, cols[k]] = v
        found = 0
        for c in range(len(cols)):
            on = np.flatnonzero(M[:, c])
            if len(on):
                found += c >= len(cols) - len(aim)
                M[on[1:]] = (M[on[1:]] - np.outer(M[on[1:], c] * pow(int(M[on[0], c]), -1, P) % P, M[on[0]])) % P
                M[on[0]] = 0
        return found

    def poly(n, key, label, fixed, deg, count, xs):
        """Points at xs of count polynomials of degree deg, with the fixed values and all else from the stream of key."""
        pts = dict(fixed)
        for i in range(deg + 1 - len(fixed)):
            pts[100 + i] = n.stream(key, count, label, i)
        return {x: at(pts, x) for x in xs}

    def kem_pair(n, seed, *label):
        dk = n.F(seed, "dk", *label)
        n.sks[flow(32, "kem", dk)] = dk
        return dk, flow(32, "kem", dk)

    def seal(n, ek, coins):
        """As in ML-KEM, whoever decapsulates learns the coins."""
        ct, ss = n.encaps(ek, coins)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), coins)
        return ct, ss

    def coin(n, count, *name): return nums(count, n.shut, *name)

    def engine(n, rid, f):
        """The values of s1 and s2 in a run, on polynomials of degree f."""
        if rid not in n.runs:
            s = np.concatenate([n.secret(NV), n.stream(n.shut, NT, rid, "s2")])
            n.runs[rid] = dict(s=s, pts=n.poly(n.shut, (rid, "engine"), {0: s}, f, NV + NT, range(1, 40)), keys={}, under={}, tags={}, dealt={}, f=f)
        return n.runs[rid]

    def mac(n, kappa, rows, width):
        return nums(n.r * width, kappa, "K").reshape(n.r, width), {j: n.stream(kappa, n.r, "pad", j) for j in rows}

    def corrections(n, rid, A):
        """True products on the keys and tag shares that the parties gave to the engine, and on the masks as the base got them."""
        e = n.runs[rid]
        X, out = mul(A, e["s"][:NV]) + e["s"][NV:], {}
        for v, kappa in e["keys"].items():
            if v[0] == "new":
                K, B = n.mac(kappa, [0], NT)
                out[v] = mul(K, X) + B[0] - total([t["tau"][v] for t in e["tags"].values()])
            else:
                for j, t in e["tags"].items():
                    m = flat(at({x: y for x, (_, y) in sorted(e["dealt"][j].items(), key=lambda z: z[1][0].corrupt)[:e["f"] + 1]}, 0), t["tau"])      # the check fixes the values at the points of places that are honest now
                    K, B = n.mac(kappa, e["tags"], len(m))
                    out[v, j] = mul(K, m) + B[j] - t["tau"][v]
        return out, {v: H("kappa", x) for v, x in e["keys"].items()}


def flat(R, tau): return np.concatenate([R] + [tau[v] for v in sorted(tau) if v[0] == "new"])
def matrix(rho): return nums(NT * NV, rho, "A").reshape(NT, NV)
