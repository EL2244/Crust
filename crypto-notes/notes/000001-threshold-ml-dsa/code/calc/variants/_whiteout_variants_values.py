"""Values for the toy on variants of Whiteout: linear forms over the reals, whose view gives the width that is left on the key, or vectors at full size."""
import functools
import importlib
import sys
from fractions import Fraction
from math import log
from pathlib import Path

import numpy as np

from _inputs_kit import H, Net, flow

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
st, ml = importlib.import_module("_steer"), importlib.import_module("_mldsa")
Q, PS = ml.Q, ml.SETS[65]
ROOTS = np.exp(1j * np.pi * np.outer(2 * np.arange(128) + 1, np.arange(256)) / 256)
row = lambda W, s, a, P, p=None: dict(W=W, s=s, a=a, P=P, p=p)
ROWS = {  # variances for forms, where a challenge has the mean square 1; widths at full size
    "even": row((60, 60), (2 / 3, 2 / 3), (1 / 3, 1 / 3), 2.5), "lean": row((36, 60), (2 / 3, 2 / 3), (1 / 3, 1 / 3), 2.5), "many": row((60, 60), (2 / 3, 2 / 3), (1 / 3, 1 / 3), 1.0),
    "broad": row((120, 60), (2 / 3, 2 / 3), (1 / 3, 1 / 3), 2.5), "deep": row((60, 60), (1 / 4, 1 / 4), (1 / 8, 1 / 8), 2.5),
    "one": row((28000, 18000), (64, 64), (8.9, 6), 640, 2**18 - 5), "wide": row((33000, 22000), (64, 64), (8.9, 6), 392, 2**19 - 1),
    "second": row((69500, 18000), (64, 64), (8.9, 6), 640, 2**20 - 3), "frugal": row((117000, 22000), (64, 64), (28.7, 6.02), 392),
}


def weights(xs, x):
    """Interpolation from the points xs to x."""
    out = []
    for i in xs:
        r = Fraction(1)
        for j in xs:
            r *= Fraction(x - j, i - j) if j != i else 1
        out.append(r)
    return out


def form(*terms):
    out = {}
    for k, f in terms:
        for v, a in f[1]:
            out[v] = out.get(v, 0) + float(k) * a
    return ("form", tuple(sorted(((v, round(a, 10)) for v, a in out.items() if abs(a) > 1e-9), key=repr)))


def var(key, part, kind, label): return ("form", (((key, part, kind, repr(label)), 1.0),))


class Forms:
    """A variable is Gaussian (g), uniform (u) or the image of a Gaussian of the first part (i). It is hidden while its key is."""
    roots, slack = 1, 0

    def __init__(a): a.var = {}
    def spread(a, r): return r["W"], r["s"], r["a"]
    def cut(a, r, m): return 0
    def ring(a, name, r, m=1): return name

    def draw(a, key, label, v):
        y = var(key, 1, "g", label), var(key, 2, "g", label)
        a.var.update({y[0][1][0][0]: v[0], y[1][1][0][0]: v[1]})
        return y

    def flat(a, key, label, ring): return var(key, 1 if ring in "pz" else 2, "u", (ring, label))
    def add(a, ring, *terms): return form(*terms)
    def lift(a, y): return ("form", tuple(((k, 2, "i", l), x) for (k, _, _, l), x in y[1]))
    def image(a, rho, y1, y2): return form((1, a.lift(y1)), (1, y2))
    def enc(a, v, r, m): return v
    def dec(a, v, r, m): return v
    def fits(a, v, ring): return isinstance(v, tuple) and v[:1] == ("form",) and all(x[0][1] == (1 if ring in "pz" else 2) for x in v[1])
    def times(a, c, k, v, ring): return form((c * float(k), v))
    def key(a, rho, t): return H("pk", rho, t)
    def mu(a, pk, msg): return H("mu", pk, msg)

    def steer(a, rec, r, mu, w, count, peak):
        w, t = H(mu, w), H(rec["t"])
        xs = [(flow(8, "score", w, t, n) if count > 1 else b"", -log((int.from_bytes(flow(6, "c", w, n), "little") + 1) / 2**48), n) for n in range(count)]
        best = min((x for x in xs if x[1] <= peak), default=None)
        return best and dict(c=best[1] ** .5, ct=H("ct", mu, w, best[2]), spec=[best[1]])

    def assemble(a, rec, pk, msg, w, ch, z, ring, s1):
        """An ideal verifier: z less c s1 is a sum of pieces whose images stand in w."""
        r = form((1, z), (-ch["c"], s1))
        return all(v[2] == "g" for v, _ in r[1]) and all(v[2] == "g" for v, _ in form((1, w), (-1, a.lift(r)))[1])

    def left(a, seen, known, targets):
        """For each target, its variance given the view."""
        def clear(forms, flat):
            pivots, rows = {}, []
            for r in forms:
                while True:
                    loose = [v for v in r if v[2] in flat]
                    v = next((v for v in loose if v in pivots), loose[0] if loose else None)
                    if v is None or v not in pivots:
                        pivots.update({v: r}) if v else r and rows.append(r)
                        break
                    p = pivots[v]
                    r = {k: x for k in r.keys() | p.keys() for x in [r.get(k, 0) - r[v] / p[v] * p.get(k, 0)] if abs(x) > 1e-7}
            return rows
        hid = lambda f: {v: x for v, x in f[1] if v[0] not in known}
        one = clear([r for r in map(hid, seen) if r and next(iter(r))[1] == 1], "u")
        two = clear([r for r in map(hid, seen) if r and next(iter(r))[1] == 2] + [{(k, 2, "i", l): x for (k, _, _, l), x in r.items()} for r in one], "ui")
        out = []
        for u in map(hid, targets):
            rows = one if next(iter(u), (0, 1))[1] == 1 else two
            at = {v: j for j, v in enumerate({v for r in rows + [u] for v in r})}
            G = np.zeros((len(at), len(rows) + 1))
            for i, r in enumerate(rows + [u]):
                for v, x in r.items():
                    G[at[v], i] = x * a.var[v] ** .5
            fit = G[:, :-1] @ np.linalg.lstsq(G[:, :-1], G[:, -1], rcond=1e-9)[0] if rows else 0
            out.append(float(((G[:, -1] - fit) ** 2).sum()))
        return out


@functools.lru_cache(None)
def matrix(rho): return ml.expand_a(PS, rho)


class Full:
    """Vectors of ML-DSA-65, with numpy's samplers seeded by hashes."""
    roots, slack = 128, 4

    def __init__(a): a.memo = {}
    def spread(a, r): return tuple(W * W - 49 * s * s for W, s in zip(r["W"], r["s"])), tuple(s * s for s in r["s"]), tuple(x * x for x in r["a"])
    def bits(a, r, m): return 23 - max(b for b in range(13) if 100 * m * (4**b // 12) <= 2 * r["W"][1] ** 2)
    def cut(a, r, m): return (Q / 2 ** a.bits(r, m)) ** 2 / 12
    def ring(a, name, r, m=1): return (r["p"], 1280) if name == "p" else (2 ** a.bits(r, m), 1536) if name == "w" else (Q, 1280 if name == "z" else 1536)
    def rng(a, *x): return np.random.default_rng(int.from_bytes(H(*x), "little"))
    def draw(a, key, label, v): return tuple(np.rint(a.rng(key, label, n).normal(0, x ** .5, n)).astype(np.int64) for x, n in zip(v, (1280, 1536)))
    def flat(a, key, label, ring): return a.rng(key, label).integers(0, *ring)
    def unit(a, k, n): return Fraction(k).numerator * pow(Fraction(k).denominator, -1, n) % n
    def add(a, ring, *terms): return sum(a.unit(k, ring[0]) * (v % ring[0]) % ring[0] for k, v in terms) % ring[0]
    def image(a, rho, y1, y2): return (ml.mat_vec(matrix(rho), y1 % Q, ml.ZETAS) + y2) % Q
    def enc(a, v, r, m): return ((v << a.bits(r, m)) + Q // 2) // Q % 2 ** a.bits(r, m)
    def dec(a, v, r, m): return (v * Q + (1 << a.bits(r, m) - 1)) >> a.bits(r, m)
    def fits(a, v, ring): return isinstance(v, np.ndarray) and v.shape == (ring[1],) and 0 <= v.min() and v.max() < ring[0]
    def times(a, c, k, v, ring): return ml.times(c, a.unit(k, ring[0]) * v % ring[0]) % ring[0]
    def key(a, rho, t): return ml.pk_encode(rho, ml.power2round(t)[0])
    def mu(a, pk, msg): return ml.message_hash(pk, b"", msg)

    def steer(a, rec, r, mu, w, count, peak):
        at = H(rec["rho"], rec["t"], mu, w, count, peak)
        if at not in a.memo:
            st.admissible = lambda ps, c: (abs(ROOTS @ c) ** 2).max() <= peak
            x = st.steer(st.Key(PS, matrix(rec["rho"]), ml.power2round(rec["t"])[1], r["W"][1], 16, count.bit_length() - 1), mu, w)
            a.memo[at] = x and dict(shift=x[0], w1=x[1], ct=x[2], c=x[3], spec=list(abs(ROOTS @ x[3]) ** 2))
        return a.memo[at]

    def assemble(a, rec, pk, msg, w, ch, z, ring, s1=None):
        from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
        z = (z + ring[0] // 2) % ring[0] - ring[0] // 2
        sig = st.combine(PS, matrix(rec["rho"]), ml.power2round(rec["t"])[0], ch["w1"], ch["ct"], ch["c"], (z + ch["shift"]) % Q)
        return bool(sig) and MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg) is None


class World(Net):
    """source is None, or "repeats" if the source of honest parties returns one secret value, or "known" if the adversary reads its fresh values."""

    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.ar, w.seen, w.source, w.keys, w.domain, w.bad, w.pieces = Forms(), [], None, {}, w.rng.bytes(32), set(), {}

    def shapes(w, rule):
        w.met.add(rule)
        return rule not in w.drop

    def see(w, x):
        if isinstance(x, tuple) and x[:1] == ("form",):
            w.seen.append(x)
        elif isinstance(x, dict):
            w.see(list(x.values()))
        elif isinstance(x, (list, tuple)):
            [w.see(y) for y in x]
        elif isinstance(x, bytes):
            w.known.add(x)
        return x

    def shared(w, *name, shown=False):
        """A key from an ideal set-up."""
        k = w.keys.setdefault(name, w.rng.bytes(32))
        shown and w.tell(k)
        return k

    def under(w, pieces, a):
        """True if a piece, or the sum of all, keeps less than the variance a in some part."""
        targets = [[p[x] for p in pieces] + [form(*[(1, p[x]) for p in pieces])] for x in (0, 1)]
        left = w.ar.left(w.seen, w.close(), targets[0] + targets[1])
        n = len(targets[0])
        w.least = min(min(left[:n]) / a[0], min(left[n:]) / a[1])
        return w.least < 1 - 1e-6
