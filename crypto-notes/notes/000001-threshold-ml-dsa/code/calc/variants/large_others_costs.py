"""Terms and prices of proofs/large-others-adaptive.md: Serac and Yedoma for large groups under falls.

Run:  python3 large_others_costs.py        (about two minutes)

The static terms of the signers are inputs: 2^-99 for Serac's far end (moulin_cores_keys.py), and 2^-123 and the factor 1.07 for Yedoma (exact_seeds_rates.py).
Serac's losses take the printed constants of proofs/serac.md (section 1, Lemmas 3 and 4) and of Theorem 4 in proofs/serac-large.md.
"""
import contextlib
import io
import sys
from math import ceil, comb, exp, log, log2
from pathlib import Path

from _large import Large

HERE, q, p, bad = Path(__file__).resolve().parent, 8380417, 1021, []
LQ, LP = log2(q), log2(p)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def load(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().rsplit(mark, 1)[0], space)
    return space


plain = Large.batch
LA = load("large_adaptive_costs.py", "old, P = Large.batch")
QT, add, counts = LA["QT"], LA["add"], LA["counts"]
P = dict(rows=0, form=0, first=False, note=32, n_p=20, n_q=9)
sums = lambda ell: (9 + (ell - 256) // 23, 20 + (ell - 260) // 10 if ell > 260 else 20)      # sums of the link modulo q and p


def rings(w, more):
    """Bits of a binary check ring, and the degrees over F_q and F_p, that are 'more' bits larger than the printed ones."""
    return LA["rings"](w, more) + (26 + ceil(more / LP),)


def batch(s, entries, rs=(), leaves=0, dealers=None, primes=(), forms=(), n_p=0, **kw):
    """A batch with wider rings, or with the test of form before link and weights."""
    first = P["first"]
    def run(more):
        keep, (s.ell, dq, dp) = s.ell, rings(s.w, more)
        size = {32: 32 + ceil(23 * dq / 8) - ceil(23 * 11 / 8), 32.5: 10 * dp / 8}
        fs = [size[32] if x == 32 else x * s.ell / keep for x in forms]
        ps = list(primes) + [(32, -1)] * bool(leaves and not any(e == 32 for e, _ in primes))
        x, y = (plain(s, entries, rs, leaves, dealers, [(size[e], n) for e, n in ps] + extra, forms=fs, n_p=n_p and P["n_p"], **dict(kw, n_rho=kw.get("n_rho", 9) and P["n_q"])) for extra in ([(32, -1)], [(32, -1)] * 2))
        s.ell = keep
        for k in ("up", "parts"):      # take off the ring of 32 bytes that keeps the plain model from adding its own
            x[k] = {a: 2 * v - y[k][a] for a, v in x[k].items()}
        return x
    a, b = run(0 if first else P["rows"]), run(P["form"])
    a["up"]["form"], a["parts"]["form"] = b["up"]["form"], b["parts"]["form"]
    a["up"]["echoes"] += first * 32 * (s.M - 1) + P["note"] - 32
    a["parts"]["echoes"] += first * 32 + (P["note"] - 32) * (s.M - 1)
    return dict(a, sent=sum(a["up"].values()), down=sum(a["parts"].values()), rounds=a["rounds"] + (2 + 4 * bool(leaves)) * first)


Large.batch = batch
SE, YE = load("moulin_large_costs.py", 'if __name__ == "__main__":'), load("exact_large_costs.py", 'if __name__ == "__main__":')
SET = ((25, 8, 17, 5, 3, (24, 24, 30, 255)), (34, 11, 23, 6, 3, (20, 20, 36, 270)), (50, 16, 34, 8, 4, (14, 14, 36, 288)), (64, 21, 43, 8, 4, (12, 12, 44, 264)), (100, 33, 67, 8, 4, (8, 8, 68, 272)))


def widths(name, nF, L, named):
    """More bits for rows and for the test. named: the list of the test names the system (rule D, or form first)."""
    return {"printed": (0, 0), "W": (L, add(nF, 2 * L - 1) if named else nF), "F": (0, add(nF, 2 * L - 1))}[name]


def use(name, M, f, w=8, note=32, named=False):
    _, nF, L, _ = counts(M, f)
    a, b = widths(name, nF, L, named)
    P.update(rows=a, form=b, first=name == "F", note=note, n_q=sums(rings(w, a)[0])[0], n_p=sums(rings(w, a)[0])[1])


def serac(name, M, f, T, w, l, size, **k):
    use(name, M, f, w, **k)
    e = Large(M, f, 2, w=w, lanes=l)
    x = SE["pick"](SE["rows"](e, T, size=size), 10.3)
    return (x["kB"], x["down"]) + SE["keygen"](e, SE["CODES"][M, f]) + (x["ahead"][0],)


def yedoma(name, M, f, T, w, l, size, **k):
    use(name, M, f, w, named=True, note=k.get("note", 32))
    x = YE["row"](M, f, T, 2, w=w, lanes=l, merged=k.get("merged", False))
    return x["up"], x["down"], x["ahead"]


print("1. Controls")
a, b = [serac("printed", *s) for s in SET], [yedoma("printed", *s) for s in SET]
check("the printed profile returns Serac's printed bytes: %s" % ["%.0f; %.0f" % x[:2] for x in a], [(round(x[0]), round(x[1])) for x in a] == [(117, 89), (126, 95), (107, 87), (99, 88), (88, 93)])
check("and Yedoma's: %s" % ["%.0f; %.0f" % x[:2] for x in b], [(round(x[0]), round(x[1])) for x in b] == [(237, 209), (261, 220), (203, 172), (178, 173), (140, 154)])


def lost(level, more, alpha):
    worst = 0
    for k in (320, 384, 480):
        pb, eps = exp(-9.05 * 843 / (3 * k * q / 2 ** 17) + 2 ** -17), 2 ** -41.5 + 2 ** -67.4 + 2 * 2 ** -68.7
        worst = max(worst, 2 ** 65 * 1.01 * (2 * alpha * 2 ** -81.5 + 2 ** -68.7 + alpha * eps ** 2 * (1 + pb / (2 - 2 * pb))) / log(2) + (level + more) / alpha)
    return worst


best = lambda level, more: min(lost(level, more, x) for x in range(64, 1025, 16))
check("with one cell and a dealer Serac loses %.3f and %.3f bit, the printed 0.31 and 0.38" % (best(128, 0), best(192, 0)), 0.30 < best(128, 0) <= 0.31 and 0.36 < best(192, 0) <= 0.38)
inv = lambda r, n, mod_p: add(log2(n) - r[0], -r[1] * LQ, *([-r[2] * LP] if mod_p else []))      # the sum of 1 / k over n binary rings, residues modulo q, and modulo p
link = lambda r, n_p, n_q=9: add(-n_q * LQ, log2(q + 1) + 43 - r[0], *([-n_p * LP] if n_p else []))
check("the static call and link of Yedoma are 2^%.3f and 2^%.3f, as on seeds" % (log2(14) + inv(rings(8, 0), 1, True), link(rings(8, 0), 20)), -249 < log2(14) + inv(rings(8, 0), 1, True) < -248.9 and -190 < link(rings(8, 0), 20) < -189.9)
use("W", 100, 33)
check("control: wider rings move the price of a batch among 100", Large(100, 33).batch(1e4, (), 1e6, 97)["down"] > 1.05 * plain(Large(100, 33), 1e4, (), 1e6, 97)["down"])


def shares(name, M, f, w, yed, falls):
    """For one call: the test, rows and levels, trees; for one link; for one batch; for one test after the message."""
    _, nF, L, _ = counts(M, f) if falls else (0, 0, 0, 0)
    a, b = widths(name, nF, L, yed) if falls else (0, 0)
    rows, form, base, k, sys_ = rings(w, a), rings(w, b), rings(w, 0), 1 if yed else 4, 0 if name == "F" else L      # Serac's key generation has four binary rings
    pairs = falls and (yed or name == "F")
    test, chain = 1 + (add(nF, 2 * L - 1) if pairs else nF) + inv(form, k, yed), max(log2(14) + sys_ + inv(rows, k, yed), log2(14) + inv(base, 1, True) if yed else -999)
    nq, np_ = sums(rows[0])
    return test, chain, sys_ + 1 - rows[0], sys_ + link(rows, np_ * yed, nq), add(sys_, log2(f + 2 if falls else 3)) + inv(rows, k, yed), log2(f + 2 if falls else 2) + inv(base, 1, yed), sys_ * (M <= 3 * f) - rows[0]      # a coin is a single wire


def engine(name, M, f, w, yed, falls=True):
    """The terms of the engine and of the tests after the message at 2^128 calls, 2^62 batches, each with a link, 2^67 attempts and 2^76 tests; calls; links."""
    test, chain, _, lk, each, late, _ = shares(name, M, f, w, yed, falls)
    return add(128 + max(test, chain), 62 + lk, 62 + each, 67 + late, log2(f + 1 if falls else 1) - 128, 76 - 256, -999 if yed else -128), 128 + max(test, chain), 62 + lk


x = [engine("W", 100, 33, 8, True)[0], engine("F", 100, 33, 8, True)[0], engine("printed", 100, 33, 8, True)[0]]
check("control: among 100 the wider rings and the form first keep the terms under 2^-120 (%.1f, %.1f), and the printed rings do not (%.1f)" % tuple(x), max(x[:2]) < -120 < x[2])
print("2. Bits. The guess; terms static, under the guess, under falls as printed, under W (calls, links) and with the form first (calls, links)")
KEY = log2(1 / 0.94)
for yed in (False, True):
    for M, f, T, w, *_ in SET:
        g, nF, L, _ = counts(M, f)
        s = engine("printed", M, f, w, yed, False)[0]
        own = "middle term under the guess %.2f" % (g - 123 + log2(1.07)) if yed else "loss %.4f, %.4f (static %.4f, %.4f); far end under the guess %.2f" % (*(best(x, log2(comb(M, f))) + KEY for x in (128, 192)), *(best(x, 0) + KEY for x in (128, 192)), g - 99)
        print("   %s %d: %.1f; %s; %.2f, %.2f, %.2f, %.2f (%.1f, %.1f), %.2f (%.1f, %.1f); rings of W %s with %s sums, of the test %s"
              % ("Yedoma" if yed else "Serac", M, g, own, s, s + g, engine("printed", M, f, w, yed)[0], *engine("W", M, f, w, yed), *engine("F", M, f, w, yed), rings(w, L), sums(rings(w, L)[0]), rings(w, add(nF, 2 * L - 1))))

print("3. kB sent; received per later signature on pair keys: printed | W | form first | the same with notes of 64 bytes")
for s, x in zip(SET, a):
    rows = [serac(n, *s) for n in ("W", "F")] + [serac("F", *s, note=64)]
    print("   Serac %d: %s | key generation %s | rounds of a batch of parts %d, %d" % (s[0], " | ".join("%.3f; %.3f" % y[:2] for y in [x] + rows), ", ".join("%.0f; %.0f" % y[2:4] for y in [x] + rows[:2]), x[4], rows[1][4]))
for s, x in zip(SET, b):
    M, f, T = s[:3]
    d, rows = f + (M - 2 * f + 1) // 2 - 1, [yedoma(n, *s) for n in ("W", "F")] + [yedoma("F", *s, note=64)]
    print("   Yedoma %d: %s | one batch for attempts and parts %s | rounds of a batch of attempts %d, %d | approval %.1f, Low and Release from all %.1f more, P = %.2f; on arcs P = %.2f, Top %.1f less; a fresh run %.0f; %.0f"
          % (M, " | ".join("%.3f; %.3f" % y[:2] for y in [x] + rows), ", ".join("%.0f; %.0f" % yedoma(n, *s, merged=True)[:2] for n in ("printed", "W", "F")), x[2], rows[1][2], 32 * (M - 1) / 1e3,
             (1 - (d + 1) / M) * (YE["wave"](1)[4] * 4416 + 3680) / 1e3, M / (M - f), M / (M - 2 * f), (1 - (d + 1) / M) * 768 * YE["wave"](1)[0] / 1e3, (64 + 1568 + 1600 * (M - 1)) / 1e3, (64 + 1568 + 1600) * (M - 1) / 1e3 - (M - 2) * 0.032))

hc, root, col, theta, c_d, DEL, n, NONE = QT["hc"], QT["root"], QT["col"], QT["theta"], QT["c_d"], -512.0, 100, -9999.0


def quantum(signer, M, f, w, Q, D, falls, name="F", long=True, named=False, priced=False, honest=None):
    """All oracle terms for one run of pair keys and one key, with 2^62 batches, each counted with a link, and 2^67 attempts. long: notes of 64 bytes."""
    yed = signer == "Yedoma"
    test, chain, tree, lk1, each, late, coin = shares(name, M, f, w, yed, falls)
    s, th, u, h = add(Q, n), theta(Q, D, n), (D + Q) / 2 - 128, honest or M
    v, nct, m = s / 2 - 128, log2(M * (M - 1)), log2(M)
    H = lambda e: hc(e, QT["W"], QT["NU"], Q, D, n)
    om = add(62 + m + (DEL if long else -256), NONE if name == "F" else 63 + coin)
    lk = root((s + om) / 2, add(H(test), H(chain), H(tree), n + 62 + m + DEL, add(n, s) + om))
    circ = add(76 - 256, 62 + each, 62.03 + lk1, 67 + late, -256)
    xl, el = (NONE, NONE) if yed else (1 + (D + Q - 256) / 2, n - 256)
    core = log2(1.07) - 123 if yed else add(col(Q, D, n), th + DEL, KEY + add(-216, -99))
    x0, e0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2), add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    kem, seeds = log2(h * (h - 1)) + (2 + 2 * u if priced else NONE), NONE if yed else m + 67 - 384
    if not falls:
        rest = add(lk, circ, log2(5) + th - 256, seeds + th, el, col(Q, D, n), add(log2(5) + n, 2 * nct) - 256, core)
        return root(x0, add(e0, kem, root(xl, add(rest, 1 + th - 256)) if named else root(add(2 + u, 1.5 + nct + v, xl), rest)))
    a = 2 + Q - 256 + 0.01
    xk, ek = (add(log2(c_d(D)) + kem / 2, 2 + (D + a) / 2), add(1 + kem, root(1 + (D + a) / 2, 2 + n - 256 + 0.01))) if named else (add(log2(c_d(D)) + kem / 2, 2 + u + (1 + nct) / 2), add(1 + kem, nct + th - 255, 2 * nct - 256))
    n1, n2 = add(nct, m), add(log2(comb(M, 3)), log2(comb(M, 2)), m)
    x2 = add(1.5 + u, 1 + u, v + n1 / 2, v + n2 / 2, (s + seeds) / 2, x0)
    e2 = add(2 + n - 256, s + add(n1, n2) - 256, 2 * add(n1, n2) - 256, s + seeds, e0, col(Q, D, n))
    return root(x0, add(e0, ek, root(add(xk, x2, xl), add(lk, e2, circ, el, core))))


up = lambda x: "void" if x > -1 else QT["up"](x)
x = quantum("Serac", 25, 8, 8, 128, 64, False), quantum("Yedoma", 25, 8, 8, 128, 64, False)
check("control: the static terms among 25 at 256 bits are 2^%s and 2^%s, within a bit of the 2^-54.1 and 2^-54.8 on seeds" % tuple(map(up, x)), abs(x[0] + 54.1) < 1 and abs(x[1] + 54.8) < 1)
print("4. Quantum queries, Q = 2^128: static as printed, with long notes, and with the form first too | the guess on the last | falls as printed | falls with the form first: short, long, named, priced | under W, long")
for D in (64, 40):
    for signer in ("Serac", "Yedoma"):
        for M, f, T, w, *_ in SET:
            z = lambda *a, **k: quantum(signer, M, f, w, 128, D, *a, **k)
            guess = add(*[log2(comb(M, j)) + z(False, honest=M - j) for j in range(f + 1)])
            print("   D 2^%d, %s %d: %s %s %s | %s | %s | %s %s %s %s | %s" % (D, signer, M, *map(up, (z(False, "printed", False), z(False, "printed"), z(False), guess, z(True, "printed", False), z(True, "F", False), z(True), z(True, named=True), z(True, priced=True), z(True, "W")))))
print("   the search among the 2^%.1f challenges of ML-DSA-65, at D = 2^64 and 2^40: D Q over their number %.1f, %.1f; with the factor 4 of the priced column %.1f, %.1f" % (log2(comb(256, 49)) + 49, *(k + 128 + D - log2(comb(256, 49)) - 49 for k in (0, 2) for D in (64, 40))))
print("5. Yedoma with a PRF: the middle term and the pair keys, counted twice and priced as searches, times the number of cells:", ", ".join("%d: %.1f, %.1f" % (M, log2(comb(M, f) * 1.07) - 123, log2(comb(M, f) * (M - f) * (M - f - 1) * 2.07) - 128) for M, f, *_ in SET))
sys.exit(1 if bad else 0)
