"""Carriers on cores with a PRF, against quantum queries (section 2 of proofs/resets-lift-seeds-options.md).

Run: python3 resets-lift-seeds-carriers.py
Letters and formulas are those of resets-lift-seeds-terms.py, which lies beside this file. All terms are base-2 logarithms.
"""
from math import comb, log2
from pathlib import Path

T = {"__name__": "terms"}
exec((Path(__file__).resolve().parent / "resets-lift-seeds-terms.py").read_text().split("\ncontrols()\n")[0], T)
add, root, col, up, Setting, CALL, TREE, STEP8, THETA, NONE, DEL = (T[k] for k in "add root col up Setting CALL TREE STEP8 THETA NONE DEL".split())

OMEGA = -4604.0


def carriers(s, prf, parts, tag=NONE, b0=NONE, xw=NONE, ew=NONE, factor=0.0, keys=0, drop_root=False, extra=NONE):
    """The bound of Theorem 23 with the last advantage put to zero. With tag, b0, xw and ew left out and
    factor = log2(theta) it is the quantum bound of Theorem 11 (b)."""
    N, f = s.N, s.f
    lam = log2(sum(comb(N, j) for j in range(f + 1)))
    half = 0 if drop_root else lam / 2
    k = s.keys(N, 0, prf)
    bullet = add(s.circ(), tag, s.n - 1000)
    eu = add(k, bullet, s.n - 256, extra)
    local = log2(comb(N + 1, 2)) + add(k, s.circ(), s.n + s.ns + DEL)
    y = root(add(1 + s.u, xw) + half, lam + add(eu, ew))
    inner = add(lam + add(bullet, s.n - 256), keys + factor + add(lam + b0, y))
    return add(local, lam + add(s.luck(parts), k), root(1 + s.u + half, inner))


def prf_terms(s, honest, cores, keys=0):
    """Count of PRF terms times the priced advantage: kappa, kappa', pair keys, seeds; layer and own keys on cores."""
    t = [log2(honest), s.R + log2(honest), s.R + log2(honest * (honest - 1)), s.R + (1 if cores else 0)]
    if cores:
        t += [keys + log2(comb(honest, 2)), keys + log2(honest)]
    return add(*t) + s.adv


def nunatak(s, qa=67, pairs=67, keys=0, plain=False, unseen=False):
    parts, tag = [CALL["cores"], TREE], 76 + STEP8
    b0 = qa - 299 if plain else add(1 + qa + (s.s + OMEGA) / 2, qa - 299, col(s.Q, s.D, add(s.n, 0)))
    xw = NONE if plain else 1 + (s.D + s.Q + pairs + OMEGA) / 2
    ew = NONE if plain else 1 + s.n + pairs + OMEGA
    c1 = carriers(s, prf_terms(s, s.N, True, keys), parts, tag, b0, xw, ew, keys=keys, extra=s.luck(parts) if unseen else NONE)
    guess = add(*[log2(comb(s.N, j)) + add(s.luck(parts), s.static(s.N - j, a=0, e=add(tag, keys + b0), prf=prf_terms(s, s.N - j, True, keys)))
                  for j in range(s.f + 1)])
    return c1, guess, xw


def carriers_controls():
    print("controls for Theorem 23")
    rows = ((3, 1), (5, 2), (17, 8), (25, 12), (25, 8))
    y = lambda N, f, **k: carriers(Setting(N, f, 64), NONE, [CALL["Yedoma"], TREE], factor=THETA, **k)
    got = [up(y(N, f)) for N, f in rows]
    print("  Theorem 11 (b) as printed: -52.7 -50.8 -38.8 -30.8 -34.0; here", *got)
    assert got == ["-52.7", "-50.8", "-38.8", "-30.8", "-34.0"]
    bad = [up(y(N, f, drop_root=True)) for N, f in rows]
    print("  control, no root of the count of cells on the seals:", *bad, "differs:", bad != got)
    assert bad != got
    one = lambda s, w: add((s + w) / 2, s + w + log2(1.5))
    worst = max(add(one(s, OMEGA), one(s, -6144)) - (1 + (s + OMEGA) / 2) for s in (64, 128, 256, 1024))
    print("  both writes with their stops against 2 sqrt(s omega), s up to 2^1024: log2 of the ratio %.2f" % worst)
    assert worst < 0
    over = add(one(4606, OMEGA), one(4606, -6144)) - (1 + (4606 + OMEGA) / 2)
    print("  control, s = 2^4606: %.2f, above 0:" % over, over > 0)
    assert over > 0
    mass = add(-4605 + log2(1 + 2.0**-395), -6144)
    print("  mean mass of an early point: 2^%.2f, under omega:" % mass, mass < OMEGA)
    assert mass < OMEGA


def pairs_toy():
    """Points w_i = psi_i - c_i t modulo 257 for two pairs, four challenges. Pair 1 closes and shows psi_1 and c_1.
    The best chance to name the point of pair 2, exactly: with a draw of its own, and with one draw for both."""
    m, t, cs = 257, 19, range(1, 5)
    own = max(sum(1 for p2 in range(m) for c2 in cs if (p2 - c2 * t) % m == w) for w in range(m)) / (m * len(cs))
    shared = max(sum(1 for c2 in cs if (5 - c2 * t) % m == w) for w in range(m)) / len(cs)
    print("early points, toy: named with chance %.4f (bound 1/257); control, one draw for all pairs: %.2f" % (own, shared))
    assert abs(own - 1 / m) < 1e-12 and shared > 50 / m


def table_carriers():
    print("Table: Theorem 23, Q = 2^128, one set-up, one key, named inputs; Theorem 23, the guess with a PRF; advantages zero | priced at 4u^2")
    for N, f in ((3, 1), (5, 2), (9, 4), (17, 8), (25, 12), (25, 8)):
        for D in (40, 64):
            a, b = nunatak(Setting(N, f, D)), nunatak(Setting(N, f, D, priced=True))
            pl = nunatak(Setting(N, f, D), plain=True)
            j = nunatak(Setting(N, f, D, named=False))
            print("  %d of %d D %d: %s %s | %s %s | other form %s | joint input %s %s" % (f, N, D, up(a[0]), up(a[1]), up(b[0]), up(b[1]), up(pl[0]), up(j[0]), up(j[1])))
    s = Setting(25, 12, 64)
    print("  early writes at 2^67 and 2^100 pairs: x_w 2^%.1f 2^%.1f" % tuple(nunatak(s, pairs=k)[2] for k in (67, 100)), "e_w 2^%.0f 2^%.0f" % tuple(1 + s.n + k + OMEGA for k in (67, 100)))
    for D in (40, 64):
        k = next(k for k in range(90) if nunatak(Setting(17, 8, D), keys=k)[0] > D + 128 - 225)
        kp = next(k for k in range(90) if nunatak(Setting(17, 8, D, priced=True), keys=k)[0] > D + 128 - 225)
        r = next(r for r in range(90) if nunatak(Setting(17, 8, D, R=r, priced=True))[0] > D + 128 - 225)
        print("  8 of 17, D %d: passes the search among challenges from 2^%d keys (2^%d priced), and priced from 2^%d set-ups" % (D, k, kp, r))


def with_parts():
    """Theorem 25 (b): the form with the hash left alone pays luck once more if its batches have parts."""
    rows = ((3, 1), (5, 2), (9, 4), (17, 8), (25, 12), (25, 8))
    print("  the other form with unseen parts in batches, D 64:", *[up(nunatak(Setting(N, f, 64), plain=True, unseen=True)[0]) for N, f in rows])
    print("  control, with no parts it is the row above:", *[up(nunatak(Setting(N, f, 64), plain=True)[0]) for N, f in rows])
    print("  8 of 17 with parts passes the search among challenges from 2^%d keys" % next(k for k in range(90) if nunatak(Setting(17, 8, 64), keys=k, plain=True, unseen=True)[0] > -33))


def lasting_keys_as_oracle():
    """The remark after Theorem 23: F under kappa and kappa' read as an oracle, luck outside the cells."""
    out = []
    for N, f in ((5, 2), (17, 8), (25, 12), (25, 8)):
        s = Setting(N, f, 64)
        s.falls()
        parts, tag = [CALL["cores"], TREE], 76 + STEP8
        lam = log2(sum(comb(N, j) for j in range(f + 1)))
        k = s.keys(N, 1)
        bullet = add(s.circ(), tag)
        y = root(1 + s.u + lam / 2, lam + add(k, bullet, s.n - 256))
        out.append(up(add(root(s.xc, add(s.ec, s.col, s.luck(parts, s.nr))), log2(comb(N + 1, 2)) + add(k, s.circ()), lam + k,
                          root(1 + s.u + lam / 2, add(lam + add(bullet, s.n - 256), y)))))
    print("  with F under the lasting keys as an oracle, D 64, 2 of 5, 8 of 17, 12 of 25, 8 of 25:", *out)


carriers_controls()
pairs_toy()
table_carriers()
with_parts()
lasting_keys_as_oracle()
