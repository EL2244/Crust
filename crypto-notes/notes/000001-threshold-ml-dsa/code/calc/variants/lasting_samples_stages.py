#!/usr/bin/env python3
"""Plays on the stages of the proof of a score (proofs/glaze-lasting-samples.md, sections 6 and 9), at the sizes of Tables 1 and 5, on row 142.
Run: python3 lasting_samples_stages.py   (from code/calc/variants; needs numpy, scipy, mpmath and sympy; under a minute)

Real: the relation, the test of shortness, the check of polynomials, samples with their noise and cut, and the two hashes that give the matrix G and the weights from the statement and the samples.
Ideal: tags are dealt on the values that the samples hold, and the own secret gives each place one uniform mask. One verifier takes one proof, with no session around it.
"""
import hashlib

from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

from _lasting_samples_relation import *

CELL, CUT, NOISE = 2 ** 132 - 10239, 117, 2 ** 19.9
LEAF, FIRST, ROW = ("a", "kappa", "bits", "E", "mu"), ("y", "e", "g"), next(r for r in ALL if r.no == 142)
failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text, flush=True)
    failed.extend([] if ok else [text])


def digest(*x): return hashlib.shake_256(repr(x).encode()).digest(64)
def stream(seed): return np.random.default_rng(list(seed[:32]))
def flat(w, names): return [int(v) % P for n in names for v in w[n]]


def samples(values, at, rng, block=0):
    """One sample for each value, on the places of this block from at on."""
    mask = lambda x: int.from_bytes(digest("mask", block, x), "little") % (P * CELL)
    return [(mask(at + i) + CELL * v + round(NOISE * rng.standard_normal())) % (P * CELL) >> CUT for i, v in enumerate(values)]


def apart(a, b): return centred([(((x - y) << CUT) + CELL // 2) // CELL for x, y in zip(a, b)])  # what two samples on one place show


def statement(st): return digest("statement", st["c"].tolist(), st["o"], st["l"])


def matrix(name, leaf, first, drop):
    held = first[ROWS_G:] if "y before G" in drop else first
    return np.rint(S_G * stream(digest("G", name, leaf, held)).standard_normal((ROWS_G, 391))).astype(np.int64)


def weights(name, pub, drop):
    z = [] if "z before the weights" in drop else [int(t) for t in pub["z"]]
    return stream(digest("pd", name, pub["leaf"], pub["first"], z, pub["later"])).integers(0, P, (400, 5)).astype(object)


def start(st, rng, drop=(), leaf=None, block=0, **set_):
    """The leaf and the trials. It gives the witness and the listed fields."""
    pub = {}

    def trial(y, w):
        pub.setdefault("leaf", leaf or samples(flat(w, LEAF), 0, rng))
        pub["first"] = samples(flat(dict(w, y=y), FIRST), 400, rng, block)
        return matrix(statement(st), pub["leaf"], pub["first"], drop)
    w, x = witness(st, rng, matrix=trial, **set_)
    pub.update(z=st["z"], later=samples(flat(w, sorted(set(w) - set(LEAF + FIRST))), 466, rng, block))
    return w, x, pub


def passes(w, st, pub, rng, drop=()):
    """The verifier forms G and the weights from the listed fields, and the prover forms its coefficients on the same values. So the check fails just if the weighted sum of the constraints is not zero."""
    name, draw = statement(st), lambda *s: rng.integers(0, P, s + (5,)).astype(object)
    seen = dict(st, G=matrix(name, pub["leaf"], pub["first"], drop), z=list(pub["z"]))
    chi = weights(name, pub, drop)
    tags, digit, mm, mu = {n: draw(len(v)) for n, v in w.items()}, draw(), draw(3), draw(3)
    u = prove(w, tags, seen, chi, mm, mu)
    keys = {n: (tags[n] + kmul(embed(w[n]), digit)) % P for n in w}
    return bool(in_width(pub["z"]) and short(pub["z"]) and (solve(keys, digit, seen, chi, (mm + kmul(mu, digit)) % P, u[1:]) == u[0]).all())


def far(seed, drop):
    """A radius 10,000 units past its shell. The distance to the upper end is negative, and a long root modulo P makes it a square."""
    rng = np.random.default_rng(seed)
    st = scene(ROW, rng)
    st["j"][0], r = (12 - st["shift"][0]) % 32, HI[12] + 10000
    rest = next(t for t in range(256) if late.residue(HI[12] - r - t))
    w, x, pub = start(st, rng, drop, r=r, last=([late.root(HI[12] - r - rest)], rest), cheat=True)
    moved = (ROW.derived[0] * x["n1"] * (r - HI[12]) + ROW.m1 * (r * r - HI[12] ** 2)) * UNIT
    return st, w, pub, rng, moved


def late_masks(seed, drop):
    """The cheater reads G, draws a short z, and then commits to the y that fits."""
    st, w, pub, rng, moved = far(seed, drop)
    z = np.array([int(t) for t in np.rint(SIGMA * rng.standard_normal(ROWS_G))], object)
    w["y"] = list((z - w["e"][0] * (st["G"].astype(object) @ np.array(w["a"] + w["kappa"] + w["g"], object))) % P)
    pub.update(z=list(z), first=samples(flat(w, ["y"]), 400, rng) + pub["first"][ROWS_G:])
    return passes(w, st, pub, rng, drop), moved


def short_solution(A, b):
    """Short integers z with A z = b modulo P, for five equations, by lattice reduction on 14 unknowns."""
    m = [[int(v) % P for v in row[:14]] + [int(t) % P] for row, t in zip(A, b)]
    for i in range(5):
        m[i] = [v * pow(m[i][i], -1, P) % P for v in m[i]]
        m = [row if k == i else [(u - row[i] * v) % P for u, v in zip(row, m[i])] for k, row in enumerate(m)]
    unit = lambda k, n, t=1: [t * (k == i) for i in range(n)]
    rows = [unit(k, 5, P) + [0] * 10 for k in range(5)] + [[-m[i][5 + k] % P for i in range(5)] + unit(k, 9) + [0] for k in range(9)] + [[m[i][14] for i in range(5)] + [0] * 9 + [2 ** 16]]
    out = DomainMatrix([[ZZ(v) for v in row] for row in rows], (15, 15), ZZ).lll().to_list()
    best = next(row for row in out if abs(int(row[14])) == 2 ** 16)
    return [int(v) * (1 if int(best[14]) > 0 else -1) for v in best[:14]]


def late_response(seed, drop):
    """The cheater commits to a short y, reads the weights, and then sends a short z that cancels the 59 false equations in the weighted sum."""
    st, w, pub, rng, moved = far(seed, drop)
    pub["z"] = st["z"] = [0] * ROWS_G
    chi, values = weights(statement(st), pub, drop), {n: embed(v) for n, v in w.items()}
    top = weigh(values, embed(1), st, chi, ())
    count = sum(len(t.v.reshape(-1, 5)) for t in constraints({n: Term(v) for n, v in values.items()}, st))
    pub["z"] = short_solution(chi[count - ROWS_G:count].T, top) + [0] * (ROWS_G - 14)
    return passes(w, st, pub, rng, drop), moved


def proofs(seed, count, one_block=True):
    """An honest party proves on one leaf several times, each time on new bytes."""
    rng = np.random.default_rng(seed)
    st = scene(ROW, rng)
    w, _, pub = start(st, rng)
    out = [(w, pub, st["G"])]
    for i in range(1, count):
        w, _, pub = start(st, rng, leaf=out[0][1]["leaf"], block=0 if one_block else i, r=out[0][0]["r"][0], E=out[0][0]["E"], mu=out[0][0]["mu"], o=st["o"])
        out.append((w, pub, st["G"]))
    assert all(passes(w, st, pub, rng) for w, pub, _ in out[:2])
    return out


def shown(out):
    """Two kept trials: the samples of the first stage show the differences of all 66 values."""
    (a, p, _), (b, q, _) = out[:2]
    return apart(p["first"], q["first"]) == centred([x - y for x, y in zip(flat(a, FIRST), flat(b, FIRST))])


def solved(out):
    """Differences of the masks y turn each further z into 59 equations on the 391 entries of a, kappa and the roots. The adversary reads listed fields only, and tries both values of the first sign."""
    truth, (_, p, G) = np.array(centred(out[0][0]["a"] + out[0][0]["kappa"] + out[0][0]["g"]), float), out[0]
    for e in (1, -1):
        A, b = [], []
        for _, q, H in out[1:]:
            d = apart(q["first"], p["first"])
            A.append((e + d[ROWS_G]) * H - e * G)
            b += [int(s) - int(t) - y for s, t, y in zip(q["z"], p["z"], d)]
        x = np.rint(np.linalg.lstsq(np.concatenate(A).astype(float), np.array(b, float), rcond=None)[0])
        if (x == truth).all():
            return True
    return False


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    good = True
    for drop in ((), ("y before G",), ("z before the weights",)):
        st = scene(ROW, rng)
        w, _, pub = start(st, rng, drop)
        good = good and passes(w, st, pub, rng, drop)
    check(good, "honest proofs pass under all rules and with each rule dropped")
    st, w, pub, rng, _ = far(1, ())
    check(not passes(w, st, pub, rng) and not short(pub["z"]), "a radius 10,000 units past its shell, with its true z: refused, as z is long")
    for rule, play in (("y before G", late_masks), ("z before the weights", late_response)):
        got = [(play(seed, ())[0], *play(seed, (rule,))) for seed in (1, 2, 3)]
        check(not any(x[0] for x in got) and all(x[1] for x in got), "%s: the same radius passes in %d of 3 with the rule dropped and in %d under it; the score moves by %s nat from the end of the shell, where the slack is %.4f"
              % (rule, sum(x[1] for x in got), sum(x[0] for x in got), ", ".join("%.2f" % abs(x[2]) for x in got), ROW.slack * UNIT))
    eight = proofs(4, 8)
    check(shown(eight) and not shown(proofs(4, 2, False)), "two kept trials on one block show the differences of their 66 values; control, on two blocks they do not")
    check(solved(eight) and not solved(eight[:7]), "eight proofs on one leaf give the direction, kappa and the roots from 413 equations; control, seven give 354 equations for 391 entries, and least squares miss")
    sys.exit(1 if failed else 0)
