"""The constants of acyclic Graupel, and those that the proofs of Graupel's other forms read from the table.

Run: python3 acyclic_numbers.py (needs mpmath)
Counts come from _acyclic_keys.txt, and the tails of the keys from acyclic_order.out. Control: the counts of the base give the
figures that its files print, and three planted changes fail.
"""
import contextlib
import io
import os
import re

from mpmath import binomial, exp, log, mp, mpf, pi, sqrt

mp.prec = 600
two, P, N1, N2 = mpf(2), 769, 61440, 15360
QS, QB, ALPHA = two**60, two**64, 4096
lg = lambda x: float(log(x, 2))
sm = lambda s: 2 * sum(exp(-2 * pi**2 * s**2 * j * j) for j in range(1, 8))


here = os.path.dirname(os.path.abspath(__file__))
PRIMES = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241, 230039041, 378470401, 378273281, 1001566721, 268477441, 269660161,
          1002355201, 95208961, 94026241, 1000975361, 536166401, 537349121, 266506241, 19909121, 20697601, 21091841, 16360961, 21880321,
          14784001, 24640001, 24837121, 13009921, 47308801, 935925761, 931392001, 939079681, 939671041, 929420801]
cut = lambda at: sum((1 - mpf(PRIMES[i]) / 2**(PRIMES[i] - 1).bit_length())**256 for i in at)
small_cut = N2 * (4 * cut(range(6)) + 20 * cut([*range(6), 29, 30]))


def counts():
    """Keys in the large ring, rows in it under these keys and under ok, seed rows, and streams of halves in it."""
    c = dict(keys=0, large=0, to_ok=0, seeds=0, streams=0, cut=small_cut)
    for w in (line.split() for line in open(os.path.join(here, "_acyclic_keys.txt"))):
        f = dict(x.split("=") for x in w if "=" in x)
        if w[:1] == ["primes"]:
            assert list(map(int, w[1:])) == PRIMES; c["primes"] = 1
        elif w[:1] == ["secret"]:
            c["keys"] += w[2] == "large"
        elif w[:1] == ["switch"]:
            n = len(f["digits"].split(","))
            c["to_ok" if f["to"] == "ok" else "large"] += n
            c["streams"] += n * (int(f["lvl"]) + len(f["sp"].split(",")))
            c["cut"] += n * N1 * cut([*range(int(f["lvl"])), *map(int, f["sp"].split(","))])
        elif w[:1] == ["row"] and f.get("under", "ok") != "ok":
            c["large"] += 1
            c["seeds"] += w[1] == "seed"
            c["streams"] += int(f["lvl"])
            c["cut"] += N1 * cut(range(int(f["lvl"])))
    assert c.pop("primes", 0), "no primes line"
    return c


SHAPES = [(6, 6, 2), (25, 29, 5), (3, 9, 4), (2, 18, 5), (3, 27, 5), (3, 29, 0), (5, 8, 0), (1, 6, 0)]
BASE = dict(keys=1, large=42, to_ok=6, seeds=3, streams=sum(n * (l + s) for n, l, s in SHAPES), tails=4 * two**-133,
            cut=small_cut + N1 * sum(n * cut([*range(l), *range(29, 29 + s)]) for n, l, s in SHAPES))
coset = 9 * exp(-2 * pi**2 * (mpf("284.3") / mpf("62.75"))**2)
joint = 1 / sqrt(1 / mpf("3.2")**2 + 1 / (mpf("4.53")**2 - mpf("3.2")**2))
split = lambda values: ((1 + sm(joint)) / (1 - sm(joint)))**values - 1
w = [1, 6]
while len(w) < 19:
    w.append(7 * w[-1] - w[-2])


def width_cost(last, k, sigma):
    """The logarithm of the largest ratio of masses between a chain and a draw at the width that it stands for."""
    ws = w + [last]
    s, reach = mpf("13.2") * sqrt(sum(mpf(x)**2 for x in ws)) / two**k, 155 * mpf(sum(ws)) / two**k + 1
    return max(reach**2 * (1 / sigma**2 - 1 / s**2) / 2, 0) + abs(log(sigma / s))


lock = sum(binomial(960, k) for k in range(730, 961)) / two**960


def terms(c):
    columns = 2 * c["seeds"] // 3
    values = (c["large"] + c["to_ok"]) * N1 + 24 * N2
    rows = (values - c["seeds"] * N1) * width_cost(6103532831424678, 54, mpf("4.53"))
    dealer = rows + c["seeds"] * N1 * width_cost(5982116710048146, 48, mpf("284.3")) + 128 * width_cost(5369639298353418, 55, mpf(2))
    return dict(
        columns=columns, samples=4 * c["to_ok"] + 24, seed=c["seeds"] * N2 * coset / 2, split=split(c["large"] * N1), whole=split(values),
        zero=60 * columns * mpf(P)**-768, uses=two**75 / columns / QB, draws=values + 128, widths=dealer,
        dealer=dealer + (values + 128) * two**-99 + two**-38, cut=c["cut"], load=c["streams"] + 184,
        factor=(1 + split(values)) * ((1 + sm(mpf("4.53"))) / (1 - sm(mpf("4.53"))))**(c["seeds"] * N1) - 1,
        unseen=c["cut"] + two**-242, bad=c["tails"] + (c["large"] + c["to_ok"] + 24) * two**-1000 + 5 * lock + c["cut"] + two**-242)


def check(name, value, bound):
    print(f"  {name}: 2^{lg(value):.3f} < 2^{lg(bound):.3f}")
    assert value < bound, name


def inside(z, f1, order=ALPHA): return (exp(two**mpf(f1)) * z)**(1 - mpf(1) / order)
def core(y, tail="-136.7", f3="0.115"): return (1 + two**-178) * (two**mpf(f3) * y**(mpf(449) / 450) + two**mpf(tail))


def bounds(e, q=two**128):
    """The bound of each dealt form with all advantages at zero, for a chance e of bad keys."""
    col, c0 = q * q * two**-511, two**mpf("-250.9")
    small, y = q * two**-316 + q * q * two**-513 + two**mpf("-256.9"), two**-199
    main = e + col + c0 + inside(q * two**-256 + small + core(y), "-5.42")
    ap = q * (two**-256 + two**-384)
    tokens = e + col + c0 + inside(QS * two**-192 + small + core(y), "-5.42")
    more = q * (two**-256 + two**-383) + q * q * two**-513 + two**mpf("-247.3") + 2 * 128**2 * two**-256
    z = q * two**-256 + small + 16 * QS * two**-256 + QS * q * two**-380 + two**-330 + core(y + 16 * QS * two**-256 + two**-333)
    flat = q * two**-318 + q * q * two**-513 + two**mpf("-256.9") + inside(core(y, "-139.5", "0.072"), "-4.79")
    return {
        "main form, strong form, copies": main,
        "tokens": tokens, "tokens by turns": tokens + ap, "form 0 by turns": main + ap,
        "disputes": e + col + c0 + more + inside(z, "-5.40"),
        "falls": main + q * (2 * two**-256 + two**-315) + two**-376,
        "robust": e + two**mpf("-129.4") + col + q * two**-329 + inside(q * two**-319 + two**mpf("-256.9") + core(y), "-4.99", 2048),
        "seeded": e + col + q * two**mpf("-265.9") + inside(q * two**mpf("-319.9") + two**mpf("-256.9") + core(y), "-24.3"),
        "both shared keys": e + col + two**mpf("-255.9") + inside(flat, "-8.9")}


def slack(t):
    """Each constant that holds a small term of the table."""
    check("ln F1, main form and turns", two**mpf("-5.429") + t["whole"], two**mpf("-5.42"))
    check("ln F1, disputes", two**mpf("-5.42") + two**mpf("-12.5"), two**mpf("-5.40"))
    check("ln F1, falls", two**mpf("-6.2") + t["whole"], two**mpf("-5.42"))
    check("ln F1, both shared keys", two**mpf("-8.92") + t["whole"], two**mpf("-8.9"))
    j = (mpf(10876)**2 * (5 / mpf(7884)**2 + 6 / mpf(1314)**2) + (mpf(4353)**2 + 4262**2) / 637**2) / mpf(4398046504961)**2
    check("ln F1, robust form", 1024 * j * QS + t["whole"], two**mpf("-4.99"))
    masks = 127 * (256 * 1280 + 422) * two**61 * (two**-99 + 2048 * (two**-53 / mpf("3.7754"))**2) * (1 + mpf(1) / 4094)
    check("the same with its sampler", masks + 4095 * j / 2 * QS + t["whole"], two**mpf("-3.99"))
    check("the seed, in Game 5 of the robust form", t["seed"], two**-562)
    check("constants in Z", two**-257 + two**-306 + 2 * two**-649 + two**mpf("-376.9") + t["seed"] + t["zero"], two**mpf("-256.9"))
    check("calls of blocks and of 128 loads", 3073 * QB + 128 * t["load"], two**mpf("75.6"))


c = counts()
tails = re.search(r"the list's bounds: .* rows 2\^(-[\d.]+)", open(os.path.join(here, "acyclic_order.out")).read())
c["tails"] = two**(mpf(tails[1]) + mpf("0.005"))
base, chain = terms(BASE), terms(c)
print("control, one cycle")
assert (base["columns"], base["samples"], base["uses"]) == (2, 48, 1024) and base["load"] < 1400
for name, bound in (("seed", "-566"), ("split", "-122"), ("whole", "-121"), ("draws", "21.7"), ("widths", "-25.2"), ("dealer", "-25"), ("cut", "-234"), ("bad", "-130.9")):
    check(name, base[name], two**mpf(bound))
slack(base)
old = bounds(two**mpf("-130.9"))
printed = {"main form, strong form, copies": -127.7, "tokens": -130.3, "tokens by turns": -127.7, "form 0 by turns": -126.8, "disputes": -126.8, "falls": -126.3,
           "robust": -128.9, "both shared keys": -130.8}
assert all(v - 0.1 < lg(old[k]) < v + 0.05 for k, v in printed.items()), {k: lg(old[k]) for k in printed}

print(f"chain: {c['keys']} keys, {c['large']} rows under them, {c['to_ok']} large rows under ok, {c['seeds']} seed rows")
print(f"  {chain['columns']} columns, each secret used {int(chain['uses'])} times in a block; {chain['load']} calls for Load at most")
s = chain["samples"]
print(f"  samples under ok: {s}; disputes at N = 25: {s + 82 * 25}; robust form {s - 24}; seeded form {s - 21}")
print(f"  coefficients of errors: {int(chain['draws']) - 128}; joint width of the split {float(joint):.4f}; a lock secret over its norm 2^{lg(lock):.1f}")
for name, bound in (("factor", "-119.9"), ("zero", "-7351"), ("draws", "24.2"), ("dealer", "-22.9"), ("cut", "-231"), ("unseen", "-231"), ("bad", "-130.9")):
    check(name, chain[name], two**mpf(bound))
chain["whole"] = chain["factor"]
slack(chain)
print("all advantages at zero, 2^128 queries: bad keys at 2^-130.9; a dealer that tests")
new = bounds(chain["unseen"])
for k in old:
    print(f"  {k}: 2^{lg(old[k]):.2f}; 2^{lg(new[k]):.2f}")
print(f"  robust form on its engine, with 2^-128 + 2^-139 more: 2^{lg(old['robust'] + two**-128 + two**-139):.4f}")
print("bits lost if each ring-LWE term of the chain is 2^-128; 2^-192")
for name, f1, order in (("main form, turns, falls, copies", "-5.42", ALPHA), ("disputes", "-5.40", ALPHA), ("robust", "-4.99", 2048), ("seeded, static", "-24.3", ALPHA)):
    print(f"  {name}: " + "; ".join(f"{a + lg(inside(c['keys'] * two**-a, f1, order)):.2f}" for a in (128, 192)))
assert abs(128 + lg(inside(two**-128, "-5.42")) - 0.06) < 0.03


def fails(name, f):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            f()
    except AssertionError:
        print("control fails as it must:", name)
    else:
        raise SystemExit("control passed: " + name)


fails("96 seed rows, in Game 5 of the robust form", lambda: slack(terms({**c, "seeds": 96})))
fails("a Load for each block", lambda: slack({**chain, "load": chain["load"] * QB}))
fails("errors split at width 4.4", lambda: slack({**chain, "whole": ((1 + sm(1 / sqrt(1 / mpf("4.4")**2 + 1 / (mpf("4.53")**2 - mpf("4.4")**2)))) ** chain["draws"]) - 1}))
