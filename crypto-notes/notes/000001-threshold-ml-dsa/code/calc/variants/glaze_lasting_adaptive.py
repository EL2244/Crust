#!/usr/bin/env python3
"""Terms, margins and constants of proofs/glaze-lasting-adaptive.md: Glaze on a lasting engine key under adaptive corruption.
Run: python3 glaze_lasting_adaptive.py   (from code/calc/variants; standard library only; about a minute)

The static bound is the entry glaze-lasting-pool of ../margins/_data/further.json. Theorems 1 and 2 change its items, and the programs
of ../margins put the stored prices into them. No lattice instance is priced here. Logarithms are base 2.
The exponent for a store is read at 2^-13.2 (rank 32) and 2^-13.1 (rank 35). Margins are rounded down and errors up.
Rs is log2 of the starts of set-ups of a party, and ns log2 of the set-ups that leave a store.
Controls: with no change the entry returns the printed static margins, the items of Theorem 2 under the guess return Theorem 1,
a planted change moves a margin, and moved inputs fail the checks of the lower bound.
"""
import copy
import importlib
import os
import sys
from math import comb, e, erfc, exp, floor, log, log2, pi, sqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")
ls = importlib.import_module("_lasting_setup")
DATA = os.path.join(HERE, "..", "margins", "_data")
FILES = [os.path.join(DATA, f) for f in ("yardstick.json", "hidden.json", "rime-gyre.json", "short-keys.json", "aggregates-seeds.json", "explored.json", "further.json")]
instances, designs = margins.load(FILES)
pricers = {name: margins.Pricer(instances, designs, x) for name, x in margins.models().items()}
failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


def entry(T, N, h, w2):
    """The cell of a class. Keys come from key generation unless dealt = 1 is passed."""
    d = copy.deepcopy(next(d for d in designs if d["id"] == "glaze-lasting-pool" and
                           all(d["setting"][k] == v for k, v in dict(T=T, N=N, h=h, w2=w2).items())))
    d["let"]["dl"] = "dealt"
    d["let"]["io"] = "-13.1 if rk else -13.2"
    return d


ROWS = {142: entry(17, 25, 4, 0.45), 141: entry(17, 25, 3, 0.45), 147: entry(13, 19, 3, 0.45), 211: entry(7, 10, 0, 1.475), 149: entry(17, 25, 4, 0.663)}
size = lambda d: (d["setting"]["T"], d["setting"]["N"])


def guess(d, j, f0=0):
    T, N = size(d)
    return log2(comb(N - f0, j - f0) / comb(T - 1 - f0, j - f0))


lsum = lambda *xs: margins.lsum(list(xs))
up = lambda v: "%.1f" % (-floor(-v * 10 + 1e-9) / 10)


def under_guess(d):
    """Theorem 1: every item of the static bound takes the guess gm. Honest calls count all N parties."""
    d = copy.deepcopy(d)
    d["counts"].update(gm=0, N0=size(d)[1])
    d["let"]["own"] = "log2(N/m) + " + d["let"]["own"]
    for t in d["terms"] + d["fixed_work"]:
        t["loss"] = dict(t.get("loss") or {}, guess="gm")
    for x in d["hash"] + d["stat"]:
        x["under"] = dict(x.get("under") or {}, guess="gm")
    return d


def one(items, text):
    hits = [x for x in items if x["log2"] == text]
    assert len(hits) == 1, text
    return hits[0]


def local_first(d):
    """Theorem 2, late form with merged blocks."""
    d = under_guess(d)
    H, S = d["hash"], d["stat"]
    for text in ("-999 if fall else (Qh + log2(chk))", "2*Qh - la*lq if late else -999", "-999 if fall else (Qh - 214.5 if late else -999)",
                 "-999 if fall else (1 + 2*Qh - 384)"):
        H.remove(one(H, text))
    one(H, "-999 if fall else (Qh + Rs + log2(5*m*N) - 216)")["log2"] = "Qh - 215"
    one(H, "-999 if fall else (Qh - 192.6)")["log2"] = "Qh - 242.4"
    H.append({"log2": "Qh + (0 if dl else log2(N) + G) - 510", "short": "early reads", "under": {"keygen": "R", "guess": "gm"}})
    for text in ("-999 if fall else (Qe + ng + log2(phi) - la*lp if late and toss else -999)", "-999 if fall else (col)"):
        S.remove(one(S, text))
    one(S, "-999 if fall else (Qe + run)")["log2"] = "Qe - 310"
    one(S, "-999 if mod else (log2((1 + fall)*m*2**Rs + fam*2**Qe) - 130.7)")["log2"] = "log2(m*2**Rs + fam*2**Qe) - 300"
    own = next(x for x in S if x["log2"].startswith("-999 if fall else (own + log2(2**-192.6"))
    for old, new in (("2**-192.6", "2**-242.4"), (" + chk + late*2**-214.5", ""), ("5*m*N*2**(Rs - 216)", "2**-215")):
        assert old in own["log2"]
        own["log2"] = own["log2"].replace(old, new)
    next(t for t in d["terms"] if t["instance"] == "moulin-escrow-mlwe-6")["loss"]["hybrid"] = "log2(32*m)"
    d["let"].update(Q1="Qe - log2(m)", n0l="log2(N0)", nw="0 if dl else n0l + G", su="Rs + (0 if dl else G)", c1="log2(1.001)",
                    pho="min(1 + 2**su*(th**(N - 1) - 1), 2**(su/11)*(1 + th**11)**((N - 1)/11))",
                    eP="192.6 if not toss else 194.2 if fam else 194.9", lane="log2(pho) - (2*lq if toss else 219.4)")
    d["terms"] += [{"instance": "moulin-escrow-mlwe-6", "role": "machinery", "loss": {"writes": "nw + log2(32*(N + N0))"}},
                   {"instance": "moulin-engine-rlwe", "role": "machinery", "loss": {"runs": "n0l + nw + Rs + log2(5) + c1"}},
                   {"instance": "moulin-escrow-mlwe-38", "role": "machinery", "loss": {"runs": "n0l + nw + Rs + 1 + c1"}}]
    once = lambda short, x: {"log2": x, "short": short, "paid": True}
    H += [once("collisions on 48 bytes", "1 + 2*Qh - 384"), once("collisions on pads of Check", "2*Qh - la*lq"),
          once("search for a false proof", "Qh - eP"), once("search on lanes of Check", "Qh + n0l + c1 + lane"),
          once("search for a false coin", "Qh + n0l + c1 - 214.5"), once("search on keys of runs", "Qh + n0l + c1 + su + log2(5*(N - 1)) - 216"),
          once("small terms of one party", "Qh + n0l + c1 + log2(2**(1 - 5*lp) + 2**-251 + 2**(Qh - 507) + 2**(Q1 - 508))")]
    S += [once("", "Q1 + n0l + c1 + log2(pho) - 131.2"), once("", "Q1 + ng + n0l + c1 + log2(pho) - 3*lp if toss else -999"),
          once("", "su + n0l + c1 + log2(N - 1) - 99"), once("", "su + n0l + log2(2**-130.7 + 1.001*(til + (N - 1)*2**-158 + N0*2**-300))"),
          once("", "Q1 + n0l - 130.7 if fam else -999"), once("", "n0l + 2*Q1 - 255"), once("", "nw - 294"),
          once("", "own + log2(2**-eP + N0*1.001*(2**lane + 2**-214.5 + 5*(N - 1)*2**(su - 216) + 2**(1 - 5*lp) + 2**-251))")]
    return d


def back(d):
    """The control: each item that Theorem 2 pays first goes back under the guess, at the counts of the static bound."""
    d = local_first(d)
    d["let"].update(pho="phi", eP="192.6", su="Rs")
    for x in d["hash"] + d["stat"]:
        if x.pop("paid", False):
            y = x["log2"].replace("log2(5*(N - 1))", "log2(5*m*N)").replace("log2(N - 1) - 99", "log2(T - 1) - 99").replace("til", "tie")
            y = y.replace("n0l + c1 + lane", "log2(1 if toss else m) + lane").replace("N0*1.001*", "")
            x.update(log2=y.replace("n0l", "0" if x in d["hash"] else "log2(m)").replace("c1", "0"), under={"guess": "gm", "keygen": "R", "constant": "Fe"})
    return d


def read(d, name="gates", **over):
    p = pricers[name]
    level, _, binds, _ = p.level(d, over)
    return level - margins.yardstick(p, False), binds.replace("hash: ", "")


down = lambda v: "%+.1f" % (floor(v * 10 + 1e-9) / 10)
cell = lambda d, **o: (lambda x: "%s %s" % (down(x[0]), x[1]))(read(d, **o))
CASES = ((0, 0), (10, 0), (10, 10))
# Attempts, groups and answered calls of a full pool: part 3 of glaze_lasting_bound.out. The attempts are those of a pool with one group.
FULL = {140: (342, 64, 51), 141: (288, 57, 17), 142: (290, 57, 19), 143: (297, 60, 21), 146: (294, 60, 25), 147: (312, 63, 28), 148: (342, 64, 51), 149: (250, 50, 9), 211: (290, 57, 19)}
online = lambda d, **o: pricers["gates"].online(d, o)
top = lambda d: size(d)[0] - 1

print("1. The guess in bits: T of N | j = T - 1, T - 2, ... , 1 with no party corrupt ahead")
for r in (142, 147, 211):
    print("   %d of %d | %s" % (*size(ROWS[r]), " ".join("%.1f" % guess(ROWS[r], j) for j in range(top(ROWS[r]), 0, -1))))
print("   level 1 at 17 of 25 for f static corruptions, f = 16, 15, 14, 12, 8, 0: " + " ".join("%.1f" % guess(ROWS[142], 16, f) for f in (16, 15, 14, 12, 8, 0)))

print("2. Controls")
a, b = read(ROWS[142])[0], read(ROWS[211], dealt=1)[0]
check(round(a, 1) == 5.4 and round(b, 1) == 0.3, "the static entry gives +5.4 and +0.3 in gates: %+.2f, %+.2f" % (a, b))
for r in (142, 211):
    for toss, su in ((0, 0), (1, 0), (0, 10), (1, 10)):
        o = dict(gm=guess(ROWS[r], top(ROWS[r])), Rs=su, ns=0, toss=toss)
        a, b, c, f = read(under_guess(ROWS[r]), **o)[0], read(back(ROWS[r]), **o)[0], online(under_guess(ROWS[r]), **o), online(back(ROWS[r]), **o)
        check(abs(a - b) < 0.05 and abs(c - f) < 0.1, "row %d, toss %d, 2^%d set-ups: the items of Theorem 2, put back, give Theorem 1: %+.2f and %+.2f; online %.1f and %.1f" % (r, toss, su, a, b, c, f))
planted = local_first(ROWS[149])
one(planted["hash"], "1 + 2*Qh - 384").update(under={"guess": "gm"})
a, b = read(local_first(ROWS[149]), gm=20.96, rk=1)[0], read(planted, gm=20.96, rk=1)[0]
check(a - b > 5, "control: with the collisions under the guess the margin of row 149 moves from %+.1f to %+.1f" % (a, b))
a, b = read(local_first(ROWS[142]), gm=20.96, rk=1, dealt=1)[0], read(ROWS[142], fall=1, rk=1, dealt=1)[0]
check(abs(a - b) < 0.1, "on a dealt key at rank 35 the entry's own switch for adaptive corruption agrees: %+.2f and %+.2f" % (a, b))

rows_term = copy.deepcopy(ROWS[149])
if not any("Qh - 215" in x["log2"] for x in rows_term["hash"]):
    rows_term["hash"].append({"log2": "Qh - 215", "short": "rows of honest pairs", "under": {"keygen": "R", "guess": "gs"}})
print("   the entry's own switch on row 149 at rank 35, dealt, plain; tossed; plain after 2^10 set-ups, with the rows of honest pairs under the guess: %s" % tuple(
    "; ".join("%+.2f" % read(x, fall=1, rk=1, dealt=1, **o)[0] for o in ({}, dict(toss=1), dict(Rs=10, ns=10))) for x in (rows_term,)))

print("3. Margins in gates at j = T - 1, one run of key generation: row, proof | starts; stores | static | Theorem 1 | Theorem 2 | Theorem 2 at rank 35")
for r in ROWS:
    for toss in (0, 1):
        for su, ns in CASES:
            d, o = ROWS[r], dict(Rs=su, ns=ns, toss=toss)
            g = guess(d, top(d))
            print("   %d, %s | 2^%d; 2^%d | %s | %s | %s | %s" % (r, ("plain", "tossed")[toss], su, ns, cell(d, **o), cell(under_guess(d), gm=g, **o),
                                                              cell(local_first(d), gm=g, **o), cell(local_first(d), gm=g, rk=1, **o)))

print("4. Theorem 2 in Core; Rough at 2^10 starts, tossed: row | stores | rank 32 | rank 35")
for r in ROWS:
    d = ROWS[r]
    for ns in (0, 10):
        pair = lambda **o: "; ".join(down(read(local_first(d), x, gm=guess(d, top(d)), toss=1, Rs=10, ns=ns, **o)[0]) for x in ("core", "rough"))
        print("   %d | 2^%d | %s | %s" % (r, ns, pair(), pair(rk=1)))

print("5. The largest j with a margin of 0 or more at 2^10 starts, one store; 2^10 stores (-1: none): row, proof, model | Theorem 1 | Theorem 2 | at rank 35")
for r in ROWS:
    for toss in (0, 1):
        for model in ("gates", "core", "rough"):
            d = ROWS[r]

            def most(form, **o):
                form = form(d)
                return "; ".join(str(next((j for j in range(top(d), -1, -1) if read(form, model, gm=guess(d, j), toss=toss, Rs=10, ns=ns, **o)[0] >= 0), -1)) for ns in (0, 10))
            print("   %d, %s, %s | %s | %s | %s" % (r, ("plain", "tossed")[toss], model, most(under_guess), most(local_first), most(local_first, rk=1)))
print("   margins of Theorem 2 on row 142, tossed, 2^10 starts, one store, j = 16 down to 10: rank 32 | rank 35")
for rk in (0, 1):
    print("   " + " ".join("%+.2f" % read(local_first(ROWS[142]), gm=guess(ROWS[142], j), toss=1, rk=rk, Rs=10)[0] for j in range(16, 9, -1)))
at = lambda r, j, **o: "%+.2f" % read(local_first(ROWS[r]), gm=guess(ROWS[r], j), toss=1, Rs=10, **o)[0]
print("   rank 32, 2^10 starts: row 142 at j = 13 and row 147 at j = 11 | 1, 2, 4 stores | 1, 2, 4 runs of key generation")
for r, j in ((142, 13), (147, 11)):
    print("   %d | %s | %s" % (r, " ".join(at(r, j, ns=x) for x in (0, 1, 2)), " ".join(at(r, j, G=x) for x in (0, 1, 2))))

print("6. The online error at j = T - 1: row, proof | runs, groups a run | starts; stores | static | Theorem 1 | Theorem 2 | the same with pools on session keys")
for r in (142, 147, 211):
    for toss in (0, 1):
        d = ROWS[r]
        m, (att, grp, ans) = size(d)[1] - size(d)[0] + 1, FULL[r]
        for name, o in (("2^32 each, %d" % grp, dict(Qe=32 + log2(m), Qa=32 + log2(att * m), Qs=32 + log2(ans * m), ng=log2(grp))), ("2^64 in all, 2", {}),
                        ("2^64 in all, %d" % grp, dict(ng=log2(grp)))):
            for su, ns in CASES:
                o2, g = dict(o, toss=toss, Rs=su, ns=ns), guess(d, top(d))
                print("   %d, %s | %s | 2^%d; 2^%d | %s | %s | %s | %s; %s; %s" % (
                    r, ("plain", "tossed")[toss], name, su, ns, up(online(d, **o2)), up(online(under_guess(d), gm=g, **o2)), up(online(local_first(d), gm=g, **o2)),
                    up(online(d, fam=1, **o2)), up(online(under_guess(d), gm=g, fam=1, **o2)), up(online(local_first(d), gm=g, fam=1, **o2))))
moved = max(abs(read(local_first(d), gm=guess(d, top(d)), toss=t, Rs=10, ns=n, rk=k, fam=1)[0] - read(local_first(d), gm=guess(d, top(d)), toss=t, Rs=10, ns=n, rk=k)[0])
            for d in ROWS.values() for t in (0, 1) for n in (0, 10) for k in (0, 1))
check(moved < 0.1, "pools on session keys move no margin of Theorem 2 by more than %.2f bit" % moved)

print("7. Events paid first at 17 of 25, R_2 = 1, R_s = 2^10, m Q_one = 2^64, two groups a run: event | static | under the guess | paid first")
N, T, m, G16, P, Q = 25, 17, 9, guess(ROWS[142], 16), log2(16476570255361), 132
th = (1 + 2**-11) ** 31
phi = lambda n, k: min(1 + n * (th**k - 1), n ** (1 / 11) * (1 + th**11) ** (k / 11))
ps, po, n0 = log2(phi(m * 2**10, T - 1)), log2(phi(2**10, N - 1)), log2(N)
for name, s, f in (("false proof, plain, a call", -192.6, -192.6), ("engine, set-ups", 10 + log2(m) - 130.7, 10 + n0 - 130.7),
                   ("engine, pools on session keys", 64 - 130.7, 64 - log2(m) + n0 - 130.7), ("digits", 10 + log2(m * (T - 1)) - 99, 10 + log2(N * (N - 1)) - 99),
                   ("early test", 64 + ps - 131.2, 64 - log2(m) + n0 + po - 131.2), ("false coin, a call", -214.5, n0 - 214.5),
                   ("hashed lanes, a call", log2(m) + ps - 219.4, n0 + po - 219.4), ("tossed lanes", 65 + ps - 3 * P, 65 - log2(m) + n0 + po - 3 * P),
                   ("key of a run, a call", 10 + log2(5 * m * N) - 216, 10 + log2(5 * N * (N - 1)) - 216)):
    print("   %s | %s | %s | %s" % (name, up(s), up(s + G16), up(f)))
print("   phi for one verifier and N - 1 provers: %.2f after one set-up and %.2f after 2^10 at N = 25; %.2f at N = 32; %.1f at 2^30 set-ups" % (
    phi(1, 24), phi(2**10, 24), phi(2**10, 31), phi(2**30, 24)))
tries = local_first(ROWS[142])
tries["stat"] = [x for x in tries["stat"] if "Qa" in x["log2"]]
print("   left under the guess: attempts %s (one store), %s (2^10 stores); tie %s; keys of honest pairs %s a call; a multiple of D %s a call" % (
    up(online(tries, gm=G16, toss=1, Rs=10)), up(online(tries, gm=G16, toss=1, Rs=10, ns=10)), up(10 + log2(m) - 128.9 + G16), up(-215 + G16), up(1 - 5 * P + G16)))
d = local_first(ROWS[142])
env = dict(pricers["gates"].env(d, None, dict(gm=G16, Rs=10, ns=10, G=3, toss=1)), Qh=100)
paid = lambda items: sorted(round(margins.ev(x["log2"], env), 2) for x in items if x.get("paid"))
c1, su, q1 = log2(1.001), 13, 64 - log2(m)
p13 = log2(phi(2**su, 24))
check(paid(d["hash"]) == sorted(round(x, 2) for x in (201 - 384, 200 - 3 * Q, 100 - 194.9, *(100 + n0 + c1 + y for y in (
    p13 - 2 * Q, -214.5, su + log2(5 * 24) - 216, lsum(1 - 5 * P, -251, 100 - 507, q1 - 508))))), "the items for calls that are paid first are those of Lemma 2, at R_2 = 2^3, R_s = 2^10")
check(all(round(x, 2) in paid(d["stat"]) for x in (q1 + n0 + c1 + p13 - 131.2, q1 + 1 + n0 + c1 + p13 - 3 * P, su + n0 + c1 + log2(24) - 99, n0 + 2 * q1 - 255, n0 + 3 - 294)),
      "the items for runs that are paid first are those of Lemma 2 and the cap")

print("8. Constants of the proof")
len2, len3, len1 = 128 * sqrt(5 * 2**39) / 5, 128 * sqrt(3 * 2**42) / 5, 128 * sqrt(17 * 2.0**127) / 5
rest = 4051 * len3 + 128 * 48
move = 31 * 48 + 4050 * 48 * sqrt(31 * 12 * 1024)
check(log2(rest) < 38.46 and log2(move) < 27 and 2**38.46 + 2**27 < 2**39, "Lemma 1: a rest under 2^38.46 and 31 honest parts under 2^%.2f stay under half the gap 2^40" % log2(move))
check(2**40 * (len2 + 2 * 128 * 48 + 1) < (2**34 - 143) * (2**34 - 207) / 2, "Lemma 1: the value stays under half of the third modulus")
ph = sqrt(1.01596 * 176 * 16384 * ((7.66111 * 2**P) ** 2 + 2.0**100 / 12))
check(log2(2 * (len1 + 2 * ph)) < 163, "Lemma 1: two total phases differ by under 2^%.1f" % log2(2 * (len1 + 2 * ph)))


def chain_most(steps, last):
    """A bound on the largest value of Chain(steps; last): the base entry 155 times the sum of the weights, which grow by under 7 a step."""
    return 155 * (last + sum(7.0**i for i in range(steps + 1)))


for name, q, cut, nz, x0 in (("late", 132, 57, chain_most(18, 185 * 2.0**42), 113 * 2.0**62), ("main", 160, 54, chain_most(18, 132 * 2.0**41), 61 * 2.0**61)):
    check(log2(12 * (6 * (nz + 32 * 2.0**cut) + x0)) < q - 1, "Lemma 3, %s form: both sides under 2^%.1f" % (name, log2(12 * (6 * (nz + 32 * 2.0**cut) + x0))))
check(lsum(-132.6, -132, -199, log2(780) + 192 - 512) < -131.2, "a run of one party: early test, spare words and seeds lie under 2^-131.2")
check(lsum(-133.4, -160, -3 * P, -160, -136, -199, log2(780) + 192 - 512) < -131.2, "the same in the main form, with the final check and the tail")
check(lsum(-253, -254, -509, -255, -253) < -251 and lsum(-510, -511, -512, -513) < -508 and lsum(-508, -512) < -507, "the small terms of one party")
check(lsum(log2(6) + 192 - 512, -367, 64 - 511, 7 - 1024) < -300 and log2(774) + 192 - 512 < -310, "what is left of the engine's first term, and the seeds of a session (the entry has no item for them apart)")
check(lsum(-255, -746, -242.5) < -242.4 and lsum(-255, -658) < -242.4, "salts, seeds, closed leaves and own positions lie under 2^-242.4 a call")
check(30 - 75.78 < log2(0.0009), "the factor for a party's set-ups lies under 1.001 at 2^30 set-ups of one party")
check(lsum(-196.4, -219.5, -195.7) < -194.9 and lsum(-219.4, -219.5, -198.5, -194.3) < -194.2, "hashed errors of a merged tossed block under 2^-194.9, and of a key block under 2^-194.2")
ranks = {k: [ls.conditions(ls.Form(parties=n, signers=t, degree=256, rank=k, bits=132, **ls.LATE)) for t, n in ((5, 5), (7, 10), (13, 19), (17, 17), (17, 25))] for k in range(32, 40)}
fit = lambda k: all(c["holds"] and c["iota"] < -13.1 and c["tie"] < -128.9 and c["masks"] < -82 for c in ranks[k])
check(all(fit(k) for k in range(32, 38)) and not fit(39), "a set-up at ranks 32 to 37 on the listed sizes: at rank 37 the exponent 2^%.2f, the tie 2^%.2f, the masks 2^%.2f; control, rank 39 fails" % tuple(
    max(c[x] for c in ranks[37]) for x in ("iota", "tie", "masks")))
spare = lambda c: lsum(log2(2 * 31 * 31 * c * c), log2(31 * (31 * c) ** 2)) - 2 * 118.6
check(spare(-(-38 * 256 // 12) + 3) < -202 and -200 < spare(3000), "Lemma Q9 (b) in a set-up: 2^%.1f at rank 35 and 2^%.1f at rank 38; control, 3,000 places pass 2^-200" % (spare(-(-35 * 256 // 12) + 3), spare(-(-38 * 256 // 12) + 3)))

print("9. Static corruption (16 corrupt ahead), row 142 tossed, one store, in gates: runs of key generation | one start: static entry; Theorem 2 | 2^10 starts: the same")
for g in (0, 3, 6, 7, 9, 10, 11, 13, 14):
    print("   2^%d | %s" % (g, " | ".join("%s; %s" % (cell(ROWS[142], G=g, toss=1, Rs=su), cell(local_first(ROWS[142]), G=g, toss=1, gm=0, N0=9, Rs=su)) for su in (0, 10))))
print("   level 1 on row 142 by Theorem 2 at 2^10 starts, for f = 15, 14, 13, 12, 8, 0 static corruptions: proof, stores | margins in gates")
for toss in (0, 1):
    for ns in (0, 10):
        print("   %s, 2^%d | %s" % (("plain", "tossed")[toss], ns, " ".join(down(read(local_first(ROWS[142]), toss=toss, Rs=10, ns=ns, gm=guess(ROWS[142], 16, f), N0=25 - f)[0]) for f in (15, 14, 13, 12, 8, 0))))

print("10. The lower bound: row | deviations of the ball | log2 of two short preimages; a second one; a preimage of a uniform vector | kernel vector | a test is missed | a full pool holds an attempt that passes | bits: guess; the factor lies within")
q, BALL, REACH, POOLS = 8380417, 19, 9.51, 40
tail = lambda x: erfc(x / sqrt(2)) / 2
# row, format, T, N, deviations, m_1, (level, chain, block), widths of the key, alpha_1: Table 2 on small groups, Table 2 on group keys, Table 5 of the joined form
GROUPS = [(140, 7, 10, (102500, 25000, 50000), 123, (0.885, 8, 2), 18.52), (141, 17, 25, (100000, 26000, 50000), 137, (2.486, 13, 12), 91.68),
          (142, 17, 25, (105000, 25500, 60000), 125, (2.320, 13, 10), 84.2), (143, 17, 25, (105000, 25500, 50000), 121, (2.219, 12, 9), 79.95),
          (146, 13, 19, (102500, 25500, 50000), 146, (1.980, 12, 7), 54.66), (147, 13, 19, (102500, 24500, 50000), 132, (1.807, 11, 6), 56.69),
          (148, 7, 10, (97500, 23500, 50000), 120, (0.861, 8, 2), 19.78), (149, 17, 25, (110000, 27000, 55000), 173, (3.171, 15, 25), 84.2)]
LIST = []
for no, t, n, dev, m1, level, alpha in GROUPS:
    mm, rho = n - t + 1, (1.0, 0.663) if no == 149 else (0.7, 0.45)
    LIST.append((no, 87, t, n, dev, m1, level, [sqrt(n * (alpha * x * x + 2**-10 + 8 * mm * mm)) / mm + 8 * n / BALL for x in rho]))
LIST.append((211, 65, 7, 10, (117500, 27000, 55000), 320, (2.262, 13, 10), [234.1, 48.0]))
assert len(LIST) == 9


def bounds(fmt, t, n, dev, m1, att, wid, reach=REACH):
    l, k, tau, beta = (5, 6, 49, 196) if fmt == 65 else (7, 8, 60, 120)
    place = lambda b: sum(x * log2(sqrt(e) * (1 + b * w * sqrt(2 * pi) / 16)) for x, w in zip((l, k), wid)) - k * log2(q)
    ker = lambda b, norm: lsum(*(log2(comb(256, j)) + 8 + (256 - j) * place(b) for j in range(floor(256 * log(norm) / log(q)) + 1)))
    s1, s2, shift, cellw = dev[0] / sqrt(t), max(dev[1:]) / sqrt(t), [BALL * sqrt(tau) * w for w in wid], (q - 1) >> 11
    first, second = 2 * reach * s1 + 2 * shift[0], 2 * reach * s2 + cellw + 2 * shift[1]
    wide = sqrt(1 + log(2) * m1 * 64 / (3 * 2**22))
    miss = comb(n, t) * POOLS * att * t * 256 * (l + k) * 2.002 * tail((reach - 1 / (min(dev) / sqrt(t))) / wide)
    fits = first <= 2 * (2**19 - beta - 1) and second <= 4 * ((q - 1) // 32) + 2 and reach * s1 + shift[0] < (2**20 - 3) / 2
    signs = shift[0] < 2**19 - beta and tau * 4096 + shift[1] <= (q - 1) // 32
    return ker(2 * BALL, 2 * BALL * wid[0]), ker(BALL, 2.0**18), 256 * place(BALL), first, second, miss, fits and signs, wide


for no, fmt, t, n, dev, m1, level, wid in LIST:
    u, ee, pre, first, second, miss, fits, wide = bounds(fmt, t, n, dev, m1, FULL[no][0], wid)
    some = 1 - (1 - 1 / (5400 if fmt == 65 else 3400)) ** 1024
    rel = 1 - (1 - some * 0.9 * exp(-level[0])) ** FULL[no][0]
    p0, theta, nl = 1 - 0.02 - 0.0032 - 0.001 - 0.001, (1 - 1 / 5975) * (1 - 2**-14), comb(n, t - 1)
    gap = log2(nl) - log2((p0 - 0.01) / (1.01 / nl) ** theta)
    check(fits and max(u, ee, pre) < -700 and miss < 1e-5 and log2(comb(n, t) * 2.0**-POOLS + 2.0**-20) < -18.9 and wide < 1.001 and rel > 0.9 and gap < 0.08,
          "%d | %.0f; %.0f | %.0f; %.0f; %.0f | %.0f; %.0f | %.0e | %.2f | %.1f; %.3f" % (no, *wid, u, ee, pre, first, second, miss, rel, log2(nl), gap))
no, fmt, t, n, dev, m1, level, wid = LIST[-1]
check(not bounds(fmt, t, n, dev, m1, FULL[no][0], wid, 11.5)[6], "control: on row 211 tests at 11.5 deviations pass the bound of MSIS")
check(bounds(fmt, t, n, dev, m1, FULL[no][0], wid, 7)[5] > 1e-3, "control: tests at 7 deviations are missed")
print("   counts of the adversary at 17 of 25: pools of a party 2^%.1f, attempts of a party 2^%.1f, calls 2^%.1f at 2^30.4 a run" % (
    log2(comb(24, 16) * POOLS), log2(comb(24, 16) * POOLS * 297), log2(comb(25, 17) * POOLS * 17) + 30.4))
sys.exit(1 if failed else 0)
