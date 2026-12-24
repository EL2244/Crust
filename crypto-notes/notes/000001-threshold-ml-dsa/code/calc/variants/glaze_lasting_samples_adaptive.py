#!/usr/bin/env python3
"""Terms, margins and constants of proofs/glaze-lasting-samples-adaptive.md: commitments by one sample under adaptive corruption.
Run: python3 glaze_lasting_samples_adaptive.py   (from code/calc/variants; needs mpmath and numpy; about two minutes)

The static bound is the entry glaze-lasting-samples of ../margins/_data/further.json. Theorems 1 and 2 change its items, and the programs
of ../margins put the stored prices into them. No lattice instance is priced here. Logarithms are base 2.
Rs is log2 of the starts of set-ups of a party, and ns log2 of the set-ups that leave a store. Margins are rounded down and errors up.
Forms: samples; levers in the classes A to C; levers with hashed projections. Ranks: 32 and 39; 35 and 42; 35 and 43.
Controls: with no change the entry returns the static margins of ../margins, the items of Theorem 2 under the guess return Theorem 1,
and a changed item moves a margin.
"""
import copy
import importlib
import os
import sys
from math import ceil, comb, floor, log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")
ls = importlib.import_module("_lasting_setup")
smp = importlib.import_module("_lasting_samples")
own_rows = importlib.import_module("lasting_samples_rows")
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
    d = copy.deepcopy(next(d for d in designs if d["id"] == "glaze-lasting-samples" and
                           all(d["setting"][k] == v for k, v in dict(T=T, N=N, h=h, w2=w2).items())))
    d["let"]["dl"] = "dealt"
    d["let"]["io"] = "-13.1 if rk else -13.2"
    d["let"]["iX"] = "m*2**(Rs - 24.2) + 2**(Qe - 80.8) + 2**(Qe + 6 - 82.1)"
    d["fixed_work"][0]["work"] = "log2(2048*(1.26*1024*2**Qa + 2**47 + 2**Qa) + 2**dg)"
    return d


ROWS = {142: entry(17, 25, 4, 0.45), 141: entry(17, 25, 3, 0.45), 147: entry(13, 19, 3, 0.45), 211: entry(7, 10, 0, 1.475), 149: entry(17, 25, 4, 0.663)}
FORMS = {"samples": dict(), "levers": dict(cls=1, hw=1), "dash": dict(cls=2, hw=1)}
size = lambda d: (d["setting"]["T"], d["setting"]["N"])
top = lambda d: size(d)[0] - 1
lsum = lambda *xs: margins.lsum(list(xs))
up = lambda v: "%.1f" % (-floor(-v * 10 + 1e-9) / 10)
down = lambda v: "%+.1f" % (floor(v * 10 + 1e-9) / 10)


def guess(d, j, f0=0):
    T, N = size(d)
    return log2(comb(N - f0, j - f0) / comb(T - 1 - f0, j - f0))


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
    """Theorem 2."""
    d = under_guess(d)
    H, S = d["hash"], d["stat"]
    for text in ("-999 if fall else (Qh + log2(m) - 219.4)", "2*Qh - 5*lq", "-999 if fall else (Qh - 3*lq if hs else -999)", "2*Qh - 3*lq if hs else -999",
                 "-999 if fall else (Qh - eH if cls == 2 else -999)", "-999 if fall else (Qh - 214.5)", "-999 if fall else (1 + 2*Qh - 384)"):
        H.remove(one(H, text))
    one(H, "-999 if fall else (Qh + Rs + log2(5*m*N) - 216)")["log2"] = "Qh - 215"
    one(H, "-999 if fall else (Qh - eP)")["log2"] = "Qh - 254"
    H.append({"log2": "Qh + (0 if dl else log2(N) + G) - 510", "short": "early reads", "under": {"keygen": "R", "guess": "gm"}})
    H.append({"log2": "Qh + log2(100*2**Qe + 2**Qh) - 512 if hs else -999", "short": "seeds of lanes", "under": {"keygen": "R", "constant": "Fe", "guess": "gm"}})
    S.remove(one(S, "-999 if fall else (col)"))
    one(S, "-999 if fall else (Qe + run)")["log2"] = "Qe - 239"
    one(S, "Rs + log2(m) - (190 if fall else 103.8 if mod else 104)")["log2"] = "Rs + log2(m) - 190"
    one(S, "-999 if mod else (Rs + log2((1 + fall)*m) - 130.7)")["log2"] = "Rs + log2(m) - 300"
    own = next(x for x in S if x["log2"].startswith("-999 if fall else (own + log2(2**-eP"))
    for old, new in (("2**-eP", "2**-254"), (" + m*2**-219.4 + 2**-214.5 + (2**-eH if cls == 2 else 0)", ""), ("5*m*N*2**(Rs - 216)", "2**-215")):
        assert old in own["log2"]
        own["log2"] = own["log2"].replace(old, new)
    next(t for t in d["terms"] if t["instance"] == "moulin-escrow-mlwe-6")["loss"]["hybrid"] = "log2(32*m)"
    d["let"].update(Q1="Qe - log2(m)", n0l="log2(N0)", nw="0 if dl else n0l + G", su="Rs + (0 if dl else G)", c1="log2(1.001)",
                    er1="-128.4 if cls == 1 else -999 if cls == 2 else -131.2")
    d["terms"] += [{"instance": "moulin-escrow-mlwe-6", "role": "machinery", "loss": {"writes": "nw + log2(32*(N + N0))"}},
                   {"instance": "moulin-engine-rlwe", "role": "machinery", "loss": {"runs": "n0l + nw + Rs + log2(5) + c1"}},
                   {"instance": "moulin-escrow-mlwe-38", "role": "machinery", "loss": {"runs": "n0l + nw + Rs + 1 + c1"}}]
    once = lambda short, x: {"log2": x, "short": short, "paid": True}
    H += [once("collisions on 48 bytes", "1 + 2*Qh - 384"), once("collisions on pads of Check", "2*Qh - 5*lq"), once("collisions on early pads", "2*Qh - 3*lq if hs else -999"),
          once("search for a false proof", "Qh - 195.8"), once("search on lanes of Check", "Qh + n0l + c1 - 219.4"), once("search for a false coin", "Qh + n0l + c1 - 214.5"),
          once("search on hashed weights", "Qh + n0l + c1 - 3*lq if hs else -999"), once("search on hashed projections", "Qh + n0l + c1 - 193.5 if cls == 2 else -999"),
          once("search on keys of runs", "Qh + n0l + c1 + su + log2(5*(N - 1)) - 216"),
          once("small terms of one party", "Qh + n0l + c1 + log2(2**(1 - 5*lp) + 2**-251 + 2**(Qh - 508) + 2**(Q1 - 505))")]
    S += [once("", "Q1 + n0l + c1 + er1"), once("", "su + n0l + c1 + log2(N - 1) - 100"), once("", "su + n0l - 105"),
          once("", "su + n0l + log2(2**-130.7 + 2**-155 + 1.001*(2**-128.9 + (N - 1)*2**-158 + N0*2**-300))"),
          once("", "n0l + 2*Q1 - 255"), once("", "nw - 294"),
          once("", "own + log2(2**-195.8 + N0*1.001*(2**-219.4 + 2**-214.5 + (2**-193.5 if cls == 2 else 0) + 5*(N - 1)*2**(su - 216) + 2**(1 - 5*lp) + 2**-251))")]
    return d


def back(d):
    """The control: each item that Theorem 2 pays first goes back under the guess, at the counts of the static bound."""
    d = local_first(d)
    d["let"].update(su="Rs")
    for x in d["hash"] + d["stat"]:
        if x.pop("paid", False):
            y = x["log2"].replace("log2(5*(N - 1))", "log2(5*m*N)").replace("log2(N - 1) - 100", "log2(T - 1) - 100").replace("n0l - 105", "n0l - 104")
            y = y.replace("n0l + c1 - 219.4", "log2(m) - 219.4").replace("N0*1.001*", "")
            x.update(log2=y.replace("n0l", "0" if x in d["hash"] else "log2(m)").replace("c1", "0"), under={"guess": "gm", "keygen": "R", "constant": "Fe"})
    return d


def read(d, name="gates", **over):
    p = pricers[name]
    level, _, binds, _ = p.level(d, over)
    return level - margins.yardstick(p, False), binds.replace("hash: ", "")


cell = lambda d, **o: (lambda x: "%s %s" % (down(x[0]), x[1]))(read(d, **o))
online = lambda d, **o: pricers["gates"].online(d, o)
CASES = ((0, 0), (10, 0), (10, 10))

print("1. Controls")
a, b = read(ROWS[142])[0], read(ROWS[211], dealt=1)[0]
check(round(a, 1) == 5.7 and 0.2 < b < 0.5, "the static entry gives +5.7 on row 142 and under half a bit on row 211, in gates: %+.2f, %+.2f" % (a, b))
for r in (142, 211):
    for name, form in FORMS.items():
        for su in (0, 10):
            o = dict(form, gm=guess(ROWS[r], top(ROWS[r])), Rs=su, ns=0)
            a, b, c, f = read(under_guess(ROWS[r]), **o)[0], read(back(ROWS[r]), **o)[0], online(under_guess(ROWS[r]), **o), online(back(ROWS[r]), **o)
            check(abs(a - b) < 0.05 and abs(c - f) < 0.1, "row %d, %s, 2^%d starts: the items of Theorem 2, put back, give Theorem 1: %+.2f and %+.2f; online %.1f and %.1f" % (r, name, su, a, b, c, f))
G16 = guess(ROWS[142], 16)
each = local_first(ROWS[149])
one(each["hash"], "Qh - 195.8")["log2"] = "Qh + n0l - 195.8"
a, b = read(local_first(ROWS[149]), gm=G16, rk=2)[0], read(each, gm=G16, rk=2)[0]
check(a - b > 0.5, "control: with false proofs counted for each verifier the margin of row 149 at ranks 35 and 43 moves from %+.2f to %+.2f" % (a, b))
a, b = read(local_first(ROWS[142]), gm=G16, rk=1, dealt=1)[0], read(ROWS[142], fall=1, rk=1, dealt=1)[0]
check(abs(a - b) < 0.1, "on a dealt key at ranks 35 and 42 the entry's own switch for adaptive corruption agrees: %+.2f and %+.2f" % (a, b))
print("   row 149, dealt, ranks 35 and 42, one start; 2^10 starts and stores: the entry's own switch %s | Theorem 2 %s" % (
    "; ".join("%+.2f" % read(ROWS[149], fall=1, rk=1, dealt=1, Rs=x, ns=x)[0] for x in (0, 10)),
    "; ".join("%+.2f" % read(local_first(ROWS[149]), gm=G16, rk=1, dealt=1, Rs=x, ns=x)[0] for x in (0, 10))))

print("2. Margins in gates at j = T - 1, one run of key generation: row, form | starts; stores | static | Theorem 1 | Theorem 2 | at 35, 42 | at 35, 43")
for r, d in ROWS.items():
    for name, form in FORMS.items():
        for su, ns in CASES:
            o, g = dict(form, Rs=su, ns=ns), guess(d, top(d))
            print("   %d, %s | 2^%d; 2^%d | %s | %s | %s | %s | %s" % (r, name, su, ns, cell(d, **o), cell(under_guess(d), gm=g, **o),
                                                                 *(cell(local_first(d), gm=g, rk=k, **o) for k in (0, 1, 2))))
print("   row 142, samples, ranks 32 and 39, one store, 2^0 to 2^10 starts: " + " ".join("%+.2f" % read(local_first(ROWS[142]), gm=G16, Rs=x)[0] for x in range(11)))

print("   the same, what binds at 1 to 8 starts: " + "; ".join("%d %s" % (x, read(local_first(ROWS[142]), gm=G16, Rs=log2(x))[1]) for x in range(1, 9)))

print("3. Theorem 2 in Core; Rough at j = T - 1, samples: row | starts; stores | 32, 39 | 35, 42 | 35, 43")
for r, d in ROWS.items():
    for su, ns in CASES:
        pair = lambda k: "; ".join(down(read(local_first(d), x, gm=guess(d, top(d)), Rs=su, ns=ns, rk=k)[0]) for x in ("core", "rough"))
        print("   %d | 2^%d; 2^%d | %s | %s | %s" % (r, su, ns, pair(0), pair(1), pair(2)))

print("4. The largest j with a margin of 0 or more by Theorem 2, at one start; 2^10 starts and one store; 2^10 stores (-1: none): row, form, model | 32, 39 | 35, 42 | 35, 43")
for r, d in ROWS.items():
    for name, form in FORMS.items():
        x = local_first(d)
        for model in ("gates", "core", "rough"):
            most = lambda k: "; ".join(str(next((j for j in range(top(d), -1, -1) if read(x, model, gm=guess(d, j), Rs=su, ns=ns, rk=k, **form)[0] >= 0), -1)) for su, ns in CASES)
            print("   %d, %s, %s | %s | %s | %s" % (r, name, model, most(0), most(1), most(2)))
print("   margins on row 142, samples, j = 16 down to 4: starts | ranks 32, 39")
for su in (0, 10):
    print("   2^%d | %s" % (su, " ".join("%+.2f" % read(local_first(ROWS[142]), gm=guess(ROWS[142], j), Rs=su)[0] for j in range(16, 3, -1))))

def most(x, d, model="gates", **o):
    """The largest j with a margin of 0 or more, and this margin."""
    for j in range(top(d), -1, -1):
        v = read(x, model, gm=guess(d, j), **o)[0]
        if v >= 0:
            return "%d (%.3f)" % (j, floor(v * 1000) / 1000)
    return "none"


print("   largest j with its room in bits, samples: row, key, model | ranks 32, 39: three cases | ranks 35, 43: three cases")
for r in (142, 147, 211, 149):
    x = local_first(ROWS[r])
    for key in (0, 1):
        for model in ("gates", "core", "rough"):
            print("   %d, %s, %s | %s | %s" % (r, ("generated", "dealt")[key], model,
                                               *("; ".join(most(x, ROWS[r], model, Rs=su, ns=ns, rk=k, dealt=key) for su, ns in CASES) for k in (0, 2))))
print("   the same with a dash, and the margins in gates at j = T - 1 and ranks 35, 43")
for r in (142, 147, 211, 149):
    x = local_first(ROWS[r])
    for key in (0, 1):
        for model in ("gates", "core", "rough"):
            print("   %d, %s, %s | %s | %s" % (r, ("generated", "dealt")[key], model,
                                               *("; ".join(most(x, ROWS[r], model, Rs=su, ns=ns, rk=k, dealt=key, **FORMS["dash"]) for su, ns in CASES) for k in (0, 2))))
        print("   %d, %s, margins | %s" % (r, ("generated", "dealt")[key], "; ".join(
            "%+.2f" % read(x, gm=guess(ROWS[r], top(ROWS[r])), Rs=su, ns=ns, rk=2, dealt=key, **FORMS["dash"])[0] for su, ns in CASES)))
x = local_first(ROWS[142])
print("   row 142 in gates, 2^0 to 2^10 starts that each store: " + " ".join(most(x, ROWS[142], Rs=i, ns=i).split()[0] for i in range(11)))
print("   row 142 in gates, one start, 2^0 to 2^10 runs of key generation: " + " ".join(most(x, ROWS[142], G=i).split()[0] for i in range(11)))
print("   row 142 in gates at ranks 35, 43, one start, 1 and 2 runs of key generation: " + " ".join(most(x, ROWS[142], rk=2, G=i) for i in (0, 1)))
print("   Theorem 1 in gates, one start: " + "; ".join("%d: %s" % (r, most(under_guess(ROWS[r]), ROWS[r])) for r in (142, 147, 211, 149)))
for model in ("gates", "core", "rough"):
    print("   fixed work under the guess at j = T - 1, %s, no claim under log2: " % model + " | ".join(
        "%d: %s" % (r, "; ".join(up(pricers[model].plateau(local_first(ROWS[r]), dict(gm=guess(ROWS[r], top(ROWS[r])), Rs=su, ns=ns))) for su, ns in CASES)) for r in (142, 147, 211, 149)))

print("5. The online error at j = T - 1: row, form | runs | starts; stores | static | Theorem 1 | Theorem 2")
# Attempts and answered calls of a full pool, at most: Proposition 3 of proofs/glaze-lasting-samples-bound.md.
FULL = {"samples": (342, 51), "levers": (1814, 64), "dash": (1814, 64)}
for r in (142, 147, 211):
    d = ROWS[r]
    m = size(d)[1] - size(d)[0] + 1
    for name, form in FORMS.items():
        att, ans = FULL[name]
        for label, o in (("2^32 each", dict(Qe=32 + log2(m), Qa=32 + log2(att * m), Qs=32 + log2(ans * m))), ("2^64 in all", {})):
            for su, ns in CASES:
                o2, g = dict(o, Rs=su, ns=ns, **form), guess(d, top(d))
                print("   %d, %s | %s | 2^%d; 2^%d | %s | %s | %s" % (r, name, label, su, ns, up(online(d, **o2)), up(online(under_guess(d), gm=g, **o2)), up(online(local_first(d), gm=g, **o2))))

check(all(up(online(local_first(ROWS[142]), gm=G16, Rs=10, ns=10, rk=2, **f)) == up(online(local_first(ROWS[142]), gm=G16, Rs=10, ns=10, **f)) for f in FORMS.values()), "the higher ranks leave the online errors of row 142")

print("6. Events paid first at 17 of 25, R_2 = 1, R_s = 2^10, m Q_one = 2^64: event | static | under the guess | paid first")
N, T, m, P, Q = 25, 17, 9, log2(16476570255361), 132
n0 = log2(N)
for name, s, f in (("digits", 10 + log2(m * (T - 1)) - 100, 10 + log2(N * (N - 1)) - 100), ("early test", 64 - 131.2, 64 - log2(m) + n0 - 131.2),
                   ("early test, classes A to C", 64 - 128.4, 64 - log2(m) + n0 - 128.4), ("hashed projections, a call", -193.5, n0 - 193.5),
                   ("false coin, a call", -214.5, n0 - 214.5), ("lanes of Check, a call", log2(m) - 219.4, n0 - 219.4), ("long tags", 10 + log2(m) - 104, 10 + n0 - 105),
                   ("two own secrets", -999, 10 + n0 - 155), ("false proof, a call", -195.8, -195.8), ("key of a run, a call", 10 + log2(5 * m * N) - 216, 10 + log2(5 * N * (N - 1)) - 216)):
    print("   %s | %s | %s | %s" % (name, up(s), up(s + G16), up(f)))
tries = local_first(ROWS[142])
tries["stat"] = [x for x in tries["stat"] if "Qa" in x["log2"]]
print("   left under the guess: attempts %s; tie %s; keys of honest pairs %s a call" % (up(online(tries, gm=G16, Rs=10, ns=10)), up(10 + log2(m) - 128.9 + G16), up(-215 + G16)))

print("7. Constants of the proof")
check(log2(1600 * 31 * 31) - 4 * P < -155, "two joined vectors of one prover meet under toss A: 2^%.2f for a run of one party among 32" % (log2(1600 * 31 * 31) - 4 * P))
check(lsum(log2(31) - 244, log2(31 * comb(40, 2)) - 4 * P, 1 - Q) < 2 - Q, "the tie at one verifier: its polynomial, two vectors toward it and the column tests toward 31 provers lie under 4/Q")
check(lsum(-132.6, -132, log2(31) - 244, log2(3400) + 192 - 512) < -131.2 and lsum(-128.6, log2(31) - 244, log2(6500) + 192 - 512) < -128.4,
      "a run of one party: early test, column tests and seeds lie under 2^-131.2, and under 2^-128.4 in the classes A to C")
check(lsum(-194.2, log2(31) - 244, log2(6500) + 192 - 512) < -193.5 and lsum(log2(31) - 244, log2(6500) + 192 - 512) < -239, "with hashed projections under 2^-193.5 a call; what stays under the guess is under 2^-239 a run")
check(lsum(-195.9, -200.1, -5 * P, -294) < -195.8 and 64 + 5 + 21 - 384 <= -294, "the three kinds of query for a proof and late preimages of accepted strings sum to under 2^-195.8")
check(lsum(-256, -256, -299, -1000) < -254 and lsum(-253, -254, -509, -255, -253, -256, -493) < -251 and log2(100 + 4) - 512 < -505 and lsum(-510, -511, -512, -512, -513) < -508,
      "salts, seeds and late preimages under 2^-254 a call; the small terms of one party")
check(lsum(log2(40 * 31 * 4 + 4) - 208, log2(31) - 2 * Q) < -190, "residues, mask values and a missed key lie under 2^-190 for a run of a set-up")
chain_most = lambda steps, last: 155 * (last + sum(7.0**i for i in range(steps + 1)))
for name, cut, nz, x0 in (("X8", 57, (18, 185 * 2.0**42), 113 * 2.0**62), ("A", 59, (19, 43 * 2.0**45), 107 * 2.0**63), ("B", 60, (18, 75 * 2.0**42), 145 * 2.0**64), ("C", 60, (18, 99 * 2.0**40), 225 * 2.0**64),
                          ("A'", 59, (19, 43 * 2.0**45), 207 * 2.0**62), ("B'", 60, (18, 75 * 2.0**42), 35 * 2.0**66), ("C'", 60, (18, 99 * 2.0**40), 219 * 2.0**64)):
    side = log2(12 * (6 * (chain_most(*nz) + 32 * 2.0**cut + 2**18.3) + x0))
    check(side < 76, "one list of slots, class %s: both sides under 2^%.1f" % (name, side))
kept = lambda k: [x[0] for x in own_rows.figures(dict(smp.C, rank=k)) if not x[3] and "priced" not in x[0]]
check(not any(kept(k) for k in range(39, 46)) and bool(kept(48)), "the rank conditions hold at own ranks 39 to 45; control, rank 48 fails")
ranks = {k: [ls.conditions(ls.Form(parties=n, signers=t, degree=256, rank=k, bits=132, **ls.LATE)) for t, n in ((5, 5), (7, 10), (13, 19), (17, 17), (17, 25))] for k in (32, 35, 37, 39)}
fit = lambda k: all(c["holds"] and c["iota"] < -13.1 and c["tie"] < -128.9 and c["masks"] < -82 for c in ranks[k])
check(fit(32) and fit(35) and fit(37) and not fit(39), "the conditions of the set-up hold at ranks 32, 35 and 37 on the listed sizes; control, rank 39 fails")
check(lsum(-24.3, log2((37 * 256 + 15) * (20 * 31 + 1)) - 99.7) < -24.2, "the samples of a set-up at rank 37 keep its exponent under 2^-24.2")
form = lambda k: ls.Form(parties=25, signers=17, degree=256, rank=k, bits=132, **ls.LATE)
print("   set-up among 25, MB sent; stored: " + " | ".join("%d, %d: %.0f; %.0f" % (e, k, smp.total(form(e), smp.Keys(rank=k))[0] / 1e6, smp.store(form(e), smp.Keys(rank=k)) / 1e6) for e, k in ((32, 39), (35, 42), (35, 43))))

print("8. Static corruption (16 corrupt ahead), row 142, samples, one start, in gates: runs of key generation | static entry | Theorem 2")
for g in (0, 3, 6, 7, 8, 10, 12, 13, 14):
    print("   2^%d | %s | %s" % (g, cell(ROWS[142], G=g), cell(local_first(ROWS[142]), G=g, gm=0, N0=9)))
print("   level 1 on row 142 by Theorem 2 for f = 15, 12, 8 static corruptions: starts; stores | margins in gates")
for su, ns in CASES:
    print("   2^%d; 2^%d | %s" % (su, ns, " ".join(down(read(local_first(ROWS[142]), Rs=su, ns=ns, gm=guess(ROWS[142], 16, f), N0=25 - f)[0]) for f in (15, 12, 8))))

print("9. The lower bound: row | pools in all | a false mark in all | a full pool of rows fits class B")
# row, T, N, chain, block, attempts of a full pool with one group (part 3 of glaze_lasting_bound.out)
for no, t, n, chain, block, att in ((140, 7, 10, 8, 2, 342), (141, 17, 25, 13, 12, 288), (142, 17, 25, 13, 10, 290), (143, 17, 25, 12, 9, 297), (146, 13, 19, 12, 7, 294),
                                    (147, 13, 19, 11, 6, 312), (148, 7, 10, 8, 2, 342), (149, 17, 25, 15, 25, 250), (211, 7, 10, 13, 10, 290)):
    pools = comb(n, t) * 40
    mark = log2(pools * t * (t - 1) * 20 * (85 + 18 + 577)) - 64.7
    pairs = (chain // 2) // 2 + (chain - chain // 2) // 2
    check(mark < -17 and 4 * ceil((2 * att + ceil(pairs * att / 2)) / 256) <= 64, "%d | 2^%.1f | 2^%.1f | %d samples for the fours" % (no, log2(pools), mark, 4 * ceil((2 * att + ceil(pairs * att / 2)) / 256)))
check(2**-18.9 + 2**-17 + 1e-5 < 0.001, "all failures of the real game stay under 0.001")
sys.exit(1 if failed else 0)
