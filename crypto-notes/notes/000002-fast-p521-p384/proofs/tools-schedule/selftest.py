#!/usr/bin/env python3
"""check() and decide() against brute() on small orders: random combs, signed and unsigned, all recodings"""
import random, sys
sys.dont_write_bytecode = True
from fractions import Fraction as F
import copy, os
import schedule
from schedule import Builder, Schedule, WrongResult
r = random.Random(1)
cases = exact = undecided = nonempty = wrong = 0
new = {"exact": 0, "many": 0, "outside": 0}
while cases < 3000:
    bits = r.randrange(5, 11)
    n = r.randrange(1 << bits - 1, 1 << bits) | 1
    L, kind, zero = bits + r.randrange(3), r.choice(["odd", "triple", "half", "shift", "high", "avoid", "offset", "unsigned"]), r.random() < .5
    rec, w = {"kind": kind, "digits": L}, [F(1 << i) for i in range(L)]
    if kind == "triple": p = r.randrange(L - 1); rec = {"kind": "odd", "digits": L, "triple": p}; w[p] *= 3
    if kind == "avoid": rec["bad"] = n - 2 * r.randrange(1, 6)
    if kind in ("half", "offset", "unsigned"): w = [x / 2 for x in w]
    if kind == "unsigned": rec = {"kind": "offset", "c": 0}  # bits 0 and 1: half the teeth, with signs, and their sum as a constant
    if kind == "offset":  # sum of the signs 2 (k + c) + 1 - 2^L, put right by a stored point
        rec["c"] = r.randrange((1 << L) - n + 1); c = F((1 << L) - 1 - 2 * rec["c"], 2)
    if kind == "shift":
        rec["c"] = c = 2 * r.randrange(8)
        if c + n > 1 << L or c == 0: continue
    B, cols = Builder("t", "p384", rec, zero=zero), r.choice([1, 2, 3])
    R = None
    for j in range(cols - 1, -1, -1):
        pos = [i for i in range(L) if i % cols == j]
        r.shuffle(pos)
        E = []
        while pos:
            t = r.randrange(1, 4); g, pos = pos[:t], pos[t:]
            teeth = [w[i] / (1 << j) for i in g]
            E.append(B.look(B.table(teeth + [sum(teeth)]), g + ["+"]) if kind == "unsigned" else B.look(B.table(teeth), g))
        if kind in ("shift", "offset") and j == 0: E.append(B.look(B.table([c]), ["+"]))
        way = r.randrange(4)
        if R is None: R = B.tree(E)
        elif way == 0 and len(E) > 1: R = B.col(R, B.tree(E[::2]), B.tree(E[1::2]))
        elif way == 1: R = B.dbladd(R, B.tree(E), *r.choice([(), ("opp",)]))
        elif way == 2 and len(E) > 1: R = B.add3(B.dbl(R), B.tree(E[1:]), E[0])
        else: A = B.tree(E); R = B.add(B.add(R, A), R)
    try: S = Schedule(B.done(), n)
    except AssertionError: continue
    got, want = {x for _, _, x in S.check()}, S.brute()
    cases += 1
    res = S.decide(4)
    v = "outside" if any(x[2] == "outside" for x in res) else "many" if any(x[2] == "many" for x in res) else "exact"
    found = {x for y in res for x in y[3]}
    assert found == want if v == "exact" else found <= want, (n, B.d)
    assert all(len(set(y[3])) == 5 for y in res if y[2] == "many")
    assert {x for y in S.decide(1 << L) for x in y[3]} == want or v == "outside", (n, B.d)
    new[v] += 1
    d = copy.deepcopy(B.d); d["tables"][-1]["top"] = str(F(d["tables"][-1]["top"]) + 1)      # a wrong tooth
    try: Schedule(d, n).decide(4); assert False, ("a wrong result is accepted", n, d)
    except WrongResult: wrong += 1
    if None in got: undecided += 1; assert got - {None} <= want; continue
    assert got == want, (n, B.d)
    for k in range(S.k0, n):
        x = S.recode(k)
        assert S.lo <= x <= S.hi and S.possible(x) and k in S.scalars(x)
    exact += 1; nonempty += bool(want)
print(cases, "combs; the search:", exact, "exact (%d with exceptional scalars)," % nonempty, undecided, "undecided; the exact test:", new, "; wrong teeth refused:", wrong)
assert (cases, undecided, new["outside"], wrong) == (3000, 584, 0, 3000)


def forms(Relation, count):
    """random forms with shared bits and other weights against enumeration; the verdicts"""
    r, seen = random.Random(2), {"exact": 0, "many": 0, "outside": 0}
    for _ in range(count):
        L, u, n = r.randrange(4, 11), r.choice([1, 1, 3, 5, 7]), r.choice([3, 11, 13, 37, 101, 337])
        f = (r.randrange(-99, 99), [(r.choice([1, -1]) * (u << r.randrange(4) if r.random() < .85 else r.randrange(12)), r.randrange(3), r.getrandbits(L - 2) & r.getrandbits(L))
                                    for _ in range(r.randrange(1, 5))])
        hi = r.getrandbits(L); lo = r.randrange(hi + 1); cap = r.choice([2, 1 << L])
        want = [x for x in range(lo, hi + 1) if (f[0] + sum(c * (x >> s & m) for c, s, m in f[1])) % n == 0]
        v, got = Relation(f, n, u).zeros(lo, hi, (lo ^ hi).bit_length(), cap)
        assert sorted(got) == want if v == "exact" else len(set(got)) == (cap + 1) * (v == "many") and set(got) <= set(want), (f, n, u, lo, hi, cap)
        seen[v] += 1
    return seen


good = forms(schedule.Relation, 6000)
print("6000 forms:", good)
SEEDS = [("& ~c == 0", "& ~c & ~4 == 0"), ("c |= carries(t, m)", "c = carries(t, m)"), ("special |= seen & m << s", "pass"),
         ("abs(c) % u or ", ""), ("a & a - 1 or ", ""), (" or not a:", ":"), ("v % u == 0 and ", ""), ("(u * t + n - d) // n", "(u * t - d) // n"), ("v // u - neg", "v // u"),
         ("u * neg - value", "neg - value"), ("p + lo if s", "p if s"), ("if (y ^ sigma) >> j << j & self.special: return False", "pass"),
         ("range(fix)", "range(fix - 1)"), ("a = x + 1", "a = x + 2"), ("x is None or x > hi", "x is None"),
         ("if len(self.live) <= self.LIVE else", "if True else"), ("= 6, 4096, 64", "= 0, 4096, 64"), ("= 6, 4096, 64", "= 6, 4096, 1"), ("len(found) > cap", "len(found) >= cap")]
text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "exact.py")).read()
missed = []
for a, b in SEEDS:
    assert text.count(a) == 1, a
    ns = {}; exec(text.replace(a, b), ns)
    try: caught = forms(ns["Relation"], 6000) != good
    except (AssertionError, ValueError): caught = True
    if not caught: missed.append(a)
assert not missed, ("seeded faults not noticed", missed)
print(len(SEEDS), "faults seeded in exact.py, all noticed")

# the steps and signs that the combs above do not use, against an enumeration with its own table of exceptional cases; then the command line
import json, subprocess, tempfile
here = os.path.dirname(os.path.abspath(__file__))


def exceptional(d, n, x):
    v, bit = [], lambda s: 1 if s == "+" else -1 if s == "-" else (1 if x >> int(str(s).lstrip("~")) & 1 else -1) * (-1 if str(s)[0] == "~" else 1)
    for s in d["steps"]:
        op, a = s[0], [v[i] for i in s[1:] if isinstance(i, int)] if s[0] != "look" else []
        if op == "look": T = d["tables"][s[1]]; out, bad = sum(bit(b) * int(F(c) * 3) for b, c in zip([s[2]] + s[3], [T["top"]] + T["low"])), []
        elif op == "neg": out, bad = -a[0], []
        elif op == "dbl": out, bad = 2 * a[0], [a[0]]
        elif op == "add": out, bad = a[0] + a[1], [a[0], a[1], a[0] - a[1]]
        elif op == "sub": out, bad = a[0] - a[1], [a[0], a[1], a[0] + a[1]]
        else: out, bad = 4 * a[0] + a[1], [a[0], a[1], 2 * a[0] - a[1]]
        if any(b % n == 0 for b in bad + [out] * ("z" not in s[1:])): return True
        v.append(out)
    return False


def others(mod):
    r = random.Random(3)
    for _ in range(300):
        n = r.choice([131, 137, 181, 193, 251]); B = mod.Builder("t", "p521", {"kind": "odd", "digits": 8}, r.random() < .3)
        c = F(3 * r.randrange(n) + 1, 3)      # thirds of G are put into entries and taken out again
        T = B.table([1, 2, c])
        entry = lambda p: B.neg(B.look(T, ["~%d" % i for i in p] + ["-"])) if r.random() < .5 else B.look(T, p + ["+"])
        R = B.quadadd(entry([6, 7]), B.sub(entry([4, 5]), B.look(B.table([5 * c]), ["+"]))); e = B.look(B.table([1, 2]), [0, 1])
        B.add(B.dbl(B.dbl(B.dbl(B.dbl(R)))), B.add(B.look(B.table([4, 8]), [2, 3]), e))
        S = mod.Schedule(B.done(), n)
        assert {x for y in S.decide(256) for x in y[3]} == {x for x in range(S.lo, S.hi + 1) if exceptional(B.d, n, x)}, B.d
        d = copy.deepcopy(B.d); d["steps"][e][2:] = [0, [1]]      # two teeth exchanged: the constant of the form stays
        try: mod.Schedule(d, n).decide(4); assert False, "exchanged teeth are accepted"
        except mod.WrongResult: pass


def command(text):
    base = json.load(open(here + "/schedules/p384_adx_base.json")); bad = json.load(open(here + "/schedules/p384_ifma128_base.json"))
    B = Builder("w", "p384", {"kind": "avoid", "digits": 384, "bad": "n - 102"}); T = B.table([1 << i for i in range(6)]); R = None
    for j in range(63, -1, -1):
        e = B.look(T, list(range(6 * j, 6 * j + 6)))
        if R is not None:
            for _ in range(6): R = B.dbl(R)
        R = e if R is None else B.add(R, e)
    more = lambda *s: dict(base, steps=base["steps"] + list(s))
    files = [(base, 0), (bad, 0), (B.done(), 0), (dict(bad, **{"except": []}), 1), (dict(base, **{"except": [5]}), 1), (more(["add", 0, 4]), 1),
             (more(["lin", [], [[[3, 0], [1, 1]]]]), 0), (more(["lin", [], [[[3, 0], [-3, 4]]]]), 1)]
    with tempfile.TemporaryDirectory() as tmp:
        open(tmp + "/schedule.py", "w").write(text); open(tmp + "/exact.py", "w").write(open(here + "/exact.py").read())
        for d, want in files:
            json.dump(d, open(tmp + "/f.json", "w"))
            assert subprocess.run([sys.executable, tmp + "/schedule.py", "check", tmp + "/f.json"], capture_output=True).returncode == want, d["steps"][-1]


text = open(here + "/schedule.py").read()
others(schedule); command(text)
SEEDS = [("ok = ok and v ==", "ok = ok or v =="), ('if any(v == "outside" for _, _, v, _ in res):', "if False:"), (" and k >= self.k0", ""),
         (" or any(sum(c << p - s for c, s, m in groups if s <= p and m >> p - s & 1) % self.n for p in range(fix))", ""),
         ("s, c = int(s[1:]), -c", "s = int(s[1:])"), ('(c if s == "+" else -c), []', "c, []"), ("[(2, r), (-1, t)], ", ""),
         ("one(*a) + [[(1, a[0]), (1, a[1])]]", "one(*a)"), ("u = self.den // gcd(self.den, 1 << 64)", "u = 2")]
for a, b in SEEDS:
    assert text.count(a) == 1, a
    ns = {"__name__": "seeded"}; exec(text.replace(a, b), ns)
    try: others(type("M", (), ns)); command(text.replace(a, b)); missed.append(a)
    except (AssertionError, ValueError): pass
assert not missed, ("seeded faults not noticed", missed)
print(len(SEEDS), "faults seeded in schedule.py, all noticed")
