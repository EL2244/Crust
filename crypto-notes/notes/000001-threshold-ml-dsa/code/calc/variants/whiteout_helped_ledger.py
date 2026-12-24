"""Helped Whiteout: the merged ledger under restarts, forks, partial deals and false entries, beside controls that drop one rule.

Run: python3 whiteout_helped_ledger.py
One root. In the first setting the peak is 1 and a place leaks 0 or 1; in the others the unit is one mean challenge.
"""
import random
import sys
from math import log2
from statistics import NormalDist

import numpy as np

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)


class Proc:
    def __init__(s, party, led, at): s.party, s.U, s.O, s.at, s.n, s.tok, s.live = party, led[0], set(led[1]), at, None, {}, True


def events(seed, rule, H, h, cap=6):
    """H honest parties, h of them in each batch. A state of a disk is (ledger, parent, batch dealt). Returns whether the premise held, and the leak over the cap."""
    r = random.Random(seed); steps, forks, fresh = r.choice((60, 120, 200)), r.choice((0, .01, .03, .06)), r.choice((.01, .04, .1))
    disk = {i: [((0, frozenset()), None, None)] for i in range(H)}; head = {i: 0 for i in range(H)}
    procs = [Proc(i, (0, ()), 0) for i in range(H)]; reqs, tau, rep = {}, {}, {}
    def write(p, b=None):
        if head[p.party] != p.at: p.live = False; p.tok = {}; p.n = None; return False      # the disk holds another state, so the process ends
        disk[p.party].append(((p.U, frozenset(p.O)), p.at, b)); p.at = head[p.party] = len(disk[p.party]) - 1; return True
    for t in range(steps):
        x = r.random()
        if x < forks + fresh:
            i = r.randrange(H)
            if x < forks: head[i] = r.randrange(len(disk[i]))                               # the disk is set to any state that was ever written
            procs.append(Proc(i, disk[i][head[i]][0], head[i]))
        elif x < .40:
            ps = [r.choice(([p for p in procs if p.party == i and p.live] or [None])[-r.choice((1, 1, 2)):]) for i in r.sample(range(H), h)]
            if None in ps: continue
            for p in ps:
                if p.n is None or r.random() < .8: p.n = (t, p.party)
            S = frozenset(p.party for p in r.sample(ps, r.choice((1, 1, h))))
            O = set().union(*[p.O for p in ps]) if rule != "open batches do not merge" else set()
            O |= {(b, frozenset(), 0) for b in reqs if r.random() < .5}                     # false triples
            reqs[t] = dict(ps=ps, n={p.party: p.n for p in ps}, U=max(p.U for p in ps) - (r.random() < .1), O=O, S=S, K=r.choice((1, 1, 2)), done={}, age=max(p.n[0] for p in ps)); tau[t] = 0
        elif x < .70 and reqs:
            b = r.choice(list(reqs)[-2:]); q = reqs[b]
            for p in r.sample(q["ps"], r.choice((1, h, h, h))):
                if not p.live or p.n != q["n"][p.party] or q["U"] < p.U or (rule != "open batches do not merge" and not q["O"] >= p.O): continue
                p.n = None; O = q["O"] | {(b, q["S"], q["K"])} | (p.O if rule == "open batches do not merge" else set())
                if q["U"] + sum(e[2] for e in O) > cap: continue
                p.U, p.O = q["U"], set(O)
                if write(p, b):
                    q["done"][p.party] = (p, p.at)
                    if p.party in q["S"]: p.tok[b] = [q["K"], 0]
        elif x < .85:
            for b, q in reqs.items():
                if len(q["done"]) == h and all(q["done"][i][0].tok.get(b, [0])[0] for i in q["S"]):
                    for i in q["S"]: q["done"][i][0].tok[b][0] -= 1; q["done"][i][0].tok[b][1] += 1
                    tau[b] += 1
        else:
            for b, q in reqs.items():
                if r.random() < .5: continue
                for i in q["S"]:
                    p = q["done"].get(i, (None,))[0]
                    if rule == "any process reports" and any(z.party == i and z is not p and any(e[0] == b for e in z.O) for z in procs): rep[b, i] = 0
                    elif p and b in p.tok and r.random() < .7: rep.setdefault((b, i), p.tok.pop(b)[1])
                for p in procs:
                    mine = [e for e in p.O if e[0] == b]
                    if not p.live or not mine or r.random() < .3: continue
                    got = [rep[b, i] for i in q["S"] if (b, i) in rep]
                    if rule == "the coordinator names the signers": add, out = 0, mine
                    elif rule == "batches are kept by name alone": add, out = min(e[2] for e in mine), mine
                    else:
                        true = (b, q["S"], q["K"]); add, out = 0, [e for e in mine if e != true]
                        if true in mine and got: add, out = min(got), mine                  # one honest report among f + 1
                        elif true in mine and r.random() < .2: add, out = q["K"], mine
                    if out: p.U += add; p.O -= set(out); write(p)
    dealt = sorted((b for b, q in reqs.items() if len(q["done"]) == h), key=lambda b: (reqs[b]["age"], b))
    def line(i, k, a):
        while k is not None:
            if disk[i][k][2] == a: return True
            k = disk[i][k][1]
        return False
    held = all(any(line(i, at, a) for i, (p, at) in reqs[b]["done"].items()) for a, b in zip(dealt, dealt[1:]))
    return held, sum(tau.values()) / cap


for rule in ("all rules", "the coordinator names the signers", "any process reports", "batches are kept by name alone", "open batches do not merge"):
    runs = [events(s, rule, H, h) for H, h in ((1, 1), (2, 2), (3, 3), (3, 2), (4, 3)) for s in range(1500 if rule == "all rules" else 400)]
    good, bad = [x for ok, x in runs if ok], [x for ok, x in runs if not ok]
    print(f"{rule}: the premise holds in {len(good):,} of {len(runs):,} runs, worst leak {max(good):.2f} of the cap ({sum(x == 1 for x in good):,} at the cap); where it fails, {max(bad):.2f}")
    check("the cap holds under the premise, is met, and is passed without it" if rule == "all rules" else "control: the cap is passed under the premise", max(good) == 1 and max(bad) > 1 if rule == "all rules" else max(good) > 1)


def makers(N, f, m, g, cap=2000, K=8, P=13):
    """m makers for each batch. The adversary meets the last makers as little as it can, and restores up to g of those that it meets."""
    r = random.Random(1); H, h = list(range(N - f)), m - f; cur = {i: 0.0 for i in H}; last, leak, stuck = H[:h], 0, 0
    for b in range(3000):
        out = [i for i in H if i not in last]; r.shuffle(out); out.sort(key=lambda i: cur[i]); met = r.sample(last, max(0, h - len(out))); grp = out[:h] + met
        if not stuck:
            for i in (met + sorted(out[:h], key=lambda i: -cur[i]))[:g]: cur[i] = 0.0
        U = max(cur[i] for i in grp)
        if U + K * P > cap:
            stuck += 1
            if stuck > 50: break
            continue
        t = sum(min(P, r.expovariate(1)) for _ in range(K)); leak += t; stuck = 0; last = grp
        for i in grp: cur[i] = U + t
    return leak / cap
cells = [(5, 2, 5, 2), (5, 2, 5, 3), (5, 2, 4, 0), (5, 2, 3, 0), (5, 2, 4, 1), (7, 2, 5, 0), (7, 2, 4, 0), (7, 2, 6, 2), (7, 2, 6, 3), (25, 16, 21, 0), (25, 16, 20, 0), (25, 8, 17, 0), (25, 8, 16, 0), (25, 8, 21, 8), (25, 16, 25, 8), (25, 16, 25, 9)]
res = [(2 * m - N - f - g, makers(N, f, m, g)) for N, f, m, g in cells]
for c, (d, x) in zip(cells, res): print("N, f, makers, disks set back between two batches:", c, f"2m - N - f - g = {d}, leak {x:.2f} of the cap")
check("the cap holds where 2m > N + f + g", all(x <= 1 for d, x in res if d > 0))
check("control: it is passed one step below", all(x > 1.5 for d, x in res if d <= 0))

# Three schedules that sound harmless, at 13 of 25 on rung 2: forks and rolling restores break the premise, and missed reports shorten the life. CAP is the life in signatures plus the reserve, 3% below the ledger's cap of 93,974
CAP, P, K = 89231 + 2 * 64 * 13, 13, 64
class L:
    def __init__(s, U=0, O=()): s.U, s.O = U, set(O)
    def copy(s): return L(s.U, s.O)
def deal(ls, b):
    U, O = max(l.U for l in ls), set().union(*[l.O for l in ls]) | {b}
    if U + P * K * len(O) > CAP: return False
    for l in ls: l.U, l.O = U, set(O)
    return True
def run(ls, start, most=10**9):
    n = 0
    while n < most and deal(ls, (start, n)):
        for l in ls: l.U += K; l.O.discard((start, n))
        n += 1
    return n * K
ls, leak = [[L()] for _ in range(13)], 0
for i in range(13):
    ls[i].append(ls[i][0].copy())
    for k in range(5): leak += run([x[k % len(x)] for x in ls], ("a", i, k), 1)
x = (leak + run([y[0] for y in ls], 1) + run([y[1] for y in ls], 2)) / CAP
print(f"13 forks at 13 different times, all copies live: leak {x:.2f} of the cap"); check("forks add up", x > 1.9)
def rolling(wait):
    ls = [L() for _ in range(13)]; old = [l.copy() for l in ls]; leak = 0
    for life in range(5):
        leak += run(ls, life, 1300)
        for i in range(13):
            ls[i] = old[i].copy()
            if wait: ls[i].U, ls[i].O = max(l.U for l in ls), set().union(*[l.O for l in ls])
            else: deal([ls[i]], ("made up", life, i)); ls[i].U += P * K; ls[i].O = set()
    return leak / CAP
a, b = rolling(False), rolling(True)
print(f"one disk restored at a time, each with a request that only it deals: leak {a:.2f}; if each first learns the ledger of all: {b:.2f}"); check("rolling restores pass the cap, and the control does not", a > 4 and b <= 1)
def dealt(miss, seed, wait=False):
    """Batches that 25 parties deal. A refused Deal is tried again after more reports have come, and the key ends when no batch is open."""
    r = random.Random(seed); ls = [L() for _ in range(25)]; n = 0
    while True:
        if not (wait and any(l.O for l in ls)) and deal(ls, n): n += 1
        elif not any(l.O for l in ls): return n
        for l in ls:
            for b in list(l.O):
                if r.random() >= miss: l.U += K; l.O.discard(b)
base, gap = dealt(0, 0), []
for miss in (.002, .01, .03):
    x, y = 100 * (1 - sum(dealt(miss, s) for s in range(100)) / 100 / base), 100 * (1 - (1 - miss)**25); gap.append(abs(x - y))
    print(f"each of 25 parties misses a report before the next Hello with chance {miss}: the life falls by {x:.1f}% in the mean of 100 runs, and one of them misses with chance {y:.1f}%")
check("the life falls by the chance that one party misses, within a point", max(gap) < 1)
check("control: if the next Hello waits for all reports, the life stays", dealt(.03, 0, True) == base)

err = .5 / NormalDist().inv_cdf(1 - .25 / 1536)
print("with no count, rounding the least-squares estimate reads all of s2 after", ", ".join(f"2^{log2((w / err)**2 / 49):.1f}" for w in (3587 * 3, 3587 * 13**.5, 18000 * (2 / 3)**.5)), "sessions at 17 of 25, 13 of 25 and 2 of 3")

# A process that is copied after Hello, and deals as the one honest signer in each copy
R = np.exp(1j * np.pi * np.outer(2 * np.arange(128) + 1, np.arange(256)) / 256); r = np.random.default_rng(3); sig = 3587; sv = R @ r.normal(0, 64, 256); out = {}
def ball():
    c = np.zeros(256); c[r.choice(256, 49, replace=False)] = r.choice([-1, 1], 49); return R @ c
for m in (1, 2, 4):
    num, den = np.zeros(128, complex), np.zeros(128); C = np.linalg.inv(np.eye(m) + 12 * np.ones((m, m)))
    for k in range(1500):
        c = np.array([ball() for _ in range(m)]); x = c * sv + R @ r.normal(0, sig * 12**.5, 256) + (R @ r.normal(0, sig, (256, m))).T
        num += np.einsum("ar,ab,br->r", c.conj(), C, x); den += np.einsum("ar,ab,br->r", c.conj(), C, c).real
    out[m] = 13 * sig**2 / (49 * 1500) / ((abs(num / den - sv)**2).mean() / 256); print(f"{m} copies of a process after Hello: the leak is {out[m]:.1f} times the charge")
check("one copy more leaks ten times the charge, and none leaks the charge (control)", out[2] > 8 and .7 < out[1] < 1.4)
print(f"\n{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
