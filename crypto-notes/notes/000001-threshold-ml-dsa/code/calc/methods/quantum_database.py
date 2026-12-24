#!/usr/bin/env python3
"""python3 code/calc/methods/quantum_database.py

The circuit of proofs/quantum-database.md. Part A builds one extraction gate by gate, runs it on all small
buckets and counts gates and depth. Part B plays a whole pull and push, and a level that sorts, on records. Part C prints the rates."""
import itertools
import sys
from math import log2

from _database_costs import B, FP, K, LAM, MORE, ROWS, add, costs, error, extract_depth, overflow, p_b, per_place, per_slot, rate, up

bad = 0


def check(name, ok):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name)


# Part A. A gate is a tuple of wires, the last is the target: X, CNOT or Toffoli.
COST = {1: 1, 2: 1, 3: 15}


class Bucket:
    """Wires of one bucket and one place, and the gates of one extraction."""

    def __init__(self, B, b, w, v, drop=None):
        self.n = 0
        new = lambda k: [self.wire() for _ in range(k)]
        self.slot = [new(1 + b + w + v) for _ in range(B)]  # present, fingerprint, name, value
        self.reg, self.used, self.u, self.name = new(1 + b + w + v), self.wire(), new(b), new(w)
        found, z = self.wire(), self.wire()
        c, g, t = new(B), new(B), new(B)
        d, ge, eq = ([new(k) for _ in range(B)] for k in (b, b + 1, b + 1))
        fp = lambda s: self.slot[s][1:1 + b]
        diff = [(x, d[s][i]) for s in range(B) for i in range(b) for x in (fp(s)[i], self.u[i])]

        def chain(s, both):  # ge[s][b] = [f >= u], from the lowest bit; eq[s][b] = [f = u]
            out = [(ge[s][0],)] + ([(eq[s][0],)] if both else [])
            for i in range(b):
                out += [(fp(s)[i], ge[s][i]), (d[s][i], ge[s][i], ge[s][i + 1]), (fp(s)[i], ge[s][i]), (ge[s][i], ge[s][i + 1])]
                if both:
                    out += [(d[s][i],), (d[s][i], eq[s][i], eq[s][i + 1]), (d[s][i],)]
            return out

        def around(make, use):
            return make + use + make[::-1]

        p = lambda s: self.slot[s][0]
        tests = [(eq[s][b], p(s), t[s]) for s in range(B)] + [(t[s], z) for s in range(B)]
        hit = [(z, found)] if drop == "used" else [(z, self.used, found)]
        G = around(diff + [x for s in range(B) for x in chain(s, True)],
                   [(p(s), ge[s][b], c[s]) for s in range(B)] + around(tests, hit))
        swaps = [x for s in reversed(range(B)) for a, r in zip(self.slot[s], self.reg) for x in ((r, a), (g[s], a, r), (r, a))]
        G += around([(found, c[s], g[s]) for s in range(B)], swaps)
        G += around(diff + [x for s in range(B) for x in chain(s, False)], [(p(s), ge[s][b], c[s]) for s in range(B)])
        if drop != "blank":  # t[s] = slot s is the first blank one
            first = [(p(0), t[0]), (t[0],)] + [x for s in range(1, B) for x in ((p(s),), (p(s), p(s - 1), t[s]), (p(s),))]
            G += around(first, [(found, t[s], c[s]) for s in range(B)])
        G += [(self.reg[0], found)]
        G += [(self.reg[0], a, r) for a, r in zip(self.u + self.name, self.reg[1:])]
        self.gates = G

    def wire(self):
        self.n += 1
        return self.n - 1


def run(gates, s):
    for q in gates:
        if all(s[x] for x in q[:-1]):
            s[q[-1]] ^= 1


def depth(gates, n):
    at = [0] * n
    for q in gates:
        e = max(at[x] for x in q) + COST[len(q)]
        for x in q:
            at[x] = e
    return max(at)


bits = lambda x, k: [x >> i & 1 for i in range(k)]


def extraction(B, b, w, v, drop=None):
    K, wrong, cases = Bucket(B, b, w, v, drop), 0, 0

    def state(items, used, u, cell):
        s = [0] * K.n
        for wires, f in zip(K.slot, sorted(items)):
            for x, y in zip(wires, [1] + bits(f, b) + bits((3 * f + 1) % 2**w, w) + bits(items[f], v)):
                s[x] = y
        s[K.used] = used
        for x, y in zip(K.u + K.name, bits(u, b) + bits((3 * u + 1) % 2**w if used else 0, w)):
            s[x] = y
        if cell is not None:
            s[K.reg[0]] = 1
            for x, y in zip(K.reg[1 + b + w:], bits(cell, v)):
                s[x] = y
        return s

    for k in range(B + 1):
        for fs in itertools.combinations(range(2**b), k):
            items = {f: (5 * f + 2) % 2**v for f in fs}
            for used, u in [(0, 0)] + [(1, u) for u in range(2**b)]:
                s, rest = state(items, used, u, None), dict(items)
                cell = rest.pop(u) if used and u in rest else None
                run(K.gates, s)
                ok = s == state(rest, used, u, cell)
                run(K.gates[::-1], s)
                cases, wrong = cases + 1, wrong + (not ok or s != state(items, used, u, None))
    return cases, wrong


print("A. One extraction, gate by gate")
for size in ((1, 2, 2, 2), (3, 3, 3, 2), (4, 3, 3, 2)):
    n, w = extraction(*size)
    check(f"slots, fingerprint, name, value {size}: {n} buckets, wrong {w}", w == 0)
for drop in ("blank", "used"):
    n, w = extraction(3, 3, 3, 2, drop)
    check(f"control, no term for '{drop}': wrong {w} of {n}", w > 0)
for s, b, w, v in ((1, 2, 2, 2), (7, 5, 9, 4), (40, 24, 100, 60), (200, 12, 30, 20), (12, 64, 900, 64)):
    one, W = Bucket(s, b, w, v), 1 + b + w + v
    gates, deep = sum(COST[len(q)] for q in one.gates), depth(one.gates, one.n)
    most_gates, most_depth = s * per_slot(b, W) + per_place(b, w), extract_depth(s, b, W)
    check(f"slots, fingerprint, name, value {s, b, w, v}: gates {gates} <= {most_gates}, depth {deep} <= {most_depth}", gates <= most_gates and deep <= most_depth)


# Part B. Records, and Batcher's networks with one stored bit for each comparator.
def merge_net(a, b):
    if not a or not b:
        return [], a + b
    if len(a) == len(b) == 1:
        return [(a[0], b[0])], a + b
    (c1, e), (c2, o) = merge_net(a[0::2], b[0::2]), merge_net(a[1::2], b[1::2])
    out, cs, i = [e[0]], c1 + c2, 0
    while i < len(o) and i + 1 < len(e):
        cs.append((o[i], e[i + 1]))
        out += [o[i], e[i + 1]]
        i += 1
    return cs, out + o[i:] + e[i + 1:]


def sort_net(a):
    if len(a) <= 1:
        return [], a
    (c1, x), (c2, y) = sort_net(a[:len(a) // 2]), sort_net(a[len(a) // 2:])
    c3, z = merge_net(x, y)
    return c1 + c2 + c3, z


def forward(L, cs, key):
    out = []
    for i, j in cs:
        out.append(key(L[i]) > key(L[j]))
        if out[-1]:
            L[i], L[j] = L[j], L[i]
    return out


def backward(L, cs, kept, key):  # the number of stored bits that stay set
    left = 0
    for (i, j), t in zip(cs[::-1], kept[::-1]):
        if t:
            L[i], L[j] = L[j], L[i]
        left += t ^ (key(L[i]) > key(L[j]))
    return left


def meet(P, H, act):
    L, key = P + H, lambda r: r["key"]
    cs, out = merge_net(list(range(len(P))), list(range(len(P), len(L))))
    kept = forward(L, cs, key)
    for a, b in zip(out, out[1:]):
        if L[a]["key"][2] == 0 and L[b]["key"][2] == 1 and L[a]["key"][:2] == L[b]["key"][:2]:
            act(L[a], L[b])
    return backward(L, cs, kept, key)


def take(bucket, place, back):  # part A, on records; False where its premises fail
    u, cell = place["u"], place["cell"]
    if not place["used"]:
        return True
    if not back:
        place["cell"] = bucket[0].pop(u, None)
        return cell is None
    if cell is not None:
        bucket[0][u] = cell
    place["cell"] = None
    return len(bucket[0]) <= bucket[1]


def sublayer(D, slots, new, home, B, Bq, drop):
    T = [[{x: D[x] for x in D if home[x] == j}, B] for j in range(max(home) + 1)]
    P = [dict(key=(j, r, 0), used=0, u=0, cell=None) for j in range(len(T)) for r in range(1, Bq + 1)]
    H = [dict(on=e, u=x, i=i, y=0, cell=None) for i, (e, x) in enumerate(slots)]
    skey = lambda h: (1 - h["on"], home[h["u"]], h["u"])
    cs, order = sort_net(list(range(len(H))))
    kept = forward(H, cs, skey)
    S, prev, rank, wrong = [H[i] for i in order], None, 0, 0
    for h in S:
        first = h["on"] and (drop == "first" or prev is None or prev["u"] != h["u"])
        if first:
            rank = rank + 1 if prev and home[prev["u"]] == home[h["u"]] and drop != "rank" else 1
        h["key"], prev = ((home[h["u"]], rank, 1 if first else 2) if h["on"] else (99, 0, 2)), h if h["on"] else prev

    def give(p, h):
        p["used"] ^= 1
        p["u"] ^= h["u"]

    def trade(p, h):
        p["cell"], h["cell"] = h["cell"], p["cell"]

    wrong += meet(P, S, give) + sum(not take(T[p["key"][0]], p, False) for p in P) + meet(P, S, trade)
    for h in S:  # here the cell is turned, read and turned back
        if h["key"][2] == 1:
            wrong += h["cell"] != D.get(h["u"])
            h["cell"] = last = new[h["u"]]
        if h["on"]:
            h["y"] ^= last or 0
    wrong += meet(P, S, trade) + sum(not take(T[p["key"][0]], p, True) for p in P[::-1]) + meet(P, S, give)
    wrong += backward(H, cs, kept, skey)
    want = {x: c for x, c in {**D, **{x: new[x] for e, x in slots if e}}.items() if c is not None}
    wrong += {x: c for t in T for x, c in t[0].items()} != want or any(home[x] != j for j, t in enumerate(T) for x in t[0])
    wrong += any(p["used"] or p["u"] or p["cell"] is not None for p in P)
    return wrong + any(h["i"] != i or h["cell"] is not None or h["y"] != ((new[h["u"]] or 0) if h["on"] else 0) for i, h in enumerate(H))


def sublayers(drop=None, good=True, most=3):
    n = wrong = 0
    for home, B, Bq in (([0, 1, 0, 0, 1], 3, 2), ([1, 0, 0, 1, 2], 2, 2), ([0, 0, 0, 1, 0], 3, 2)):
        for held in itertools.product((0, 1), repeat=5):
            D = {x: 1 + x % 2 for x in range(5) if held[x]}
            for k in range(1, most + 1):
                for slots in itertools.product([(1, x) for x in range(5)] + [(0, 1)], repeat=k):
                    U = {x for e, x in slots if e}
                    load = lambda A: max([sum(home[x] == j for x in A) for j in set(home)])
                    named = {x for x in set(D) | U if home[x] in {home[y] for y in U}}
                    if load(D) > B or (load(named) <= B and load(U) <= Bq) != good:
                        continue
                    for fill in itertools.product((None, 3), repeat=len(U)):
                        n, wrong = n + 1, wrong + (sublayer(D, slots, dict(zip(sorted(U), fill)), home, B, Bq, drop) > 0)
    return n, wrong


print("\nB. Pull and push, on records")
n, w = sublayers()
check(f"good states: {n}, wrong {w}", w == 0)
for name, (n, w) in (("repeats marked first", sublayers("first", most=2)), ("each rank 1", sublayers("rank", most=2)), ("states that are not good", sublayers(good=False, most=2))):
    check(f"control, {name}: wrong {w} of {n}", w > 0)


def layers(cs):
    at = {}
    for i, j in cs:
        at[i] = at[j] = max(at.get(i, 0), at.get(j, 0)) + 1
    return max(at.values(), default=0)


ok = True
for m in range(1, 41):
    cs = sort_net(list(range(m)))[0]
    ok &= len(cs) <= m * up(m) * (up(m) + 3) / 4 and layers(cs) <= up(m) * (up(m) + 1) / 2
    for k in range(1, m + 1):
        cs, out = merge_net(list(range(m)), list(range(m, m + k)))
        ok &= len(cs) <= (m + k) * up(k) / 2 + m and layers(cs) <= up(m) + 1
        if m < 10:
            for i, j in itertools.product(range(m + 1), range(k + 1)):
                L = [0] * i + [1] * (m - i) + [0] * j + [1] * (k - j)
                forward(L, cs, lambda z: z)
                ok &= [L[x] for x in out] == sorted(L)
check("sizes and depths of the networks up to 40 records; the merge sorts all inputs of zeros and ones up to 9", ok)



def hand_on(named, cards):
    """One run of the circuit that reads a table: each present slot gets (1, the greatest named mark at or under its own) added."""
    key = lambda r: r["key"]
    cs, order = sort_net(list(range(len(cards))))
    kept = forward(cards, cs, key)
    m = len(named)
    L = [dict(key=(0, x, 0)) for x in sorted(named)] + [cards[i] for i in order]
    ms, out = merge_net(list(range(m)), list(range(m, len(L))))
    merged, last = forward(L, ms, key), 0
    for r in (L[i] for i in out):
        if r["key"][2] == 0:
            last = 8 + r["key"][1]
        elif r["key"][0] == 0:
            r["y"] ^= last
    return backward(L, ms, merged, key) + backward(cards, cs, kept, key)


def sorted_levels(equal=True):
    n = wrong = 0
    for named in (s for k in (1, 2, 3) for s in itertools.combinations(range(5), k)):
        for slots in (s for k in range(1, len(named) + 1) for s in itertools.product(itertools.product((0, 1), range(5)), repeat=k)):
            cards = [dict(key=(1 - e, x, 1), y=0, i=i) for i, (e, x) in enumerate(slots)]
            left = hand_on(named, cards)
            bits = [r["y"] == 8 + r["key"][1] if equal else r["y"] > 0 for r in cards]
            left += hand_on(named, cards) + any(r["y"] or r["i"] != i for i, r in enumerate(cards))
            n, wrong = n + 1, wrong + (left > 0 or bits != [e == 1 and x in named for e, x in slots])
    return n, wrong


n, w = sorted_levels()
check(f"a level that sorts, on groups of slots: {n}, wrong {w}", w == 0)
n, w = sorted_levels(False)
check(f"control, no test of equality: wrong {w} of {n}", w > 0)

# Part C.
print(f"\nC. load {LAM}, slots {B}, fingerprint {FP}, independence {K}: overflow 2^{overflow:.1f}, one bucket fails with 2^{p_b:.1f}")
check("one bucket fails with chance under 2^-360", p_b < -360)
ENTRIES = ((1536, 960), (32768, 512), (64784, 512), (2**20, 512))
print("cap on layers; j, places; error^2 / M; then for each entry (w, v): rate, slot, recorded call, depth of a sub-layer, depth of a call")
for cap in ROWS:
    print(f"2^{cap}; {ROWS[cap]}; 2^{error(cap):.2f}; added sub-layers 2^{costs(cap, 1, 1, 190)['d0']:.2f}")
    for w, v in ENTRIES:
        k = costs(cap, w, v, 190)
        print(f"   {w, v}: {rate(cap, w, v):.3f}, {k['slot']:.1f}, {k['call']:.1f}, {k['deep']:.1f}, {k['calldeep']:.1f}")
check("the term for sub-layers has a square under M 2^-195", all(error(c) < -195 for c in ROWS))


def under(f, slope, start):  # f is the logarithm of a function that is affine in w and v
    z, big = 2**f(0, 0), 2**24
    return z <= start and (2**f(big, 0) - z) / big <= slope and (2**f(0, big) - z) / big <= slope


def grows(cap, q, w, v, row=None):
    k = costs(cap, w, v, add(q, 0), row)
    return add(k["c"] + add(q, 0, 12) + min(q, add(cap, k["d0"])), k["slot"] + q) - q - cap


DEEP = [c for c in ROWS if c >= 30]
check("rate <= 720 (w + v) + 2,200,000 at each cap from 2^30 and each Q", all(under(lambda w, v: grows(c, q, w, v), 720, 2.2e6) for c in DEEP for q in range(191)))
check("rate <= 1,050 (w + v) + 3,200,000 at the cap 2^24", all(under(lambda w, v: grows(24, q, w, v), 1050, 3.2e6) for q in range(191)))
print(f"2^30 with more places; {MORE}; 2^{error(30, MORE):.2f}; rates", *(f"{rate(30, w, v, MORE):.3f}" for w, v in ENTRIES[:3]))
more = lambda slope, start: all(under(lambda w, v: grows(30, q, w, v, MORE), slope, start) for q in range(191))
check("with more places, rate <= 820 (w + v) + 2,500,000; control: it exceeds 720 (w + v) + 2,200,000", more(820, 2.5e6) and not more(720, 2.2e6))
for name, key, slope, start in (("slot", "slot", 18.2, 36), ("call", "call", 17.6, 32), ("depth of a sub-layer", "deep", 10.4, 25.8), ("depth of a call", "calldeep", 7, 20.3)):
    check(f"{name} <= 2^{start} + 2^{slope} (w + v)", all(under(lambda w, v: costs(c, w, v, 191, row)[key], 2**slope, 2**start) for c, row in [*ROWS.items(), (30, MORE)]))
check("depth of a sub-layer <= 2^25.5 + 2^10 (w + v) from the cap 2^30, with the fewest places", all(under(lambda w, v: costs(c, w, v, 191)["deep"], 2**10, 2**25.5) for c in DEEP))
check("placing: 2 * 192 * 448 * 40 <= 2^22.8 gates, and depth <= 2 w + 2^22.7", 2 * 192 * 448 * 40 <= 2**22.8 and 2 * (3072 + up(K) * 36 * 1024) + 2 * 192 * 896 * 17 <= 2**22.7)
print("least C = rate + 1.7 at the caps 2^30 and 2^54, and at 2^24 and 2^48:")
for bits_in in (1984, 4688, 32768, 36624, 37536, 49008, 64784, 76288):
    print(f"   {bits_in + 512} bits:", *(f"{rate(c, bits_in, 512) + 1.7:.3f}" for c in (30, 54, 24, 48)))
print("largest entry, in bits, that C = 27.51, 27.11 and 26.7 serve at 2^30:", *(max(t for t in range(1024, 90000, 256) if rate(30, t - 512, 512) + 1.7 <= c) for c in (27.51, 27.11, 26.7)))
print("the same for C = 27.11 and 26.73, with more places:", *(max(t for t in range(1024, 90000, 256) if rate(30, t - 512, 512, MORE) + 1.7 <= c) for c in (27.11, 26.73)),
      f"; these raise C by at most {max(rate(30, w, 512, MORE) - rate(30, w, 512) for w in range(1984, 76289, 2752)):.3f} on entries of 2,496 to 76,800 bits")
print("two tables at 2^30, entries of 74,219 and 1,167 bits: C =", f"{add(rate(30, 74219 - 512, 512), rate(30, 1167 - 512, 512)) + 1.7:.2f}")
print("squares of the other terms at n = 2^100, R = l = 2^90, M = 2^191:", f"{2 + 200 - 360} {2 + 181 - 360} {2 + 191 - 360}, at p = 2^-360")
col = lambda q, d, n: 2 + 2 * add(log2(3.1416) + (1 + d + q) / 2, 1.5 + n) + add(q, n) - 512
print("square of the term for equal marks of 64 bytes, n = 2^100: at Q = 1, and at Q = 2^128 and 2^171 in 2^54 layers:", f"{col(0, 0, 100):.1f} {col(128, 54, 100):.1f} {col(171, 54, 100):.1f}")
rho = up(B + 1)
most = lambda cap, w, v, tau: int((2**costs(cap, w, v, 0)["c"] * LAM / B - 32 * rho) / (64 * tau + 2))
print("marks of 1,024 bits that one level can compare at the gates of a sub-layer, caps 2^30 and 2^54:", *(f"{most(30, w, v, 1024)}, {most(54, w, v, 1024)};" for w, v in ENTRIES[:3]))
print("gates for one found entry, marks of 1,024 bits, 16 marks a level:", *(f"{log2(B * (16 * (64 * 1024 + 2) + 16 * (w + 1024) + 100 * rho)):.1f}" for w, v in ENTRIES[:3]))


def sorts(marks, tau):
    """t_1 of Lemma 2 in proofs/aggregate-quantum.md for 2^marks keys of tau bits and values of tau + 1 bits, and g_S."""
    v = tau + 1
    t0 = 102 * (tau + 2) + 19 * (tau + v + 2)
    t1 = (marks + 2) * t0 + 130 * (v + 2) + 2 * tau
    return t1, 2 * (2 * t1 + marks * (marks + 3) / 2 * t0 + 212 * tau + 8 * v) + 40 * (tau + 1)


print("a level that sorts: gates for each entry, as sub-layers on entries of 8 kB at the caps 2^30 and 2^54, and gates for each mark")
for tau, marks in ((1024, 25), (1024, 80), (2048, 80)):
    t1, g = sorts(marks, tau)
    each = log2(B / LAM * (g + 32 * rho))
    print(f"   2^{marks} marks of {tau} bits: {each:.2f};", *(f"{2**(each - costs(c, 64784, 512, 0)['c']):.1f}" for c in (30, 54)), f"; {log2(3 * t1 + B * (16 * (64784 + tau) + 100 * rho)):.2f}")
print("gates for each entry of 2^25 marks of 1,024 bits by comparison with each:", f"{log2(B / LAM * (64 * 1024 + 2)) + 25:.2f}")
sys.exit(1 if bad else 0)
