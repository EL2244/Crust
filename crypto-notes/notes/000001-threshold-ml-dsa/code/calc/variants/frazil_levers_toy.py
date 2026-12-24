"""The levers of proofs/frazil-levers.md on bits and at full size, under a stock verifier.

Run:  python3 frazil_levers_toy.py   (about two minutes)

Part 1 runs the circuit of a group with shared deep coins, part 2 the adders on pieces, part 3 the cut terms for y, and part 4 signs with
tables on half integers, shared coins and cut terms. In these parts gates run in the clear, with no parties, keys or locks. Part 5 runs the index first on the
parties of _moulin_tables_points.py, with real seeds, chains and locks, on ideal batches and with no other lever. The controls fail.
"""
import collections
import itertools

import _frazil_levers as FL
from _moulin_tables import *

Wire, keep, monomials, bad, rng = FL.C["Wire"], FL.C["keep"], FL.C["monomials"], [], np.random.default_rng(2)
T1, T2 = FL.table(52, FL.mpf(8) / 3, 3, True), FL.table(64, FL.mpf(8), 4, True)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def fair(n, lean=0.5): return Wire((rng.random(n) < lean).astype(np.uint8))


def rows_part(tab, k, deep, n, lean):
    """Fair bits and the index for the rows up to k, or below k, and for each bit of the magnitude the pairs (h_G, f_G). Also the product of all complements, and the value in the clear."""
    part, one = FL.shallow(tab, k), Wire(np.ones(n, np.uint8))
    rows = {G: np.array([(x, x) for x in r]) for G, r in part["deep"].items()} if deep else {G: np.array(r) for G, r in part["rows"].items()}
    d, x = [fair(n, lean) for G in rows if G <= tab["t"]], [fair(n) for _ in range(tab["idx"] - (not deep))]
    pi, mono = [one, d[0] + 1], monomials(x)
    for b in d[1:]:
        pi.append(keep([(pi[-1], b + 1)]))
    h = [pi[i] + pi[i + 1] for i in range(len(d))] + [pi[-1]] * deep
    cell, ready, pick = sum(w.v.astype(int) << i for i, w in enumerate(x)), max(w.r for w in mono.values()), fair(n)
    second = keep([(Wire((cell == 0).astype(np.uint8), ready), pick)]) if part["split"] and not deep else None      # one product for this place, which serves the split cells of all its rows
    f = lambda r, b: Wire((r[cell, 0] >> b & 1).astype(np.uint8), ready) + (second if (r[0, 0] ^ r[0, 1]) >> b & 1 else 0)      # a public sum of kept products
    level = np.array([w.v for w in h]).argmax(0)
    return [[(w, f(r, b)) for w, r in zip(h, rows.values())] for b in range(tab["idx"] + 1)], pi[-1], np.array(list(rows.values()))[level, cell, pick.v]


def group(tab, k, g, d, n, counter=True, lean=0.5):
    """Magnitudes of g places from the circuit, those of the rule in the clear, and the deep flags."""
    coins = [rows_part(tab, k, True, n, 0.5) for _ in range(d)]
    bits = [[keep(p) for p in c[0]] for c in coins]
    e, out, true, seen, flags = [Wire(np.ones(n, np.uint8))] + [Wire(np.zeros(n, np.uint8)) for _ in range(d)], [], [], np.zeros(n, int), []
    for i in range(g):
        pairs, z, plain = rows_part(tab, k, False, n, lean)
        s = [z if i == 0 else keep([(z, e[j])]) for j in range(min(i + 1, d))] if counter else [z]
        e = [e[j] + (s[j] if j < len(s) else 0) + (s[j - 1] if 0 < j <= len(s) else 0) for j in range(d + 1)] if counter else e
        out.append([keep(pairs[b] + [(s[j], bits[j][b]) for j in range(len(s))]) for b in range(tab["idx"] + 1)])
        deep = np.array([c[2] for c in coins] + [np.zeros(n, int)])[np.minimum(seen, d), np.arange(n)]
        true.append(np.where(z.v, deep, plain))
        seen += z.v
        flags.append(z.v)
    return np.array([sum(w.v.astype(int) << b for b, w in enumerate(o)) for o in out]), np.array(true), np.array(flags), max(w.r for o in out for w in o)


print("1. Shared deep coins")
for tab in (T1, T2):
    part, m = FL.shallow(tab, 17), FL.back({G - 17: r for G, r in FL.shallow(tab, 17)["deep"].items()}, tab["t"] - 17, len(tab["m"]))
    for G, x in ((G, x) for G, r in part["rows"].items() for pair in r for x in pair):
        m[x] += 2 ** (tab["bits"] - G - tab["idx"])
    check(f"t = {tab['t']}: 17 rows of {2 ** (tab['idx'] - 1)} cells, with one split cell, and the rows below them hold the masses of the table exactly", m == tab["m"] and part["split"])
    Wire.gates = 0
    got, true, flags, depth = group(tab, 17, 64, 5, 300, lean=0.16)      # a lean on the fair bits makes deep places and overflows common
    check(f"t = {tab['t']}: {Wire.gates / 64:.2f} gates a place in {depth} rounds (count {FL.gates(tab, 17, 64, 5)[0]:.2f}); the circuit meets the rule on {got.size} places, {int(flags.sum())} deep, {int((flags.sum(0) > 5).sum())} groups overflow",
          (got == true).all() and abs(Wire.gates / 64 - FL.gates(tab, 17, 64, 5)[0]) < 1e-9 and (flags.sum(0) > 5).any())
p = np.array([float(FL.mpf(x) / 2 ** T2["bits"]) for x in T2["m"]])
free = float(sum(x * x for x in FL.shallow(T2, 2)["left"]) / FL.mpf(sum(FL.shallow(T2, 2)["left"])) ** 2)
for counter in (True, False):
    got, _, flags, _ = group(T2, 2, 4, 4, 200000, counter)
    both = flags[0] & flags[1] == 1
    mass, same = np.bincount(got.ravel(), minlength=32) / got.size, (got[0][both] == got[1][both]).mean()
    fit = np.abs(mass - p).max() < 0.002
    check(f"k = 2, four places, " + ("four coins" if counter else "control, one coin for all deep places") + f": masses within {np.abs(mass - p).max():.4f}; two deep places agree in {same:.2f}, independent ones in {free:.2f}", fit and (abs(same - free) < 0.02) == counter)

print("2. Adders on pieces")


def columns(y, pieces, first, kept, opened):
    """Adds y, the pieces and the bits 'first' column by column. Gives the replies e, and the sum and the carries of the top step."""
    e, up = [], first

    def reduce(col):
        out = []
        while len(col) > 1:
            col.sort(key=lambda w: -w.r)
            a, b, c = col.pop(), col.pop(), col.pop() if col else None
            out.append(kept([(a + c, b + c)], c) if c else kept([(a, b)]))
            col.append(a + b + c if c else a + b)
        return col[0], out
    for c, bit in enumerate(y):
        col = [p[c] for p in pieces] + up
        half = len(col) % 2      # then the bit of y waits for a half adder, whose carry is this bit times a public value
        s, up = reduce(col + [bit] * (not half))
        e.append(opened(s + bit if half else s))
        up += [Wire(bit.v & (e[-1].v ^ 1), max(bit.r, e[-1].r))] * half
    return e, *reduce(up)


def adder(y, n, W, sets, drop=False, short=False, sign=None, rng=rng):
    """The value in the ring from e, the lifted carries and the pieces. Bits sent, rounds, and the reply less the known pieces."""
    r, bits = rng.integers(0, 2 ** (W - short), (sets, len(y))), lambda v: [Wire((v >> c & 1).astype(np.uint8)) for c in range(W)]
    Wire.gates = 0
    e, low, up = columns(bits(y), [bits(v) for v in r], [] if sign is None else [Wire(sign.astype(np.uint8))], keep, lambda w: Wire(w.v, w.r + 1))
    reply, kappa = sum(w.v.astype(int) << c for c, w in enumerate(e)), low.v.astype(int) + 2 * sum(u.v.astype(int) for u in up[drop:])
    return (reply + (kappa << W) - r.sum(0)) % 2 ** n, Wire.gates + W + 1 + (n - W) + len(up) * (n - W - 1), max([low.r + 1] + [w.r for w in e + up]), (reply - r[1:].sum(0)) % 2 ** W


own = np.random.default_rng(3)
for sets in (3, 4, 5):
    for n, w in ((17, 4), (16, 5)):
        y, sg = rng.integers(0, 2 ** (w + 1), 60000), rng.integers(0, 2, 60000)
        (back, sent, depth, seen), (whole, more, _, _) = adder(y, n, w + 1, sets), adder(y, n, w + 1, sets, sign=sg)
        top, less = ((((x + 2 ** (w - 1)) % 2 ** (w + 1) < 2 ** w) == y >> w).mean() for x in (seen, adder(y, n, w + 1, sets, short=True, rng=own)[3]))      # the best rule under a hidden piece of w bits
        check(f"{sets} sets, ring of {n} bits: {sent} bits in {depth} rounds (count {FL.lifts(n, w, 1, sets)}), and {more} with the sign in column 0 (count {FL.lifts(n, w, 0, sets)}); the value returns, and the reply less known pieces tells its top bit in {top:.2f} (control, "
              f"pieces one bit short: {less:.2f})", (back == y).all() and (whole == y + sg).all() and (sent, more) == (FL.lifts(n, w, 1, sets), FL.lifts(n, w, 0, sets)) and abs(top - 0.5) < 0.01 and less > 0.7)
y = rng.integers(0, 32, 60000)
check("control: with one carry dropped %.2f of the values are wrong" % (x := (adder(y, 17, 5, 4, drop=True)[0] != y).mean()), x > 0.05)
mass = np.array([float(FL.mpf(x) / 2 ** T1["bits"]) for x in T1["m"]])
for name, p, m in (("uniform values", np.full(16, 1 / 16), rng.integers(0, 16, 400000)), ("draws from the wide table", mass, rng.choice(16, 400000, p=mass / mass.sum()))):
    sg = rng.integers(0, 2, len(m))
    like = np.array([[p[(e - at) % 32 < 16].sum() for e in range(32)] for at in (16 + np.arange(16), 15 - np.arange(16))])      # the masses of a reply less the known pieces, for each sign, under a hidden piece of four bits
    x, y = ((like.argmax(0)[adder(np.where(sg, 15 - m, 16 + m), 17, 5, 4, short=short, rng=g)[3]] == sg).mean() for short, g in ((True, rng), (False, own)))
    check(f"control: with pieces one bit short the best guess of the sign from the reply is right in {x:.2f} of {name} (computed {like.max(0).sum() / 32:.3f}), and in {y:.2f} with whole pieces", x > 0.55 and abs(y - 0.5) < 0.01)


def replies(W, y, sign, pieces, masks, lie):
    """All true replies of one run, where each reply that the wires read may be false, by a rule that reads the true ones so far, in the order of this program."""
    seen, left, bits = [], list(masks), lambda v: [Wire(v >> c & 1) for c in range(W)]

    def opened(w):
        seen.append(w.v)
        return Wire(w.v ^ lie(tuple(seen)), w.r + 1)

    def kept(pairs, linear=None):
        m = left.pop()
        return opened(keep(pairs, linear) + m) + m
    kept([], columns(bits(y), [bits(v) for v in pieces], [Wire(sign)] * (sign is not None), kept, opened)[1])
    return tuple(seen), len(masks) - len(left)


for W, sets, whole in ((2, 3, 0), (2, 3, 1), (2, 4, 0), (3, 3, 0)):
    n, got = replies(W, 0, 0 if whole else None, [0] * sets, [0] * 99, lambda x: 0)[1], []
    told = []
    for short, shared in ((0, 0), (1, 0), (0, 1)):
        moved = 0
        same = [True] * sets
        for at, trial in itertools.product(range(sets), range(5)):      # at: the place of the hidden piece among the sets
            g = rng if at == sets - 1 else own
            rule, known = {}, [int(x) for x in g.integers(0, 2 ** W, sets - 1)]
            lie = lambda x: rule.setdefault(x, int(g.random() < 0.3 * bool(trial)))
            laws = [collections.Counter(replies(W, y, 1 - (y >> W - 1) if whole else None, known[:at] + [p] + known[at:], m[:shared] + m, lie)[0] for p in range(2 ** (W - short)) for m in itertools.product((0, 1), repeat=n - shared)) for y in range(2 ** W)]
            same[at] &= all(x == laws[0] for x in laws) and set(laws[0].values()) == {1} and len(laws[0]) == 2 ** (W + n)
            moved += not all(x == laws[0] for x in laws)
        got.append(sum(same)), told.append(moved)
    check(f"{W} columns, {sets} sets, {'whole' if whole else 'half'} integers, all hidden bits, false replies: the true replies are uniform for each value at {got[0]} of {sets} places of the hidden piece; "
          f"of {5 * sets} runs they depend on the value in {told[0]}, with a piece one bit short in {told[1]}, and with two places under one mask in {told[2]}", got == [sets, 0, 0] and told[0] == 0 and min(told[1:]) > 3 * sets)

print("3. Cut terms")


def cut_sum(terms, r, half=1):
    """Each term is cut to its top r bits, and the coordinator reads the sum of the digits at the middle of the cells."""
    digits = ((terms % Q) << r) // Q
    return (Q * (2 * (digits.sum(0) % 2 ** r) + half * len(terms)) + 2 ** r >> r + 1) % Q, digits


for T, r, masked, half in ((2, 8, 1, 1), (7, 8, 1, 1), (2, 6, 1, 1), (7, 8, 1, 0), (2, 8, 0, 1)):
    y, m = np.rint(rng.normal(0, 53617, (T, 400000))).astype(np.int64), masked * rng.integers(0, Q, (T, 400000))      # m: the weighted point of the mask less the pad
    e, digits = cut_sum(y - m, r, half)
    err, cell = centre((m.sum(0) + e - y.sum(0)) % Q, Q), Q / 2 ** r
    lean, flat = abs(np.corrcoef(centre(digits[0], 2 ** r), y[0])[0, 1]), np.bincount(digits[0], minlength=2 ** r).std() / sqrt(400000 / 2 ** r)
    holds = abs(err.std() / (cell * sqrt(T / 12)) - 1) < 0.005 and abs(err.mean()) < 0.01 * cell and abs(err).max() <= T * cell / 2 + 1 and abs(np.corrcoef(err, y.sum(0))[0, 1]) < 0.01 and lean < 0.01 and flat < 1.3
    check(("" if masked and half else "control, with no half cell for a term: " if masked else "control, with no mask and no pad: ") + f"{T} terms cut to {r} bits: the error has mean {err.mean() / cell:.2f} and deviation {err.std() / cell:.3f} cells (rule {sqrt(T / 12):.3f}); "
          f"digits have correlation {lean:.2f} with the noise and {flat:.1f} of the spread of uniform ones", holds == bool(masked and half))
for r in (8, 6, 5, 4):
    y, m = np.rint(rng.normal(0, 93017 / sqrt(2), (2, 1280 * 1000))).astype(np.int64), rng.integers(0, Q, (2, 1280 * 1000))
    got, want = (abs(centre((m.sum(0) + cut_sum(y - m, r)[0]) % Q, Q)).reshape(-1, 1280).max(1) < 2 ** 19 - 196).mean(), (1 - FL.beyond(93017, 2, r)) ** 1280
    check(("control: " if r == 4 else "") + f"two terms of {r} bits beside a deviation of 93,017: {got:.3f} of 1,000 vectors lie in the box, and {want:.3f} in the model", abs(got - want) < 0.03 and (got > 0.9) == (r > 4))
exec((HERE.parent / "variants" / "_frazil_levers_sign.py").read_text())
sys.exit(1 if bad else 0)
