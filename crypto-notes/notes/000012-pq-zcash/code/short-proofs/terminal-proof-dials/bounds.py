"""Evaluates the bounds of Sections 0, 2, 4, 5, 7 and 8 at the terminal's shapes."""
from functools import lru_cache
from itertools import product
from math import ceil, comb, log2, sqrt
from pathlib import Path

CODE = Path(__file__).resolve().parents[2]
UNTAGGED = CODE / "short-proofs/recursive-backend-block-proof/shapes"
TAGGED = CODE / "zero-knowledge/hidden-proof-layers/shapes"

THETA = 64        # a live rerun brings j new columns except with probability 1/THETA
MESSAGES = 60     # hashed messages in a layer, w_d
WORK = 2**126.6   # expected time per unit of probability of a collision, W
LISTS = 2**31     # statements to extract, n_s
BELOW = 2**-124   # charged for each unit of the simulator's extra time
PAYMENTS = 100 * 50 * 365.25 * 86400  # 100 a second for 50 years
# Honest hash calls, from Section 4 of short-proof-tower-recording.md: for each of a payment's two
# items, a wallet proof and shares of a history proof, a batch, a top and a seal.
LOAD = PAYMENTS * 2 * (2**19.7 + 2**23.5 + 2**15.1 + 2**12.9 + 2**15.1)
MISSED = 24       # u_0
B_VALUES = (3, 4, 5, 6, 8, 12, 16)


def numbers(text):
    """Reads a list such as 8x4,3, which means 8, 8, 8, 8, 3."""
    parts = (t.partition("x") for t in text.split(","))
    return [int(v) for v, _, times in parts for _ in range(int(times or 1))]


def hidden_layers(path, arity):
    """The layers of a shape file, lowest first, without the last layer."""
    lines = [l.split()[1:] for l in open(path) if l.startswith("layer")]
    layers = []
    for p in (dict(f.split("=") for f in l) for l in lines[:-1]):
        grind = lambda key: 64 - log2(int(p[key]))
        leaves = lambda key: sum(arity**h for h in numbers(p[key]))
        n = leaves("dep")
        assert n <= 2 ** int(p["L"]) and int(p["a"]) > MISSED
        root = n * 2 ** -grind("thrpin")
        if "jdep" in p:  # two levels: pool the first tree's columns
            n0 = leaves("jdep")
            a = int(p["jk"]) + 2 * len(numbers(p["ja"])) * int(p["jd"])
            layers.append(dict(levels=2, n=n0, columns=n + n0, a=a, decode=a,
                               q=int(p["jq"]), g=grind("thrjq"),
                               root=max(root, n0 * 2 ** -grind("thrjp"))))
        else:
            s0 = int(p["D"]) - 1 if p.get("sp") == "1" else int(p["sig0"])
            layers.append(dict(levels=1, n=n, columns=n, a=int(p["a"]),
                               decode=int(p["k"]) + 2 * (s0 + MISSED),
                               q=int(p["q"]), g=grind("thrq"), root=root))
    return layers


@lru_cache(None)
def reruns(a, j):
    """An m with Pr[Bin(m, 1 - 1/THETA) < a/j] <= 2^-100, by Chernoff's bound."""
    s, p = ceil(a / j), 1 - 1 / THETA
    m = ceil(s / p)
    while True:
        x = (s - 1) / m
        if x < p and m * (x * log2(x / p) + (1 - x) * log2((1 - x) / (1 - p))) >= 100:
            return m
        m += 1 + m // 2000


def choices(layer, with_errors):
    """Yields j, b, the pool's size, m, and the coefficient of Q for a pool that does not fill."""
    n, q = layer["n"], layer["q"]
    for j, b in product(range(2, q), B_VALUES if with_errors else (0,)):
        a = layer["a"]
        while b and a <= n:  # the least pool that corrects its own errors
            e = j * reruns(a, j) / b
            need = ceil(max(layer["a"] + e, layer["decode"] + 2 * e))
            if need <= a:
                break
            a = need
        if a <= n:
            few = sum(comb(a - 1, q - i) * comb(n - a + 1, i) for i in range(j)) / comb(n, q)
            yield j, b, a, reruns(a, j), THETA * few * 2 ** -layer["g"]


def pooling(layers, with_errors):
    """log2 Q at which Theorem B or B' reaches 1, 2^-20, and 1 under load, with the best choices and x_0."""
    best = [(0,)] * 3
    for pick in product(*(list(choices(l, with_errors)) for l in layers)):
        x = per_tq = per_t = 0
        per_q = 2**-82 if with_errors else 0
        for l, (j, b, a, m, stuck) in reversed(list(zip(layers, pick))):
            above, x = x, m * 2 ** -l["g"] + (m + 1) * x
            cells = l["root"] + (l["columns"] + MESSAGES) * above
            per_tq += ((b + 1) * (cells + above) if b else x + (m + 1) * cells) / WORK
            per_t += ((b + 1) * LISTS if b else 1) / WORK
            per_q += stuck
        per_tq += x * BELOW
        for i, (target, load) in enumerate(((1, 0), (2**-20, 0), (1, LOAD))):
            lin, rest = per_q + per_t + per_tq * load, target - per_t * load
            bits = log2(2 * rest / (lin + sqrt(lin * lin + 4 * per_tq * rest)))
            best[i] = max(best[i], (bits, [c[:4] for c in pick], x))
    return best


def sorted_tree(path):
    """log2 of two failure probabilities of an honest prover, for a last layer with a sorted tree
    as in shared/terminal-layers/sorted_tree.h, or None for another tree."""
    p = dict(f.split("=") for f in [l for l in open(path) if l.startswith("layer")][-1].split()[1:])
    if p.get("gst") != "1":
        return None
    heights = numbers(p["dep"])
    n, top, low = len(heights) * 2 ** heights[0], heights[0], int(p["jb"])
    search = gap = 0
    for h in range(low, top + 1):
        nodes = n >> h
        zeros = max(0, min(int(p["gv"]), int(p["gw"]) - (nodes - 1).bit_length())) if h > low else 0
        if zeros:  # a node tries 64 * 2^zeros nonces
            search += nodes * (1 - 2.0**-zeros) ** (64 << zeros)
        if h < top:  # two paths meet only if their digests differ by less than 58 steps of the code
            scale = 1 << 6 + nodes.bit_length()
            share = 58 * (693 * scale // 1000 // (nodes + 1)) / scale
            gap = max(gap, max(0, 1 - share) ** nodes)
    return log2(search), log2((int(p["q"]) - 1) * gap)


def step_bits(*counts, weaker=0):
    """log2 C at which the sum of C 2^-132 + j C^2 2^-257 over the given j reaches 1,
    where `weaker` of the steps have 2^-128 in place of 2^-132."""
    quad, lin = sum(counts) / 2, (len(counts) - weaker) / 16 + weaker
    return 128 + log2((sqrt(lin * lin + 4 * quad) - lin) / (2 * quad))


span = lambda v: "%.2f to %.2f" % (min(v), max(v))

print("Section 0: bits of one heuristic step")
for name, j in (("plain or framed", 1), ("sorted tree", 5 / 3), ("unframed sponge", 2)):
    print("  %s: %.3f" % (name, step_bits(j)))

print("Section 2: log2 of an honest failure in a sorted tree with ground nodes")
fails = [x for x in map(sorted_tree, UNTAGGED.glob("*.txt")) if x]
print("  a search runs out: %s" % span([x[0] for x in fails]))
print("  two paths meet at a wide gap: %s" % span([x[1] for x in fails]))

print("Section 4: largest log2(columns) - grinding at a root, over the two-level shapes")
for name, folder, arity in (("with tags", TAGGED, 2), ("without tags", UNTAGGED, 5)):
    lowest = [hidden_layers(f, arity)[0] for f in folder.glob("*.txt")]
    print("  %s: %s" % (name, span([log2(l["root"]) for l in lowest if l["levels"] == 2])))

print("Section 5: bits of the sum over the suffix and the layers")
for n in (2, 3):
    print("  %d layers: %.3f, or %.3f with a sorted tree"
          % (n, step_bits(*[1] * (n + 1)), step_bits(*[1] * n, 5 / 3)))

print("Section 7: honest load 2^%.2f" % log2(LOAD))
print("Section 7: bits of Theorem B and of Theorem B', with (j, b, pool, m) for each hidden layer")
groups, times = {}, {}
for f in sorted(UNTAGGED.glob("*.txt")):
    layers = hidden_layers(f, 5)
    old, new = pooling(layers, False), pooling(layers, True)
    print("  %s: %.2f %s; %.2f %s" % (f.stem, *old[0][:2], *new[0][:2]))
    times[f.stem] = [2 * r[0][0] + log2(r[0][2]) for r in (old, new)]
    for key in ("%d layers, %d level(s)" % (len(layers) + 1, layers[0]["levels"]), "all shapes"):
        groups.setdefault(key, []).append((old, new))
for key, rows in sorted(groups.items()):
    print("%s (%d)" % (key, len(rows)))
    for i, name in enumerate(("reaches 1", "reaches 2^-20", "reaches 1 under load")):
        print("  %s: B %s; B' %s" % (name, *(span([r[t][i][0] for r in rows]) for t in (0, 1))))

print("Section 7: log2 of the reruns' time x_0 Q T_1 where Theorem B and Theorem B' reach 1")
for name, (old, new) in times.items():
    print("  %s: %.2f; %.2f" % (name, old, new))
print("  all shapes: B %s; B' %s" % tuple(span(v) for v in zip(*times.values())))

print("Section 8: bits at 128 bits per round")
print("  one step: %.3f" % step_bits(1, weaker=1))
print("  a suffix at 132 and three layers, with a sorted tree: %.3f" % step_bits(1, 1, 1, 5 / 3, weaker=3))
