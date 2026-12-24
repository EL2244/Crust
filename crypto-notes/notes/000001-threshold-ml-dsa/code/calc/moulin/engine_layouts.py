#!/usr/bin/env python3
"""Layouts, sizes and own-check chances of the unaided Moulin preprocessing engine (specs/moulin-unaided-engine.md).

Run: python3 engine_layouts.py          prints Table 5 (ciphertexts, pairs, largest row sum of B^2, opened squares)
                                               for the ten layouts, the bytes of a batch of 32 at 17 parties, and the
                                               chance that an honest party fails its own checks E2 to E5
     python3 engine_layouts.py --plant  changes the rule once at a time; each change must fail a line
It follows section 5.3 of the specification step by step, on plain Python lists. Commitments to tosses are hash commitments of 128 bytes, opened by 64 bytes. Only the standard library is used.
"""
import sys
from math import comb, erfc, exp, lgamma, log, log1p, log2, sqrt

N = 16384          # slots of a ciphertext
EMPTY, USED = 0, 1


def per(width, wd):
    return (width + wd - 1) // wd


class Layout:
    def __init__(self, places):
        self.sets, self.taken, self.stack_wd = {}, [0] * places, []

    def lay(self, name, count, width, at):
        self.sets[name] = (count, width, at)
        for v in at:
            self.taken[v] = 1

    def mask_places(self, name):
        count, width, at = self.sets[name]
        wd = self.stack_wd[at[0] // N]
        places, cts = [], []
        for k in range(count * width):
            row, m = divmod(k, width)
            places.append(at[row * per(width, wd) + m // wd])
            cts.append(m % wd)
        return places, cts


def finish(out, stacks, twins, plain, runs, copies, plant=None):
    """twins: list of (count, kind) with kind 'plain', 'sign' or 'trit'; runs: total of free slots needed."""
    out.stack_wd = stacks
    base = [sum(3 + w for w in stacks[:b]) for b in range(len(stacks) + 1)]
    key_cell = lambda place, l: N * (base[place // N] + l) + place % N
    mask_cell = lambda place, g: N * (base[place // N] + 3 + g) + place % N
    cells, copy_used = [], set()
    for name in out.sets:
        places, cts = out.mask_places(name)
        count, width, at = out.sets[name]
        for v in at:
            cells += [key_cell(v, l) for l in range(3)]
        cells += [mask_cell(p, g) for p, g in zip(places, cts)]
        if name[0] == "test":
            for k in range(2816):
                copy_used.add(N * (base[-1] + cts[k]) + places[k] % N)
    open_places = [v for v in range(N * len(stacks)) if out.taken[v] == 0]
    positions = sorted(3 * v + l for v in open_places for l in range(stacks[v // N]))
    not_sign = sum(c for c, kind in twins if kind != "sign")
    spare = min(len(positions), not_sign)
    first_twin = base[-1] + copies
    rest = sum(c for c, kind in twins) - spare
    twin_cts = (rest + N - 1) // N
    n_ct = first_twin + 2 * twin_cts
    left, right = [], []
    for i in range(spare):
        v, l = divmod(positions[i], 3)
        left.append(key_cell(v, l)); right.append(mask_cell(v, l))
    for v in range(rest):
        left.append(N * (first_twin + 2 * (v // N)) + v % N); right.append(left[-1] + N)
    pairs = []
    for b, w in enumerate(stacks):
        pairs += [(base[b] + l, base[b] + 3 + g) for g in range(w) for l in range(3)]
    for b, w in enumerate(stacks):
        pairs += [(base[b] + 3 + j, base[-1] + j) for j in range(copies if w == 3 else 0)]
    twin_pair = len(pairs)
    pairs += [(first_twin + 2 * t, first_twin + 2 * t + 1) for t in range(twin_cts)]
    used = bytearray(N * n_ct)
    for c in cells + list(copy_used) + left + right:
        used[c] = 1
    free_plain = [c for c in range(N * n_ct) if not used[c]][:plain]
    for c in free_plain:
        used[c] = 1
    starts = [0]
    for c, kind in twins:
        starts.append(starts[-1] + c)
    sources = set()
    for r, (c, kind) in enumerate(twins):
        side = left if kind == "sign" else right if kind == "trit" else []
        if plant == "trit on the left" and kind == "trit":
            side = left
        if not side:
            continue
        sources |= {side[i] // N for i in range(starts[r], starts[r + 1])}
    squared, have = [], 0
    for k in range(n_ct):
        empty = N - sum(used[N * k:N * (k + 1)])
        if k in sources or (empty >= 5461 and have < runs):
            squared.append(k)
            have += empty
    extra = max(0, runs - have + N - 1) // N
    if plant == "one ciphertext short":
        extra = max(0, extra - 1)
    squared += [n_ct + i for i in range(extra)]
    n_ct += extra
    pairs += [(k, k) for k in squared]
    if plant == "a pair twice":
        pairs.append(pairs[0])
    free = sum(N - sum(used[N * k:N * (k + 1)]) if k * N < len(used) else N for k in squared)
    return n_ct, pairs, free


def keying(kind, plant=None):
    out = Layout(4 * N)
    sets = [("ties", 7, 1283), ("omega", 4, 3)]
    sets += [("bits", 1, 2), ("slots", 512, 8)] if kind in ("key", "lopsided key") else [("keys", 982, 9)]
    v = 0
    out.stack_wd = [2] * 4
    for name, count, width in sets + [("tag", 1, 2946)]:
        out.lay((name,), count, width, list(range(v, v + count * per(width, 2))))
        v += count * per(width, 2)
    stacks = [2] * ((v + N - 1) // N)
    if kind == "key":
        return finish(out, stacks, [(1408, "plain"), (5632, "trit")], 5901, 30984 + 649, 0, plant)
    if kind == "lopsided key":
        return finish(out, stacks, [(1408, "plain")], 5901, 43528 + 649, 0, plant)
    return finish(out, stacks, [], 2952, 0, 0, plant)


def batch(tries, plant=None):
    out = Layout(8 * N)
    out.stack_wd = [3] * 8
    out.lay(("keys",), 982, 9, list(range(2946)))
    for i in range(tries):
        start = N * ((i + 3) // 12) + 1363 * ((i + 3) % 12)
        out.lay(("test", i), 1, 3201, list(range(start, start + 1067)))
        out.lay(("cell", i), 1, 120, list(range(start + 1067, start + 1107)))
        out.lay(("digits", i), 256, 3, list(range(start + 1107, start + 1363)))
    grid = (tries + 2) // 12 + 1
    free = [v for v in range(8 * N) if out.taken[v] == 0]
    out.lay(("tag",), 1, 2946, free[:982])
    left = [v for v in range(N * grid) if out.taken[v] == 0]
    over = max(0, 429 * tries - len(left))
    at = left[:429 * tries] + [N * grid + v for v in range(over)]
    out.stack_wd = [3] * grid + [1] * ((over + N - 1) // N)
    for i in range(tries):
        out.lay(("covers", i), 429, 1, at[429 * i:429 * (i + 1)])
    blocks = tries // 4
    stacks = [3] * grid + [1] * ((over + N - 1) // N)
    twins = [(11264 * blocks, "plain"), (11264 * blocks, "sign")]
    runs = 21 * 11264 * blocks + (764 + 1165) * tries
    return finish(out, stacks, twins, 2946, runs, 3, plant)


def row_sum(n_ct, pairs):
    B = [[0] * n_ct for _ in range(n_ct)]
    for a, b in pairs:
        if a == b:
            B[a][a] += 2
        else:
            B[a][b] += 1; B[b][a] += 1
    rows = [sum(r) for r in B]
    return max(sum(B[i][k] * rows[k] for k in range(n_ct)) for i in range(n_ct))


EXPECTED = {"key": (6, 10, 18), "reshare": (5, 6, 6), 4: (24, 30, 12), 8: (44, 51, 12), 12: (66, 75, 12), 16: (86, 95, 23),
            20: (106, 115, 12), 24: (126, 140, 24), 28: (146, 159, 24), 32: (167, 176, 12), "lopsided key": (6, 11, 20)}
OPENED = {"key": 30984, "reshare": 0, "lopsided key": 43528}


def lines(plant=None):
    out = []
    for name in ["key", "reshare", "lopsided key", *range(4, 33, 4)]:
        n_ct, pairs, free = keying(name, plant) if isinstance(name, str) else batch(name, plant)
        rs = row_sum(n_ct, pairs)
        opened = OPENED[name] if isinstance(name, str) else 62716 * name
        ok = (n_ct, len(pairs), rs) == EXPECTED[name] and n_ct <= 176 and len(pairs) <= 192 and rs <= 24 and len(set(pairs)) == len(pairs)
        out.append((f"{name}: {n_ct} ciphertexts, {len(pairs)} pairs, row sum {rs}, {opened:,} opened squares", ok))
    return out


def sizes():
    bits = 40 + (15 * 17).bit_length()
    opened = 8835 + 3 * 2946 + 33792 + 32 * (3315 + 320 + 5632 + 128 + 426 + 2816 + 611 + 234 + 2816 + 256 + 2 + 1 + 120)
    parts = {"ciphertexts": 167 * N * 114 // 8, "product shares": 176 * N * bits // 8, "openings": (opened * 44 + 7) // 8,
             "other fields": 64 + 3 * 128 + 52224 + 483328 + 278528 + 139264 + 45696 + 110208 + (64 + 512) + 157696 + 3584
             + (64 + 512) + 170752 + 661120 + (64 + 512) + 39424 + 512}
    return parts, bits


def own_checks(parties):
    e3 = 24 * (15 * 2**134) / (9 * 2**152)
    e4 = 2 * N * (17 * 2**15) / (3 * 2**47)
    return 1 - (1 - e3 - e4) ** parties


def own_lengths(pb=(17 * 2**127, 5 * 2**39, 3 * 2**42), bz=4600):
    """Chances that one honest party fails its own E2 on each projection and its own E5, as bounds and on normal tails (Tables 2 and 3).

    The bounds take the tools of Lemma 6 of proofs/moulin-unaided-engine.md. Tables, chains and uniform residues are subgaussian at their
    widths, and an entry of a projection at variance 1/2. So given a list pl, the 256 rows are subgaussian at the mask's variance plus |pl|^2 / 2.
    The lemma's term for a key that is no unit, under 2^-6900, is left out.
    """
    a = [1, 6]
    while len(a) < 21:
        a.append(7 * a[-1] - a[-2])
    var = lambda m, last=0: 13.2**2 * (sum(x * x for x in a[:m]) + (last * a[m - 1]) ** 2)
    tail = lambda k, d: exp(-k * (d - log1p(d)) / 2) if d > 0 else 1.0  # k squares pass (1 + d) k times their variance
    small, bound, normal = 4.2**2, [], []
    # variance of the mask, length of the list (176 ciphertexts at most), variance of an entry, room on the squared length of the list
    lists = [(var(21, 4), 176 * N, var(16, 3) + (2**50 - 591) ** 2 / 12, 0.01596), (var(5, 3), 4 * N, small, 0.085069), (var(6), 44 * 1024, small, 0.1)]
    for b, (mask, size, each, d) in zip(pb, lists):
        bound.append(tail(size, d) + tail(256, b / (256 * (mask + (1 + d) * size * each / 2)) - 1))
        x = b / (mask + size * each / 2) / 2
        normal.append(sum(exp(k * log(x) - x - lgamma(k + 1)) for k in range(128)))
    count, v = 4 * N + (6 + 6 + 32) * 1024 + 2 * 42 * 128, var(3) + 32 * small  # a response is a mask plus 32 small values
    return bound + [2 * count * exp(-(bz + 1) ** 2 / (2 * v))], normal + [count * erfc((bz + 0.5) / sqrt(2 * v))]


if __name__ == "__main__":
    if "--plant" in sys.argv:
        if not all(ok for _, ok in lines()): sys.exit("a check fails with no plant")
        missed = 0
        for plant in ("trit on the left", "one ciphertext short", "a pair twice"):
            bad = [x for x, ok in lines(plant) if not ok]
            print("plant", plant, "->", "fails " + bad[0] if bad else "MISSED")
            missed += not bad
        sys.exit(1 if missed else 0)
    result = lines()
    for text, ok in result:
        print(("pass " if ok else "FAIL ") + text)
    parts, bits = sizes()
    total = sum(parts.values())
    print(f"batch of 32 at 17 parties, product shares of {bits} bits:", ", ".join(f"{k} {v:,} B" for k, v in parts.items()), f"; total {total:,} B")
    print("chance that an honest party's own checks E3, E4 end a session: %.4f%% at 17 parties, %.4f%% at 128" % (100 * own_checks(17), 100 * own_checks(128)))
    bound, normal = own_lengths()
    logs = lambda xs: ", ".join(f"{log2(x):.1f}" for x in xs[:3]) + f"; {log2(xs[3]):.1f}; {log2(sum(xs)):.1f}"
    print(f"log2 of the chance that one honest party fails its own E2 on the three projections; its own E5; any of them: at most {logs(bound)} (on normal tails {logs(normal)})")
    every = lambda parties, kind=0, **kw: own_checks(parties) + parties * sum(own_lengths(**kw)[kind])
    print("chance that own checks E2 to E5 end a session: at most %.4f%% at 17 parties, %.4f%% at 128" % (100 * every(17), 100 * every(128)))
    planted = [every(17, 1, pb=(17 * 2**127, 4 * 2**39, 3 * 2**42)), every(17, 1, bz=3300)]
    print("control, at 17 parties on normal tails: %.2f%% with 4 2^39 for pb_2, %.2f%% with 3,300 for b_z" % tuple(100 * x for x in planted))
    sys.exit(0 if all(ok for _, ok in result) and abs(total - 61654050) < 100 and every(17) < 0.0034 < min(planted) and every(128) < 0.0248 else 1)
