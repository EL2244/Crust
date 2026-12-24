"""Section 5.3 of moulin-unaided-engine.md: stacks, rows, twins, plain values, runs and the list of pairs."""
import itertools
import numpy as np
from . import engine as E

C9 = 6          # the number of values in check C9

N = 16384
EMPTY, KEY, MASK, COPY, TWIN, PLAIN = 0, 1, 2, 3, 4, 5


class Row:
    def __init__(self, name, k):
        self.name, self.k, self.places = name, k, []


class Built:
    pass


def build(kind, n_a=0, lopsided=False, signers=0):
    """kind is 'key', 'reshare' or 'batch'. Returns a Built with the ciphertexts, pairs and places of everything.
    signers = |S| > 0 gives the batch of moulin-unaided-three-rounds.md."""
    wd = {"key": 2, "reshare": 2, "batch": 3}[kind]
    rows, twins, plain, runs, copies = [], [], [], [], 0
    if kind in ("key", "reshare"):
        rows += [Row(("conv", g), 1283) for g in range(7)] + [Row(("sd", g), 3) for g in range(4)]
    if kind == "key":
        rows += [Row(("bits",), 2)] + [Row(("t", g), 8) for g in range(512)] + [Row(("prod",), 2946)]
        twins = [("gamma", 1408)] + ([] if lopsided else [("trit", 5632)])
        plain = [("R", 5895), ("bl", C9)]
        runs = [("sources", 30984 + (12544 if lopsided else 0)), ("squares", 649)]
    if kind == "reshare":
        rows += [Row(("key", j), 9) for j in range(982)] + [Row(("prod",), 2946)]
        plain = [("bl", C9), ("m2", 2946)]
    if kind == "batch":
        copies = 3
        nb = n_a // 4
        twins = [("block", 11264 * nb), ("bysign", 11264 * nb)]
        plain = [("m2", 2946)] + ([("phi", 3 * n_a)] if signers else [])
        n_sq = 959 if signers else 1165
        runs = [(("block", b), 21 * 11264) for b in range(nb)]
        for a in range(n_a):
            runs += [(("sources", a), 764), (("squares", a), n_sq)]
    B = Built()
    B.kind, B.wd, B.n_a = kind, wd, n_a
    # ---- places of rows
    taken = {}
    def take(row, places):
        for p in places:
            assert p not in taken
            taken[p] = row
        row.places = list(places)
    need = lambda k, w=wd: -(-k // w)
    if kind in ("key", "reshare"):
        at = 0
        for row in rows:
            take(row, range(at, at + need(row.k)))
            at += need(row.k)
        n_stacks = at // N + 1
        B.row_list = rows
    elif signers:
        n_stacks = (n_a + 2) // 12 + 1
        keyrows = [Row(("key", j), 9) for j in range(982)]
        for j, row in enumerate(keyrows):
            take(row, range(3 * j, 3 * j + 3))
        tests = [Row(("test", i), 3201) for i in range(n_a)]
        for i, row in enumerate(tests):
            start = N * ((i + 3) // 12) + 1067 * ((i + 3) % 12)
            take(row, range(start, start + 1067))
        free = (p for p in itertools.count() if p not in taken)
        prod = Row(("prod",), 2946)
        take(prod, [next(free) for _ in range(982)])
        locks = [Row(("lock", i, l, j), 9) for i in range(n_a) for l in (1, 2) for j in range(1, 2 * signers + 3)]
        for row in locks:
            take(row, [next(free) for _ in range(3)])
        B.n_over = max(0, max(taken) // N + 1 - n_stacks)
        B.row_list = keyrows + tests + [prod] + locks
    else:
        n_stacks = (n_a + 2) // 12 + 1
        keyrows = [Row(("key", j), 9) for j in range(982)]
        for j, row in enumerate(keyrows):
            take(row, range(3 * j, 3 * j + 3))
        att = []
        for i in range(n_a):
            start = N * ((i + 3) // 12) + 1363 * ((i + 3) % 12)
            test, cell = Row(("test", i), 3201), Row(("cell", i), 120)
            take(test, range(start, start + 1067))
            take(cell, range(start + 1067, start + 1107))
            digits = [Row(("digit", i, d), 3) for d in range(256)]
            for d, row in enumerate(digits):
                take(row, [start + 1107 + d])
            att.append((test, cell, digits))
        free = (p for p in range(n_stacks * N) if p not in taken)
        prod = Row(("prod",), 2946)
        take(prod, [next(free) for _ in range(982)])
        cover = [[Row(("cover", i, j), 1) for j in range(429)] for i in range(n_a)]
        ov_next = n_stacks * N
        for i in range(n_a):
            for row in cover[i]:
                p = next(free, None)
                if p is None:
                    p = ov_next
                    ov_next += 1
                take(row, [p])
        n_over = -(-(ov_next - n_stacks * N) // N)
        B.row_list = keyrows + [x for t in att for x in (t[0], t[1], *t[2])] + [prod] + [x for c in cover for x in c]
        B.n_over = n_over
    B.n_stacks = n_stacks
    n_over = getattr(B, "n_over", 0)
    over_wd = 3 if signers else 1
    # ---- ciphertext numbers: each stack 3 keys then wd masks (in an overflow stack 1, or 3 for three rounds)
    stack_cts, nc = [], 0
    for s in range(n_stacks + n_over):
        w = wd if s < n_stacks else over_wd
        stack_cts.append((list(range(nc, nc + 3)), list(range(nc + 3, nc + 3 + w))))
        nc += 3 + w
    copy_cts = list(range(nc, nc + copies))
    nc += copies
    B.stack_cts, B.copy_cts = stack_cts, copy_cts
    occ = {}
    def grid(j):
        if j not in occ:
            occ[j] = np.zeros(N, dtype=np.int8)
        return occ[j]
    for j in range(nc):
        grid(j)
    # rows
    for row in B.row_list:
        row.keys, row.masks = [], []
        for p in row.places:
            s, slot = divmod(p, N)
            keys = [(j, slot) for j in stack_cts[s][0]]
            for j, sl in keys:
                grid(j)[sl] = KEY
            row.keys.append(keys)
        w = wd if row.places[0] // N < n_stacks else over_wd
        row.wd = w
        for m in range(row.k):
            p = row.places[m // w]
            s, slot = divmod(p, N)
            j = stack_cts[s][1][m % w]
            grid(j)[slot] = MASK
            row.masks.append((j, slot))
    # copies: slot i of copy g serves mask numbers < 2816 of test rows at slot i of mask ciphertext g
    B.copy_of = {}
    if copies:
        for row in B.row_list:
            if row.name[0] == "test":
                for m in range(2816):
                    j, slot = row.masks[m]
                    s = row.places[m // wd] // N
                    g = stack_cts[s][1].index(j)
                    grid(copy_cts[g])[slot] = COPY
                    B.copy_of[row.name[1], m] = (copy_cts[g], slot)
    # ---- twins in spare positions
    spare = [(p, l) for p in range((n_stacks + n_over) * N) if p not in taken for l in range(wd if p // N < n_stacks else over_wd)]
    tw = []
    for name, cnt in twins:
        tw += [(name, t) for t in range(cnt)]
    first = [x for x in tw if x[0] != "bysign"]
    last = [x for x in tw if x[0] == "bysign"]
    B.twin_at = {}
    sp = iter(spare)
    rest = []
    for t in first:
        pos = next(sp, None)
        if pos is None:
            rest.append(t)
            continue
        p, l = pos
        s, slot = divmod(p, N)
        lj, rj = stack_cts[s][0][l], stack_cts[s][1][l]
        grid(lj)[slot] = TWIN
        grid(rj)[slot] = TWIN
        B.twin_at[t] = ((lj, slot), (rj, slot))
    rest += last
    twin_base, n_twin_cts = nc, 2 * (-(-len(rest) // N)) if rest else 0
    for j in range(nc, nc + n_twin_cts):
        grid(j)
    for v, t in enumerate(rest):
        lj, rj = twin_base + 2 * (v // N), twin_base + 2 * (v // N) + 1
        grid(lj)[v % N] = TWIN
        grid(rj)[v % N] = TWIN
        B.twin_at[t] = ((lj, v % N), (rj, v % N))
    nc += n_twin_cts
    B.twin_cts = list(range(twin_base, nc))
    # ---- plain values: the first empty slots, by ciphertext and slot
    B.plain_at = {}
    n_plain = sum(c for _, c in plain)
    slots = []
    for j in range(nc):
        e = np.flatnonzero(grid(j) == EMPTY)
        slots += [(j, int(s)) for s in e[:n_plain - len(slots)]]
        if len(slots) >= n_plain:
            break
    k = 0
    for name, cnt in plain:
        B.plain_at[name] = slots[k:k + cnt]
        k += cnt
    for j, s in slots:
        grid(j)[s] = PLAIN
    # ---- squared ciphertexts
    sources = set()
    for t, ((lj, ls), (rj, rs)) in B.twin_at.items():
        if t[0] == "bysign":
            sources.add(lj)
        if t[0] == "trit":
            sources.add(rj)
    need_free = sum(c for _, c in runs)
    squared, have = [], 0
    never = {j for _, masks in stack_cts for j in masks} if signers else set()
    for j in range(nc):
        empty = int((grid(j) == EMPTY).sum())
        if j in sources or (j not in never and empty >= 5461 and have < need_free):
            squared.append(j)
            have += empty
    while have < need_free:
        grid(nc)
        squared.append(nc)
        have += N
        nc += 1
    B.nc, B.squared = nc, squared
    free = []
    for j in squared:
        free.append(np.stack([np.full(int((grid(j) == EMPTY).sum()), j), np.flatnonzero(grid(j) == EMPTY)], axis=1))
    free = np.concatenate(free) if free else np.zeros((0, 2), dtype=np.int64)
    B.run_at, k = {}, 0
    for name, cnt in runs:
        B.run_at[name] = free[k:k + cnt]
        k += cnt
    # ---- pairs
    pairs = []
    for s in range(n_stacks + n_over):
        keys, masks = stack_cts[s]
        for g in range(len(masks)):
            for l in range(3):
                pairs.append((keys[l], masks[g]))
    for s in range(n_stacks + n_over):
        keys, masks = stack_cts[s]
        if s < n_stacks and copies:
            for g in range(3):
                pairs.append((masks[g], copy_cts[g]))
    have_pair = set(pairs)
    for t, ((lj, ls), (rj, rs)) in B.twin_at.items():
        if (lj, rj) not in have_pair and (rj, lj) not in have_pair:
            pairs.append((lj, rj))
            have_pair.add((lj, rj))
    pairs += [(j, j) for j in squared]
    B.pairs = pairs
    B.pair_of = {p: k for k, p in enumerate(pairs)}
    # ---- opened slots: the squares of sources of signs
    opened = [np.zeros(N, dtype=bool) for _ in pairs]
    def open_sources(at):
        for j, s in at:
            opened[B.pair_of[(j, j)]][s] = True
    for name, at in B.run_at.items():
        if name == "sources" or (isinstance(name, tuple) and name[0] in ("block", "sources")):
            open_sources(at)
    for t, ((lj, ls), (rj, rs)) in B.twin_at.items():
        if t[0] == "bysign":
            opened[B.pair_of[(lj, lj)]][ls] = True
    B.opened = opened
    B.layout = E.Layout(nc, pairs, opened)
    B.grid = occ
    return B


def opened_runs(B):
    """First place and first place after each run of opened slots within a pair, as places counted through ciphertexts
    and then pairs (the form of the vector file)."""
    out = []
    for pi in range(len(B.pairs)):
        for s, e in opened_runs_one(B, pi):
            base = (B.nc + pi) * N
            out.append((base + s, base + e + 1))
    return out


def opened_runs_one(B, pi):
    idx = np.flatnonzero(B.opened[pi])
    if not len(idx):
        return []
    br = np.flatnonzero(np.diff(idx) != 1)
    return list(zip(np.r_[idx[0], idx[br + 1]].tolist(), np.r_[idx[br], idx[-1]].tolist()))
