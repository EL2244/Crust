# Exhaustive toy models of the three rules of Section 6, with hashes that never collide.
# After each toy, some of its checks are deleted in turn. A 0 there means that the toy stays sound without that check.
import itertools as it


# 1. Lemma 5': routing with a slack digit. v chains (last = slack), d rows, window wn; selector wn = 'next'
def route(v, d, wn, off, drop=None):
    base = [min(max(v * (2 * j + 1) // (2 * d) - off, 0), v - wn) for j in range(d)]
    acc = set()
    bad = 0
    tags = range(1 << v)
    for sel in it.product(range(wn + 1), repeat=d):
        c = [s == wn for s in sel] + [1]
        z = [c[j] and c[j + 1] for j in range(d)] + [1]
        if drop != 'run' and any(c[j] and z[j + 1] for j in range(d)):
            continue
        p = [c[j] + z[j] for j in range(d)]
        # tags: forced by the rows unless dropped or the last row points at itself; g[j] = chain whose steps p_j..0 lead
        # to its end
        free = [
            j
            for j in range(d)
            if (drop == 'tagend' and not c[j]) or (drop == 'taglink' and c[j]) or (c[j] and j == d - 1)
        ]
        for tv in it.product(tags, repeat=len(free)):
            t = [0] * d
            g = [None] * d
            f = dict(zip(free, tv))
            for j in range(d - 1, -1, -1):
                t[j] = f[j] if j in f else (t[j + 1] if c[j] else 1 << (base[j] + sel[j]))
                if not c[j]:
                    g[j] = base[j] + sel[j] if t[j] == 1 << (base[j] + sel[j]) and drop != 'outend' else None
                elif (
                    j < d - 1
                    and g[j + 1] is not None
                    and p[j] == p[j + 1] + 1
                    and t[j] == t[j + 1]
                    and drop != 'outlink'
                ):
                    g[j] = g[j + 1]
            # a last row that points at itself is a fixed point of the hash, allowed here (worst case)
            X = [0, 0, 0]
            for j in range(d):
                X[p[j]] ^= t[j]
            for lo in tags:
                for hi in ([X[1]] if drop != 'c1' else tags):
                    if drop != 'c0' and lo | hi != X[0] or drop != 'c2' and lo & hi != X[2]:
                        continue
                    a = [(lo >> i & 1) + 2 * (hi >> i & 1) for i in range(v)]
                    if drop != 'sum' and sum(a) != d:
                        continue
                    ok = sum(a) == d and all(
                        a[i] == 0 or any(g[j] == i and p[j] == a[i] - 1 for j in range(d)) for i in range(v)
                    )
                    if ok:
                        acc.add(tuple(a))
                    else:
                        bad += 1
    D = {a for a in it.product(range(4), repeat=v) if sum(a) == d}
    W = {a for a in D if all(a[i] == 0 or 0 <= i - base[sum(a[: i + 1]) - 1] < wn for i in range(v))}
    return bad, len(W), len(acc), len(D), W <= acc


for sh in ((3, 4, 2, 1), (4, 5, 3, 1), (5, 6, 3, 1), (6, 7, 3, 1)):
    print('route', sh, 'unsound, |W|, accepted, |D|, W inside:', route(*sh))
print(
    'deleted:',
    {x: route(3, 4, 2, 1, x)[0] for x in ('run', 'tagend', 'taglink', 'outend', 'outlink', 'c0', 'c1', 'c2', 'sum')},
)


# 2. Lemma 6': the tally, with numbers mod M and 4 seats. The account has threshold t and mem members, and the prover
# holds signatures on msg for the seats in S. Search all reachable tallies (need, set) for one that a release step
# accepts.
def mask(t, S, mem, drop=None, M=8):
    FULL = -1
    seen = set()
    new = {(t, 0)} if (t >= 1 or drop == 't1') else set()
    while new:
        n, m = new.pop()
        seen.add((n, m))
        nx = {(n, FULL)}
        for p in range(4):
            if not (p in S and p < mem) or (n < 1 and drop != 'n1'):
                continue
            if m == FULL or (m >> p & 1 and drop != 'clear'):
                continue
            nx.add(((n - 1) % M, m | 1 << p))
        new |= nx - seen
    return any(n == 0 or drop == 'zero' for n, m in seen)


subs = [set(c) for k in range(5) for c in it.combinations(range(4), k)]


def mt(drop):
    return sum(
        mask(t, S, mem, drop) != (t >= 1 and len([p for p in S if p < mem]) >= t)
        for t in range(8)
        for mem in range(1, 5)
        for S in subs
    )


print('tally: wrong verdicts', mt(None), 'deleted:', {x: mt(x) for x in ('n1', 'clear', 't1', 'zero')})


# 3. Lemma 6'': the spread rule, with c groups of two slots, threshold t, NP seats and numbers mod M. A group is honest
# (avk 0) or the attacker's (avk 1, which passes any test). A win is a payment in which some signed range has fewer than
# t seats.
def spread(c, t, drop=None, M=8, NP=5):
    R = [(lo, hi) for lo in range(M) for hi in range(M)]

    # a group has an avk and a blind (k,b,lo,hi); its witness is (lo,hi,b,p0,p1)
    def wit(j, g, pv):  # witnesses of honest group j with blind g and predecessor (avk, blind)
        out = set()
        for lo, hi in R:
            if (lo > j and drop != 'lo') or (j >= hi and drop != 'hi'):
                continue
            if drop != 'fit' and t > (2 * hi) % M:
                continue
            for b in range(NP + 1):
                if drop != 'own' and g != (j, b, lo, hi):
                    continue
                for bp in range(-1, NP):
                    if drop != 'prev':
                        k = ((j if j else hi) - 1) % M
                        if pv[0] != 0 and drop != 'prevavk':
                            continue
                        if (
                            bp < 0
                            or pv[1][1] != bp
                            or (pv[1][0] != k and drop != 'prevk')
                            or (pv[1][2:] != (lo, hi) and drop != 'prevrng')
                        ):
                            continue
                    for p0 in range(NP):
                        for p1 in range(NP):
                            n = 2 * j
                            if j and n < t and not bp < p0 and drop != 'above':
                                continue
                            if n + 1 < t and not p0 < p1 and drop != 'rise':
                                continue
                            if n + 2 < t and not p1 <= b and drop != 'bound':
                                continue
                            out.add((lo, hi, p0, p1))
        return out

    win = 0
    fit = set()
    for av in it.product((0, 1), repeat=c):
        if all(av):
            continue
        rng = [(lo, hi) for lo in (0, 1) for hi in range(M)]
        for r0 in it.product(rng, repeat=c if drop in ('own', 'prev', 'prevrng', 'prevavk') else 1):
            r0 = r0 * c if len(r0) == 1 else r0
            for bs in it.product(range(NP), repeat=c):
                for ks in it.product(
                    *[
                        [j] if not av[j] and drop != 'own' else sorted({j, (r0[(j + 1) % c][1] - 1) % M})
                        for j in range(c)
                    ]
                ):
                    g = [(ks[j], bs[j]) + r0[j] for j in range(c)]
                    ws = [wit(j, g[j], (av[j - 1], g[j - 1])) for j in range(c) if not av[j]]
                    if not all(ws):
                        continue
                    for ch in it.product(*ws):
                        use = {}
                        for lo, hi, p0, p1 in ch:
                            use.setdefault((lo, hi), set()).update((p0, p1))
                        if min(map(len, use.values())) < t:
                            win += 1
                            if drop:
                                return win, None
                        elif len(use) == 1:
                            fit.add((bs, frozenset(*use.values())))
    return win, len(fit)


for c, t in ((1, 3), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)):
    print('spread c,t', c, t, 'wins, fits', spread(c, t), flush=True)
# fmt: off
print('deleted:', {x: max(spread(c, t, x)[0] for c, t in ((1, 3), (2, 3), (2, 4))) for x in (
    'lo', 'hi', 'rise', 'bound', 'above', 'own', 'prev', 'prevavk', 'prevk', 'prevrng', 'fit',
)})
# fmt: on
