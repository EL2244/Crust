"""Values for the unknowns of a graph. First the raises of carried limbs and the biases of factors (outer), by a mixed linear program. Then the
free constants (inner): a box of large volume inside all conditions, and by a lattice the point of it at which the constants vanish modulo p."""
import math
import os
import random
from fractions import Fraction
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix
from ssa import ONE, Refused


EXPLAIN = bool(os.environ.get("EXPLAIN"))


class NoConstant(Refused):
    """An element has no constant of its own to cancel the others; the second argument names it."""


def program(cost, rows, low, whole, lo, hi, seconds):
    a = lil_matrix((len(rows), len(cost)))
    for i, row in enumerate(rows):
        for j, c in row.items():
            a[i, j] = c
    run = lambda presolve: milp(np.array(cost), constraints=LinearConstraint(a.tocsr(), np.array(low), np.inf), integrality=np.array(whole), bounds=Bounds(lo, hi),
                                options=dict(time_limit=seconds, mip_rel_gap=0.03, presolve=presolve))
    found = [r for r in map(run, (True, False)) if r.x is not None]         # with small coefficients, either way can miss the best
    return min(found, key=lambda r: r.fun).x if found else None


def holds(needs, x):
    value = lambda r: sum(Fraction(c) * x.get(s, 0) for s, c in r.k.items())
    return all(r.lo + value(r) >= lo and r.hi + value(r) <= hi for r, lo, hi, _ in needs)


def mend(needs, x, fine, U):
    """Moves the fine unknowns by what rounding has left short."""
    for _ in range(30):
        short = False
        for r, lo, hi, _ in needs:
            v = sum(Fraction(c) * x.get(s, 0) for s, c in r.k.items())
            for sign, miss in ((1, lo - r.lo - v), (-1, r.hi + v - hi)):
                if miss > 0:
                    short = True
                    ways = [(abs(c), s, (1 if sign * c > 0 else -1) * (math.ceil(miss / Fraction(abs(c))) + 8)) for s, c in r.k.items() if s in fine]
                    ways = [w for w in ways if U[w[1]][1] <= x[w[1]] + w[2] <= U[w[1]][2]]
                    if not ways:
                        return False
                    _, s, d = max(ways, key=lambda w: (w[2] > 0, w[0]))
                    x[s] += d
                    v = sum(Fraction(c) * x.get(s, 0) for s, c in r.k.items())
        if not short:
            return True
    return False


def outer(g, keep=lambda s: True, seconds=20, joint=False):
    """The least raises that meet the conditions in which no other unknown occurs (joint: all conditions, with room left), or None."""
    needs = [n for n in g.needs if all(s in g.outer and keep(s) for s in n[0].k)]
    if joint:
        needs = [(r, lo // 4, hi // 4, why) if why == "link" else (r, lo + 2**57, hi - 2**57, why) if hi - lo > 2**62 else (r, lo, hi, why) for r, lo, hi, why in g.needs]
    names = list({s: 0 for n in needs for s in n[0].k})
    if not names:
        return {}
    at, U = {s: i for i, s in enumerate(names)}, {s: (1, -2**63, 2**63) if u[1] is None else u for s, u in g.unknowns.items()}
    if any(U[s][1] > U[s][2] for s in names):
        return None
    fine = {s for s in names if (U[s][2] - U[s][1]) // U[s][0] > 256}
    span = {s: U[s][2] - U[s][1] if s in fine else U[s][0] for s in names}
    for spare in (1e-6, 1e-4):
        rows, low, seen, whys = [], [], set(), []
        for r, lo, hi, why in needs:
            for sign, const in ((1, r.lo - lo), (-1, hi - r.hi)):
                const += sign * sum(int(Fraction(c) * U[s][1]) for s, c in r.k.items() if s in fine)
                row = {s: sign * c * span[s] for s, c in r.k.items()}
                key = (tuple(sorted((at[s], c) for s, c in row.items())), const)
                if key in seen:
                    continue
                seen.add(key)
                big = {s for s, c in row.items() if s not in fine and abs(c) >= 2**30}
                rest = sum(abs(c) * (1 if s in fine else U[s][2] / U[s][0]) for s, c in row.items() if s not in big) + 4
                if big:                             # whole units outweigh all that is fine: shrink them, so that floating point sees both
                    u = min(abs(row[s]) for s in big)
                    q = round(const / u)
                    rem = const - q * int(u)
                    if u > 8 * (rest + abs(rem)) and all(row[s] % u == 0 for s in big):
                        rest += abs(rem)
                        row = {s: c / u * 4 * rest if s in big else c for s, c in row.items()}
                        const = q * 4 * rest + rem
                scale, loose = max(abs(c) for c in row.values()), any(s in fine or c % 1 for s, c in r.k.items())
                rows.append({at[s]: c / scale for s, c in row.items()}), low.append((-const + 4 * loose) / scale + spare * (why != "link" and any(s in fine for s in row)) - 1e-9)
                whys.append((why, sign, r, list(r.k)))
        weight = {s: max(abs(c) for n in needs for t, c in n[0].k.items() if t == s) * span[s] for s in names}
        top = max([weight[s] for s in names if s not in fine and s in g.outer], default=max(weight.values()))
        x = program([max(weight[s] / top, 1e-3) * (s in g.outer) for s in names], rows, low, [int(s not in fine) for s in names],
                    [0 if s in fine else U[s][1] // U[s][0] for s in names], [1 if s in fine else U[s][2] // U[s][0] for s in names], seconds)
        if x is None:
            if EXPLAIN:                             # which conditions would have to give way
                n = len(names)
                y = program([0] * n + [1] * len(rows), [{**row, n + i: 1} for i, row in enumerate(rows)], low, [int(s not in fine) for s in names] + [0] * len(rows),
                            [0 if s in fine else U[s][1] // U[s][0] for s in names] + [0] * len(rows), [1 if s in fine else U[s][2] // U[s][0] for s in names] + [99] * len(rows), seconds)
                print(str([(whys[i], round(v, 4)) for i, v in enumerate(y[n:]) if v > 1e-7][:3])[:600])
            return None
        out = {s: U[s][1] + round(v * span[s]) if s in fine else round(v) * U[s][0] for s, v in zip(names, x)}
        if holds(g.needs if joint else needs, out) or mend(g.needs if joint else needs, out, fine, U):
            return {s: v for s, v in out.items() if s in g.outer}
    return None


UNIT = 2.0**52


def box(needs, free, whole, U, fixed, seconds=30, top=2000):
    """Centres and half widths of the free constants, and the whole numbers."""
    nf, nw = len(free), len(whole)
    at = {s: i for i, s in enumerate(free)}
    at.update({s: 3 * nf + i for i, s in enumerate(whole)})
    rows, low, unit = [], [], dict.fromkeys(free, UNIT)
    for r, lo, hi, why in needs:                    # a constant with little room is measured in a smaller unit
        for s, c in r.k.items():
            if s in unit and hi - lo > r.hi - r.lo:
                unit[s] = min(unit[s], max(2.0**12, (hi - lo - r.hi + r.lo) / abs(c) * 2**8))
    for r, lo, hi, why in needs:
        shift = int(sum(Fraction(c) * fixed.get(s, 0) for s, c in r.k.items() if s not in at))
        for sign, const in ((1, r.lo - lo + shift - 1), (-1, hi - r.hi - shift - 1)):
            row = {}
            for s, c in r.k.items():
                if s in at and at[s] < nf:
                    row[at[s]], row[nf + at[s]] = sign * c * unit[s], -abs(c) * unit[s]
                elif s in at:
                    row[at[s]] = sign * c * U[s][0]
            scale = max(max([abs(c) for i, c in row.items() if i < nf], default=0), max(map(abs, row.values())) / 2**12)
            rows.append({i: c / scale for i, c in row.items()}), low.append(-const / scale + 1e-6)
    for i in range(nf):
        for e in range(-20, 11, 2):                 # y <= log a + (rho - a) / a
            a = 2.0**e
            m = max(1, 1 / a)
            rows.append({nf + i: 1 / a / m, 2 * nf + i: -1 / m}), low.append((1 - math.log(a)) / m)
    x = program([0] * 2 * nf + [-1] * nf + [30 if s[1] == "lift" else 0.0001 * (U[s][1] == 0) for s in whole], rows, low, [0] * 3 * nf + [1] * nw,
                [-min(2**30, 2000 * UNIT / unit[s]) for s in free] + [0] * nf + [-100] * nf + [U[s][1] // U[s][0] for s in whole], [min(2**30, top * UNIT / unit[s]) for s in free] + [2**10] * nf + [100] * nf + [U[s][2] // U[s][0] for s in whole], seconds)
    if x is None:
        if EXPLAIN:
            n, m = 3 * nf + nw, 2 * len(needs)
            y = program([0] * n + [1] * m, [{**row, n + i: 1} for i, row in enumerate(rows[:m])], low[:m], [0] * 3 * nf + [1] * nw + [0] * m,
                        [-2000] * nf + [0] * nf + [-100] * nf + [U[s][1] // U[s][0] for s in whole] + [0] * m,
                        [top] * nf + [2**10] * nf + [100] * nf + [U[s][2] // U[s][0] for s in whole] + [2**14] * m, seconds)
            print(y is not None and str([(needs[i // 2][3], i % 2, needs[i // 2][0], list(needs[i // 2][0].k), round(v, 4)) for i, v in enumerate(y[n:]) if v > 1e-7][:3])[:900])
        return None
    return [round(v * unit[s] / 768) * 768 if r * unit[s] > 2**16 else round(v * unit[s]) for s, v, r in zip(free, x, x[nf:])], [v * unit[s] for s, v in zip(free, x[nf:])], [round(v) * U[s][0] for s, v in zip(whole, x[3 * nf:])]


def lll(b):
    """Integral LLL (Cohen, algorithm 2.6.7) of independent rows."""
    n, dot = len(b), lambda u, v: sum(x * y for x, y in zip(u, v))
    d, lam = [1] + [0] * n, [[0] * n for _ in range(n)]

    def red(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            b[k] = [x - q * y for x, y in zip(b[k], b[l])]
            lam[k][l] -= q * d[l + 1]
            for i in range(l):
                lam[k][i] -= q * lam[l][i]
    k, top = 1, 0
    d[1] = dot(b[0], b[0])
    while k < n:
        if k > top:
            top = k
            for j in range(k + 1):
                u = dot(b[k], b[j])
                for i in range(j):
                    u = (d[i + 1] * u - lam[k][i] * lam[j][i]) // d[i]
                if j < k:
                    lam[k][j] = u
                else:
                    d[k + 1] = u
        red(k, k - 1)
        if 100 * d[k + 1] * d[k - 1] < 95 * d[k]**2 - 100 * lam[k][k - 1]**2:
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            m = lam[k][k - 1]
            big = (d[k - 1] * d[k + 1] + m * m) // d[k]
            for i in range(k + 1, top + 1):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - m * t) // d[k]
                lam[i][k - 1] = (big * t + m * lam[i][k]) // d[k + 1]
            d[k] = big
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return b


BASES = {}


def nearest(w, rest, rho, p):
    """x with the sum of w[i] x[i] = rest modulo p, small against rho: (largest ratio, x)."""
    if p == 2**521 - 1 and all(x & (x - 1) == 0 for x in w):                # powers of two: digits
        order, x, r = sorted(range(len(w)), key=lambda i: w[i]), [0] * len(w), rest * pow(min(w), -1, p) % p
        for a, b in zip(order, order[1:] + [None]):
            u = w[a] // min(w)
            x[a] = r // u if b is None else r // u % (w[b] // w[a])
            if b is not None and 2 * x[a] > w[b] // w[a]:
                x[a] -= w[b] // w[a]
            r -= x[a] * u
        worst = max(abs(a) / max(q, 1) for a, q in zip(x, rho))
        if worst < 1:
            return worst, x
    e = [max(0, 70 - 2 * round(math.log2(max(r, 1)) / 2)) for r in rho]
    e = [x - min(e) for x in e]
    n, inv = len(w), pow(w[0], -1, p)
    key = (tuple(x * inv % p for x in w), tuple(e), p)
    if key not in BASES:
        b = lll([[p << e[0]] + [0] * (n - 1)] + [[(-w[i] * inv % p) << e[0]] + [int(i == j) << e[j] for j in range(1, n)] for i in range(1, n)])
        star = []
        for v in b:
            u = [Fraction(x) for x in v]
            for s, ss in star:
                m = sum(x * y for x, y in zip(v, s)) / ss
                u = [x - m * y for x, y in zip(u, s)]
            star.append((u, sum(x * x for x in u)))
        BASES[key] = b, star
    b, star = BASES[key]
    best = None
    for t in range(40):
        x = [(rest * inv % p) << e[0]] + [0] * (n - 1)
        for v, (s, ss) in zip(b[::-1], star[::-1]):
            q = sum(a * c for a, c in zip(x, s)) / ss
            q = round(q) if t == 0 or random.random() < 0.8 else math.floor(q) + random.randint(0, 1)
            x = [a - q * c for a, c in zip(x, v)]
        x = [a >> k for a, k in zip(x, e)]
        worst = max(abs(a) / max(r, 1) for a, r in zip(x, rho))
        if best is None or worst < best[0]:
            best = worst, x
        if worst < 1:
            break
    return best


def inner(g, p, fixed, keep=lambda s: True):
    """The free constants, for the outer unknowns given."""
    U, inv, parent = g.unknowns, pow(ONE, -1, p), {}
    known = {**{s: U[s][1] for s in g.outer}, **fixed}                      # what no condition names stays at its least

    def top(s):
        while parent.setdefault(s, s) != s:
            s = parent[s]
        return s
    mine = lambda k: [s for s in k if s != 1 and s not in g.outer and keep(s)]
    needs = [(n, mine(n[0].k)) for n in g.needs if mine(n[0].k)]
    for _, names in needs:
        for s in names[1:]:
            parent[top(s)] = top(names[0])
    parts, rho = {}, {}
    for n, names in needs:
        parts.setdefault(top(names[0]), []).append(n)
    for t, ns in parts.items():
        names = list({s: 0 for n in ns for s in mine(n[0].k)})
        free, whole = [s for s in names if U[s][1] is None], [s for s in names if U[s][1] is not None]
        b = box(ns, free, whole, U, known, top=g.reach)
        if b is None:
            raise Refused(f"no constants for {names[0]}")
        known.update(zip(free, b[0])), rho.update(zip(free, b[1])), known.update(zip(whole, b[2]))
    # the constants of one element travel together, so each equation sees them through one residue
    by, omega, done, reason = {}, {}, [], {}
    for s in U:
        if U[s][1] is None and keep(s):
            by.setdefault((s[0], g.slot(s[-1])), []).append(s)
    met = [[key for key, members in by.items() if any(eq.get(s, 0) % p for s in members)] for eq, _ in g.equations]

    def close(members, rest, key):
        every, given = sorted(members, key=lambda m: -rho.get(m[0], 2.0**60)), members
        for n in [n for n in (14, 20, 28) if n < len(every) > 22] + [None]:     # of many constants, those with most room may do
            members = every[:n] if n else given
            worst, x = nearest([w for _, w in members], rest, [rho.get(s, 2.0**60) for s, _ in members], p)
            if worst <= 1:
                break
        if worst > 1.5 and g.in_turn:
            raise NoConstant(f"too little room for the constants of {key}: {worst:.2f}", reason.get(key, key))
        if worst > 2**40 and len(members) == 2 and key in reason:
            raise NoConstant(f"the constants of {key} can't be divided", reason[key])
        if worst > 1.5:                             # a little beyond the box may still do: the closed ranges decide
            raise Refused(f"too little room for the constants of {key}: {worst:.2f}" + EXPLAIN * str([(s[1], round(math.log2(max(rho.get(s, 1), 1)))) for s, _ in members]))
        for (s, _), d in zip(members, x):
            known[s] = known.get(s, 0) + d
    if g.in_turn:                                   # one equation after the other, each with all constants that are still free, if that leaves enough for the rest
        room = {key: sum(math.log2(max(2 * rho.get(s, 2.0**60), 1)) for s in members) for key, members in by.items()}
        left, order, spent = list({tuple(sorted(keys, key=str)): n for n, keys in enumerate(met) if keys}.values()), [], set()
        while left:
            ok = [n for n in left if all(sum(room[k] for k in met[m] if k not in spent and k not in met[n]) > p.bit_length() for m in left if m != n)]
            if not ok:
                break
            n = min(ok, key=lambda n: sum(k not in spent for k in met[n]))
            order.append((n, [k for k in met[n] if k not in spent]))
            spent.update(met[n]), left.remove(n)
        value = lambda eq: -sum(c * (1 if s == 1 else known.get(s, 0)) for s, c in eq.items()) * inv % p
        if not left:
            for n, keys in order:
                eq = g.equations[n][0]
                close([(s, eq[s] * inv % p) for k in keys for s in by[k] if eq.get(s, 0) % p], value(eq), g.equations[n][1])
            for eq, why in g.equations:
                if value(eq):
                    raise NoConstant(f"no constant is left for {why}", why)
            return known
    for n, keys in enumerate(met):                  # groups that only one equation sees act as one
        own = [key for key in keys if key in by and all(key not in other or other == keys for other in met)]
        for key in own[1:]:
            by[own[0]] += by.pop(key)
    for eq, why in g.equations:
        if not all(s == 1 or keep(s) for s in eq):
            continue
        row = {}
        for key, members in by.items():
            w = [eq.get(s, 0) * inv % p for s in members]
            if any(w):
                o = omega.setdefault(key, w)
                i = next(i for i, x in enumerate(o) if x)
                c = w[i] * pow(o[i], -1, p) % p
                if any((c * x - y) % p for x, y in zip(o, w)):
                    raise Refused(f"the constants of {key} do not travel together")
                row[key] = c
        rest = -sum(c * (1 if s == 1 else known.get(s, 0)) for s, c in eq.items()) * inv % p
        for key, r2, rest2 in done:
            c = row.get(key)
            if c:
                for k, v in r2.items():
                    row[k] = (row.get(k, 0) - c * v) % p
                rest = (rest - c * rest2) % p
        row = {k: v for k, v in row.items() if v}
        if row:
            room = lambda k: sum(math.log2(max(rho.get(s, 2.0**60), 1)) for s, w in zip(by[k], omega[k]) if w)
            easy = lambda k: len(by[k]) > 2 or (lambda c: c & (c - 1) == 0)(min(row[k], p - row[k]))      # few constants can't be divided by just any factor
            key = max(row, key=lambda k: (easy(k), room(k)))
            c = pow(row[key], -1, p)
            done.append((key, {k: v * c % p for k, v in row.items()}, rest * c % p))
            reason[key] = why
        elif rest:
            raise NoConstant(f"no constant is left for {why}", why)
    value = {}
    for key, row, rest in reversed(done):
        value[key] = (rest - sum(v * value.get(k, 0) for k, v in row.items() if k != key)) % p
    for key, rest in value.items():
        close([(s, w) for s, w in zip(by[key], omega[key]) if w], rest, key)
    return known
