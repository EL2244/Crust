#!/usr/bin/env python3
"""Checks of Lemmas 3 to 6 in proofs/flurry.md on small models.

Run: python3 flurry_lemmas.py   (under two minutes)

ledger  Lemma 3 on one root, under schedules of restarts, gifts, overlapping sessions and dropped nonces. The model holds
        ledgers alone, with a budget of 20,000. The lemma reads no distribution of challenges, so some schedules pick them.
        It tests the sum of the lemma, and the first step of its proof: ledgers and payments never pass the first ledgers.
drain   How much of the budget a move spends, at the budgets of Table 1 in specs/flurry.md, with 128 roots and random
        challenges of 49 signs. T - 1 makers are corrupt and join each session.
linear  Lemmas 4 (a), (d) and 5 as linear algebra modulo q, with one value for each vector and ideal hashes: in the hidden
        piece and the nonces the view holds one sum for each request that all honest signers answer, and no other form.
defer   Lemma 6 (a) by sums to 80 digits on one coefficient.
Each check is followed by controls, which change one rule and must fail. flurry_checks.py plays such rules on the reference code."""
import random
from fractions import Fraction
from math import log2

import numpy as np

from _ring import challenges, charge, values

# ---------------------------------------------------------------- ledger
def ledger_run(n, t, corrupt, rng, policy, broken=None, steps=5000):
    """n makers, of whom corrupt are corrupt. Returns the sum of charge/k over charged requests, over the budget,
    and the largest sum of ledgers and payments, over the first ledgers of the honest makers."""
    budget, peak, unit = 20000, 640, 1 << 32
    restart, dropped, sizes, peaky, overlap, whole = policy
    honest = list(range(corrupt, n))
    nu_d = n - t + 1
    first = budget * unit // (1 if broken == 'a ledger starts at B' else nu_d)
    states = {i: [first] for i in honest}                      # ledgers of the live key states of each party
    spent, pending, paid = Fraction(0), [], 0
    held = lambda: (sum(map(sum, states.values())) + paid) / (len(honest) * (budget * unit // nu_d))
    most = held()
    for _ in range(steps):
        if rng.random() < restart:                             # Enter, then gifts and Take
            i = rng.choice(honest)
            new = budget * unit // nu_d if broken == 'enter with a full ledger' else 0
            gifts = [1 << 55] * corrupt                        # corrupt givers claim the most they can
            own = 0
            for j in honest:
                s = max(range(len(states[j])), key=states[j].__getitem__) if whole else rng.randrange(len(states[j]))
                amount = states[j][s] * (8 if whole else rng.randrange(0, 5)) // 8
                if broken != 'give does not pay' and (j != i or broken != 'the own gift is not paid'):
                    states[j][s] -= amount // (2 if broken == 'give pays half' else 1)
                if j == i:
                    own = amount * (2 if broken == 'the own gift counts twice' else 1)
                else:
                    gifts.append(amount)
            drop = t - 2 if broken == 'drop T - 2 gifts' else t - 1
            taken = own + sum(sorted(gifts, reverse=broken == 'drop the smallest gifts')[:max(0, len(gifts) - drop)])
            states[i].append(new + taken * (2 if broken == 'an invitation serves twice' else 1))
            most = max(most, held())
            continue
        size = {'least': t, 'all': n, 'mixed': rng.randint(t, n)}[sizes]  # all corrupt makers join, which makes k least
        k = size - (t - 1 if broken == 'signers outside D' else corrupt)
        signers = rng.sample(honest, k)
        nu = size - t + 1
        div = nu ** 3 if broken == 'charge 1/nu^3' else nu_d ** 2 if broken == 'pay the rate of D' else nu ** 2
        reserve = -(-peak * unit // div)
        late = broken == 'pay at Answer alone'                 # Reveal tests the ledger and takes nothing
        picks = [max(range(len(states[i])), key=lambda s: states[i][s]) for i in signers]
        bound = [(i, s) for i, s in zip(signers, picks) if states[i][s] >= reserve]
        c = min(2401, int(rng.expovariate(1 / 49)) + 1) if rng.random() >= peaky else rng.choice([639, 640, 641, 2401])
        over = c > peak and broken != 'no peak test'
        if len(bound) == k and not over:
            spent += Fraction(c, k)
        for i, s in bound:
            states[i][s] -= 0 if late else reserve
            paid += 0 if late else reserve
            pending.append((i, s, (0 if late else reserve) - (0 if over else -(-c * unit // div))))
        while len(pending) > overlap:                          # Answers come later, in any order
            i, s, refund = pending.pop(rng.randrange(len(pending)))
            if rng.random() >= dropped:                        # else the nonce is dropped and gets no refund
                states[i][s] = max(0, states[i][s] + refund)
                paid -= refund
    return float(spent / budget), max(most, held())

def check_ledger():
    cells = [(3, 2), (5, 3), (10, 7), (25, 17)]
    def worst(broken):
        rng = random.Random(1)
        policies = [(0, 0, 'least', 0, 0, 0), (0, 0, 'all', 0, 0, 0), (0.002, 0.01, 'mixed', 0.02, 30, 0), (0.02, 0.1, 'mixed', 0.02, 5, 0),
                    (0, 0, 'least', 1, 0, 0), (0, 0, 'least', 0, 200, 0), (0.02, 0, 'least', 0, 3, 1)]
        runs = [[ledger_run(n, t, f, rng, p, broken) for n, t in cells for f in sorted({t - 1, t - 2, 0})] for p in policies]
        return [max(r[0] for r in rs) for rs in runs], max(r[1] for rs in runs for r in rs)
    w, most = worst(None)
    print('ledger: largest spent share of the budget in each schedule', ' '.join(f'{x:.3f}' for x in w) + f'; ledgers and payments {most:.3f}',
          'pass' if max(w) <= 1 and most <= 1 else 'FAIL')
    for b in ['a ledger starts at B', 'pay the rate of D', 'charge 1/nu^3', 'signers outside D', 'pay at Answer alone', 'no peak test',
              'enter with a full ledger', 'give does not pay', 'drop T - 2 gifts', 'drop the smallest gifts', 'an invitation serves twice',
              'give pays half', 'the own gift is not paid', 'the own gift counts twice']:
        w, most = worst(b)
        print(f'  control, {b}: {max(w):.2f}; ledgers and payments {most:.3g}', 'fails as it must' if max(w) > 1 else 'DID NOT FAIL')

# ---------------------------------------------------------------- drain
def sessions(rng, ledger, div):
    """Sessions one at a time on one ledger of 128 values, until a value is under the reserve. Returns the sums of |c|^2 at the roots."""
    left, reserve, leak = np.full(128, ledger), -(-640 * 2 ** 32 // div), np.zeros(128)
    while left.min() >= reserve:
        c = challenges(rng, min(4000, int(left.min() * div / 2 ** 32 / 49) + 20))
        e = np.rint(charge(c) * 2 ** 32).astype(np.int64)
        c, e = c[e.max(1) <= 640 * 2 ** 32], e[e.max(1) <= 640 * 2 ** 32]
        after = left - np.cumsum(-(-e // div), 0)
        low = np.flatnonzero(after.min(1) < reserve)
        run = low[0] + 1 if len(low) else len(c)
        left, leak = after[run - 1], leak + (np.abs(values(c[:run])[:, :128]) ** 2).sum(0)
    return leak

def check_drain():
    for t, n, budget in [(2, 3, 1441100), (3, 5, 849300), (7, 10, 403500), (17, 25, 164900), (67, 100, 39300)]:
        rng, nu = np.random.default_rng(n), n - t + 1
        first = budget * 2 ** 32 // nu
        turns = lambda ledger, div: sum(sessions(rng, ledger, div) for _ in range(nu)).max() / budget   # k = 1, each honest maker in turn
        each = turns(first, 1)
        together = sessions(rng, first, nu ** 2).max() / nu / budget                                      # k = nu, all makers
        pooled = sessions(rng, nu * first, 1).max() / budget   # one Enter, then T - 1 false gifts, which Take drops, and all true ledgers
        full, rate = turns(budget * 2 ** 32, 1), turns(first, nu ** 2)
        print(f'drain, {t} of {n}: each honest maker in turn spends {each:.2f} B, all makers together {together:.3f} B, '
              f'one state on all gifts {pooled:.3f} B', 'pass' if each <= 1 and 0.98 < min(together, pooled) <= max(together, pooled) <= 1 else 'FAIL')
        print(f'  control, a ledger starts at B: {full:.1f} B for nu = {nu}; control, small sets pay the rate of D: {rate:.0f} B for nu^2 = {nu * nu}',
              'fail as they must' if full > 0.9 * nu and rate > 0.95 * nu * nu else 'DID NOT FAIL')
        count = first // (49 * 2 ** 32)                        # all sessions that a reserve of 49 allows are opened before the first Answer
        c = np.concatenate([challenges(rng, count) for _ in range(nu)])
        low = (np.abs(values(c[charge(c).max(1) <= 640])[:, :128]) ** 2).sum(0).max() / budget
        print(f'  control, a reserve of 49: {low:.3f} B on {count} open nonces of each maker', 'fails as it must' if low > 1 else 'DID NOT FAIL')

# ---------------------------------------------------------------- linear
P = 8380417
def reduce_rows(rows, order):
    """Row echelon form over F_P, with pivots taken in the given order of variables."""
    rows, out = [dict(r) for r in rows], []
    for v in order:
        piv = next((r for r in rows if r.get(v, 0) % P), None)
        if piv is None:
            continue
        rows.remove(piv)
        inv = pow(piv[v], -1, P)
        for r in rows:
            m = r.get(v, 0) * inv % P
            if m:
                for x, y in piv.items():
                    r[x] = (r.get(x, 0) - m * y) % P
        out.append((v, piv))
    return out
def add(a, b, m=1):
    for x, y in b.items():
        a[x] = (a.get(x, 0) + m * y) % P
    return a
def lagrange(points, i, x):
    v = 1
    for j in points:
        if j != i:
            v = v * (x - j) * pow(i - j, -1, P) % P
    return v

def linear_run(n, t, rng, broken=None):
    """One hidden piece a of an honest dealer p. Returns whether the view shows no form but the paid sums, whether it hides a,
    whether it shows each paid sum, and whether the values of Lemma 4 (a) hide a."""
    parties = list(range(1, n + 1))
    bad = set(rng.sample(parties, rng.choice([t - 1, t - 1, max(0, t - 2)])))
    good = [i for i in parties if i not in bad]
    p = rng.choice(good)
    free = [(p - 1 + d) % n + 1 for d in range(t - 1)]
    u = {j: {('u', j): 1} for j in parties}
    nodes = [0] + free
    def f(x):
        form = {'a': lagrange(nodes, 0, x)}
        for j in free:
            add(form, u[j], lagrange(nodes, j, x))
        return form
    view = [add(f(j), u[j], -1) for j in parties if j not in free] + [u[j] for j in bad]
    if broken == 'own key known':
        view.append(u[p])
    ell = lambda j: lagrange([0] + sorted(bad), 0, j) + (broken == 'a false l')
    order = [('u', j) for j in parties] + ['a']
    apart = all(v != 'a' for v, _ in reduce_rows(view + [add({'a': -ell(j) % P}, u[j]) for j in good], order))
    allowed = []
    for r in range(rng.randint(1, 4)):
        some = bad if rng.random() < 0.5 else set(rng.sample(sorted(bad), rng.randint(0, len(bad))))   # the corrupt signers
        low = 1 if broken == 'sets under T' else max(1, t - len(some))
        h = sorted(rng.sample(good, rng.randint(min(low, len(good)), len(good))))
        if len(h) < low:
            continue
        s = sorted(some | set(h))
        c = rng.randrange(1, P)
        answering = h if rng.random() < 0.6 else rng.sample(h, rng.randrange(len(h)))
        label = 0 if broken == 'masks not keyed on the request' else r
        nonce = 0 if broken == 'a nonce answers twice' else r
        for i in answering:
            z = add({('y', nonce, i): 1}, f(i), c * lagrange(s, i, 0) % P)
            for j in h:
                if j != i:
                    add(z, {('m', label, min(i, j), max(i, j)): 1}, 1 if j > i or broken == 'masks of one sign' else -1)
            view.append(z)
        if len(answering) == len(h) and len(s) >= t:
            allowed.append(add({'a': c}, {('y', nonce, i): 1 for i in h}))
    names = sorted({x for r in view + allowed for x in r} | {'a'}, key=str)
    hidden = [x for x in names if x != 'a' and x[0] in 'um']
    short = [x for x in names if x not in hidden]
    left = [r for v, r in reduce_rows(view, hidden + short) if v in short]
    rank = lambda rows: len(reduce_rows(rows, short))
    return rank(left + allowed) == rank(allowed), rank(left + [{'a': 1}]) > rank(left), rank(left + allowed) == rank(left), apart

def check_linear():
    cells = [(2, 2), (3, 2), (5, 3), (10, 7), (25, 17)]
    def rate(broken):
        rng = random.Random(2)
        runs = [linear_run(n, t, rng, broken) for n, t in cells for _ in range(60)]
        return sum(all(r) for r in runs), sum(not r[1] for r in runs), len(runs)
    ok, _, total = rate(None)
    print(f'linear: {ok} of {total} views show the paid sums and nothing else', 'pass' if ok == total else 'FAIL')
    for b in ['own key known', 'sets under T', 'masks not keyed on the request', 'a nonce answers twice', 'masks of one sign', 'a false l']:
        ok, piece, total = rate(b)
        print(f'  control, {b}: {total - ok} of {total} views fail a test, and {piece} give the piece', 'fails as it must' if ok < total else 'DID NOT FAIL')

# ---------------------------------------------------------------- defer
def check_defer():
    from decimal import Decimal, getcontext
    getcontext().prec = 80
    def rho(x, var):
        return (-(x * x) / (2 * var)).exp()
    def theta(centre, var, width):
        base = int(centre)
        return sum(rho(Decimal(j) - centre, var) for j in range(base - width, base + width + 1))
    def worst(sigma, g, centre_div):
        v, width = Decimal(sigma) ** 2, int(25 * sigma * (g + 1) ** 0.5)
        vc = v * g / (g + 1)
        z1, zg, zs = theta(Decimal(0), v, width), theta(Decimal(0), v * g, width), theta(Decimal(0), v * (g + 1), width)
        top = Decimal(0)
        for r in (-7, 0, 1, 5, 12):
            m = Decimal(r) / centre_div
            zc = theta(m, vc, width)
            for y in (-6, 0, 3, 9):
                real = rho(Decimal(y), v) * rho(Decimal(r - y), v * g) / (z1 * zg)
                ideal = rho(Decimal(r), v * (g + 1)) / zs * rho(Decimal(y) - m, vc) / zc
                top = max(top, abs((real / ideal).ln()))
        return top
    w = max(worst(3, g, g + 1) for g in (1, 2, 8))
    print(f'defer: largest |ln ratio| 2^{log2(w):.1f} at width 3', 'pass' if w < 2 ** -111 else 'FAIL')
    w = max(worst(3, g, g) for g in (1, 2, 8))
    print(f'  control, centre r/g: |ln ratio| {float(w):.2f}', 'fails as it must' if w > 0.1 else 'DID NOT FAIL')
    w = worst(1, 1, 2)
    print(f'  control, width 1: 2^{log2(w):.1f}', 'fails as it must' if w > 2 ** -111 else 'DID NOT FAIL')

if __name__ == '__main__':
    check_ledger()
    check_drain()
    check_linear()
    check_defer()
