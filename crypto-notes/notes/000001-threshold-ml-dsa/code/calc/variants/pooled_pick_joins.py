"""The joining forms of the exact test as a tree (proofs/glaze-pooled-pick.md, Fewer rounds), at the prime 524,243 * 2^53 + 1.

Run: python3 pooled_pick_joins.py   (seconds)
Six digits of 8 bits give g_i = [b_i > t_i] and, but for the lowest, e_i = [b_i >= t_i]. A form w + sum w_j x_j on bits x_j must be a nonzero square exactly where its
Boolean function is 1 and a non-square elsewhere, on all inputs, also on those such as g = 1, e = 0 that only a false report can give. The weights follow the rule of
pooled_pick_tables.py, and the least constant is found by search. Controls: each constant raised by one fails, and so does the tree with the join of e's left out."""
import itertools
import random

P = 524243 * 2 ** 53 + 1
chi = lambda x: {0: 0, 1: 1}.get(pow(x % P, (P - 1) // 2, P), -1)
JOINS = {"greater, on g0, e1, g1, e2, g2": ([1, 1, 2, 3, 5], lambda g0, e1, g1, e2, g2: g2 or (e2 and (g1 or (e1 and g0)))),
         "all at least, on e3, e4, e5": ([1, 1, 1], lambda a, b, c: a and b and c),
         "last, on low, all, high": ([1, 1, 2], lambda low, every, high: high or (every and low))}


def wrong(w0, w, f):
    return sum(chi(w0 + sum(a * x for a, x in zip(w, xs))) != (1 if f(*xs) else -1) for xs in itertools.product((0, 1), repeat=len(w)))


checks, found = [], {}
def check(name, ok):
    checks.append(ok)
    print("ok  " if ok else "FAIL", name)


for name, (w, f) in JOINS.items():
    found[name] = w0 = next(s * n for n in range(1, 10 ** 6) for s in (1, -1) if not wrong(s * n, w, f))
    check("%s: constant %d, weights %s, right and nonzero on all %d inputs" % (name, w0, w, 2 ** len(w)), not wrong(w0, w, f))
    check("control, the constant raised by one fails on %d inputs" % wrong(w0 + 1, w, f), wrong(w0 + 1, w, f) > 0)
forms = [(found[n], JOINS[n][0]) for n in JOINS]
nu, rng = 3, random.Random(1)
assert chi(nu) == -1


def test(form, bits, lie=False):
    """One test under a multiplier s^2 nu^beta. The shared bit is beta or 1 - beta by the reported character, so it is a bit whatever is reported."""
    beta, s = rng.getrandbits(1), rng.randrange(1, P)
    y = s * s * pow(nu, beta, P) * (form[0] + sum(a * x for a, x in zip(form[1], bits))) % P
    assert y
    return (1 + (-1 if lie else 1) * chi(y) * (1 - 2 * beta)) // 2


def tree(b, t, lies=0, skip=False):
    d = lambda x: [x >> 8 * i & 255 for i in range(6)]
    g, e = [int(x > y) for x, y in zip(d(b), d(t))], [int(x >= y) for x, y in zip(d(b), d(t))]
    for i in range(11):      # a false report on a test of the first round flips its bit
        if lies >> i & 1:
            if i < 6: g[i] ^= 1
            else: e[i - 5] ^= 1
    high, low = test(forms[0], [g[3], e[4], g[4], e[5], g[5]], lies >> 11 & 1), test(forms[0], [g[0], e[1], g[1], e[2], g[2]], lies >> 12 & 1)
    return test(forms[2], [low, 1 if skip else test(forms[1], e[3:], lies >> 13 & 1), high])


cases = []
for pattern in itertools.product((-1, 0, 1), repeat=6):      # each digit below, equal or above
    t = [rng.randrange(1, 255) for _ in pattern]
    cases.append((sum(x + s << 8 * i for i, (x, s) in enumerate(zip(t, pattern))), sum(x << 8 * i for i, x in enumerate(t))))
cases += [(0, 0), (2 ** 48 - 1, 2 ** 48 - 1), (2 ** 48 - 1, 0), (0, 2 ** 48 - 1)] + [(rng.getrandbits(48), rng.getrandbits(48)) for _ in range(300)]
check("the tree returns b > t on 48 bits in %d cases, all 729 patterns of digits among them" % len(cases), all(tree(b, t) == (b > t) for b, t in cases))
check("under each of 2^14 sets of false reports no test value is zero and the result is a bit", all(tree(*cases[i % len(cases)], lies=i) in (0, 1) for i in range(2 ** 14)))
check("control, with the join of e3, e4, e5 taken as 1 the tree errs", any(tree(b, t, skip=True) != (b > t) for b, t in cases))
print("products: 15 multipliers 31, eleven tests on 8 bits 88, joins %d, in all %d" % (5 + 5 + 3 + 3, 31 + 88 + 16))
print("%d of %d checks hold" % (sum(checks), len(checks)))
raise SystemExit(0 if all(checks) else 1)
