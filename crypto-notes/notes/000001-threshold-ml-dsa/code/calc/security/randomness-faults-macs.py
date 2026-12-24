#!/usr/bin/env python3
"""MACs and second computations against one faulty party beside the full bound of corrupt parties (security/randomness-faults.md).

Run: python3 randomness-faults-macs.py      (about two minutes)
A dealer hands out shares of each value x, of a key D and of the MAC D x. The parties form z = y + c s and its MAC share by share, open z - r for a
dealt mask r, check the MAC on this opening, and open r only if the check passes. The dealer and the channels are ideal. The check shows its verdict
alone, unless a line says that it opens its sum. Additive shares lie among three parties, of which two are corrupt. Shamir shares of degree f lie
among 2f + 1 parties, of which f are corrupt, and open as weighted sums, unless a line says that points open one by one. The party after the corrupt ones is
honest and faulty. The corrupt parties know the fault and read their own shares and the messages alone. In parts 3 and 5 the values are those of
ML-DSA-65 modulo q under six keys D, the nonce is a rounded normal draw at the width of Moulin's first parameter set, no rejection test runs, and
'the key' is a forgery that the package cryptography accepts.
"""
import math
import sys

import numpy as np

import _mldsa65 as M
from _faults_pieces import forges

q, bad = M.Q, []


def expect(holds, text):
    print(text if holds else "UNEXPECTED " + text, flush=True)
    bad.extend([] if holds else [text])


class Form:
    """A way of sharing. weight[j] opens a value as a sum. The share of the faulty party is own times the value plus part[j] times the corrupt shares."""

    def __init__(self, name, p, f=0, extra=0):
        self.name, self.p, self.degree = name, p, f + extra
        self.parties = list(range(1, 2 * self.degree + 2 if f else 4))
        self.corrupt = self.parties[:f or 2]
        self.faulty = self.corrupt[-1] + 1
        self.weight = dict(zip(self.parties, M.lagrange(self.parties, 0, p) if f else [1] * 3))
        self.own, *part = M.lagrange([0] + self.corrupt, self.faulty, p) if f else [1, -1, -1]
        self.part = dict(zip(self.corrupt, part))

    def share(self, x, rng):
        p, draws = self.p, [rng.integers(0, self.p, np.shape(x)) for _ in range(self.degree or 2)]
        if not self.degree:
            return dict(zip(self.parties, draws + [(x - sum(draws)) % p]))
        return {j: (x + sum(a * pow(j, k + 1, p) % p for k, a in enumerate(draws))) % p for j in self.parties}

    def total(self, points): return sum(self.weight[j] * points[j] % self.p for j in self.parties) % self.p
    def known(self, points): return sum(self.part[j] * points[j] % self.p for j in self.corrupt) % self.p


class Run:
    """One opening of z = y + c s. D has the shape (keys, 1, ...), and times(c, x) is the product by a public factor."""

    def __init__(self, form, rng, D, y, s, times):
        p, self.form, self.times = form.p, form, times
        r = rng.integers(0, p, np.shape(y))
        self.D, self.y, self.s, self.r = (form.share(x % p, rng) for x in (D, y, s, r))
        self.Dy, self.Ds, self.Dr = (form.share(D * (x % p) % p, rng) for x in (y, s, r))

    def local(self, j, c):
        """The share of z - r and of its MAC at party j, which reads the factor c."""
        p = self.form.p
        return (self.y[j] + self.times(c, self.s[j]) - self.r[j]) % p, (self.Dy[j] + self.times(c, self.Ds[j]) - self.Dr[j]) % p

    def opened(self, parts, lie=0, cover=0):
        """The sum of the check and the value z. The first corrupt party adds lie to the opening and cover to the check."""
        form = self.form
        u = (form.total({j: x[0] for j, x in parts.items()}) + lie) % form.p
        check = (form.total({j: (x[1] - self.D[j] * u) % form.p for j, x in parts.items()}) + cover) % form.p
        return check, (u + form.total(self.r)) % form.p

    def follow(self, d):
        """What the corrupt parties add if the faulty party reads the factor c + d. They cancel the part of its error that their shares give."""
        form = self.form
        w = -form.weight[form.faulty] % form.p
        return tuple(w * self.times(d, form.known(x)) % form.p for x in (self.s, self.Ds))


def forms(p): return Form("additive", p), Form("Shamir, f = 1", p, 1), Form("Shamir, f = 2", p, 2)
def scalar(c, x): return c * x


print("Part 1. False values that pass, of 20,000 openings modulo 101. One in 101 is 198.")
for form in forms(101):
    n = {}
    for fault in ("no fault", "added error", "added error, and a guess", "error in the MAC, and a guess", "wrong c", "wrong c, followed"):
        rng = np.random.default_rng(1)
        D, y, s, c, d = rng.integers(0, 101, (1, 20000)), *rng.integers(0, 101, (3, 20000)), rng.integers(1, 101, 20000)
        run = Run(form, rng, D, y, s, scalar)
        parts = {j: run.local(j, c + d * (j == form.faulty and "wrong c" in fault)) for j in form.parties}
        if "added" in fault:
            parts[form.faulty] = (parts[form.faulty][0] + d) % 101, parts[form.faulty][1]
        if "MAC" in fault:
            parts[form.faulty] = parts[form.faulty][0], (parts[form.faulty][1] + d) % 101
        move = run.follow(d) if "followed" in fault else rng.integers(0, 101, (2, 20000)) if "guess" in fault else (0, 0)
        check, z = run.opened(parts, *move)
        n[fault] = int(((check[0] == 0) & (z != (y + c * s) % 101)).sum()), int((check[0] == 0).sum())
    expect(n["no fault"] == (0, 20000) and n["wrong c, followed"][1] == 20000 and all(n[x][0] < 260 for x in list(n)[1:5]),
           "%-13s | " % form.name + "; ".join("%s %d" % (x, k[0]) for x, k in n.items()) + " (here all 20,000 pass, and the value is true where s = 0)")

print("Part 2. A corrupt party fails one check with an error of its own, and then lies again. False values that pass, of 1,000 modulo q.")
for opens, again in ((True, False), (True, True), (False, False)):
    rng, form = np.random.default_rng(2), Form("additive", q)
    D, e = rng.integers(1, q, (1, 1000)), rng.integers(1, q, (2, 1000))
    first = Run(form, rng, D, *rng.integers(0, q, (2, 1000)), scalar)
    check, _ = first.opened({j: first.local(j, 7) for j in form.parties}, e[0])
    guess = -check * M.inverse(e[0]) % q if opens else rng.integers(1, q, (1, 1000))
    second = Run(form, rng, rng.integers(1, q, (1, 1000)) if again else D, *rng.integers(0, q, (2, 1000)), scalar)
    n = int((second.opened({j: second.local(j, 7) for j in form.parties}, e[1], guess * e[1] % q)[0] == 0).sum())
    expect(n == 1000 * (opens and not again), "the check %s, and the key D %s: %d" % ("opens its sum" if opens else "shows its verdict alone", "is new" if again else "stays", n))

print("Part 3. The faulty party reads a constant in place of c. Seeds on which one response gives the key, of 5.")
NINTH, WIDTH = round(q / 9), math.sqrt(472433829120) / 10


def ring(form, seed):
    rng = np.random.default_rng(seed)
    key, y = M.Key(rng), np.rint(rng.normal(0, WIDTH, (5, 256))).astype(np.int64)
    return rng, key, Run(form, rng, rng.integers(1, q, (6, 1, 1)), y, key.s1, M.mul), M.sample_in_ball(rng.bytes(48))


def nearest(z, step):
    """The value s in -4 to 4 for which s times step lies nearest to each coefficient."""
    s = np.arange(-4, 5)
    return s[np.abs(M.centre(z[..., None] - step * s)).argmin(-1)]


def gain(form):
    """The error of the faulty party enters the opened value with this factor, once the corrupt parties follow."""
    return form.weight[form.faulty] * form.own % q


def constant(form, seed, value, fault=True, follows=True):
    rng, key, run, c = ring(form, seed)
    wrong = value * (np.arange(256) == 0)
    parts = {j: run.local(j, wrong if j == form.faulty and fault else c) for j in form.parties}
    check, z = run.opened(parts, *(run.follow(wrong - c) if follows else (0, 0)))
    found = nearest(z, gain(form) * value % q)
    return (False, 0, False) if check.any() else (True, int((found == key.s1).sum()), forges(key.pk, found, rng))


for form in forms(q):
    g = gain(form)      # If 3 divides it, the multiples of g q / 9 show s modulo 3 at most, and the constant q / 9g serves.
    for value, name in ((NINTH, "q/9"),) + ((NINTH * pow(g, -1, q) % q, "q/9 divided by %d" % g),) * (g % 3 == 0):
        got = [constant(form, seed, value) for seed in range(5)]
        controls = [sum(constant(form, seed, value, *x)[0] for seed in range(5)) for x in ((True, False), (False, True))]
        plain = [constant(form, seed, value, False, False) for seed in range(5)]
        expect(all(x[0] for x in got) and sum(x[2] for x in got) == 5 * (value != NINTH or g % 3 > 0) and not any(controls) and all(x[0] and not x[2] for x in plain),
               "%s, factor %d, %s: the check passes on %d, the key on %d, at least %d of 1,280 coefficients | controls: corrupt parties that do not follow pass on %d; following with no fault passes on %d; an honest run gives the key on %d"
               % (form.name, g, name, sum(x[0] for x in got), sum(x[2] for x in got), min(x[1] for x in got), *controls, sum(x[2] for x in plain)))


def points(form, seed, fault):
    """Points open one by one and must lie on a polynomial of degree f. The corrupt parties speak last and fit their points to the f + 1 honest ones.
    Their true points and the f sound ones also fix the point that the faulty party should have sent. It gives the verdict of the check and the key."""
    rng, key, run, c = ring(form, seed)
    wrong = c.copy()
    wrong[np.flatnonzero(c)[0]] *= -1
    wrong = NINTH * (np.arange(256) == 0) if fault == "q/9" else wrong      # With no fault the move still takes the flipped sign.
    parts, honest = {j: run.local(j, wrong if j == form.faulty and fault != "no fault" else c) for j in form.parties}, form.parties[form.degree:]
    u = M.interpolate(honest, [parts[j][0] for j in honest], 0)
    passes = not M.interpolate(honest, [(parts[j][1] - run.D[j] * u) % q for j in honest], 0).any()
    others = [j for j in form.parties if j != form.faulty][:form.degree + 1]
    share = M.divide(parts[form.faulty][0] - M.interpolate(others, [parts[j][0] for j in others], form.faulty), wrong - c)
    return passes, share is not None and forges(key.pk, M.centre((share - form.known(run.s)) % q * pow(form.own, -1, q)), rng)


for form in forms(q)[1:]:
    got = {fault: np.sum([points(form, seed, fault) for seed in range(5)], 0) for fault in ("q/9", "one flipped sign", "no fault")}
    expect([tuple(x) for x in got.values()] == [(0, 5), (0, 5), (5, 0)],
           "%s, points that open one by one under a test of degree | " % form.name + "; ".join("%s: the check passes on %d, and the first opening gives the key on %d" % (k, *x) for k, x in got.items()))

print("Part 4. One value s, shared anew at degree 2 under a new key D in each batch, beside a uniform y. Candidates for s that fit all verdicts.")
FAULTS = {"a low bit stuck at 0": lambda x: x & ~1, "bit 3 stuck at 0": lambda x: x & ~8, "an added error": lambda x: x + 1}


def batch(form, rng, s, fault):
    """The verdict of one batch and the shares of s at the corrupt parties."""
    run = Run(form, rng, rng.integers(1, form.p, (1,)), rng.integers(0, form.p), s, scalar)
    run.s[form.faulty] = fault(run.s[form.faulty])
    return bool(run.opened({j: run.local(j, 1) for j in form.parties})[0].any()), {j: run.s[j] for j in form.corrupt}


def candidates(seed, fault, extra=0, short=False, p=65537):
    """The move takes the share of the faulty party as the affine image of each candidate. It gives the counts after 10, 100 and 1,000 batches, and whether s stays."""
    rng, form, model = np.random.default_rng(seed), Form("", p, 2, extra), Form("", p, 2)
    left, out = np.arange(-4, 5) % p if short else np.arange(p), []
    s = rng.choice(left)
    for b in range(1, 1001):
        failed, mine = batch(form, rng, s, fault)
        image = (model.own * left + model.known(mine)) % p
        left = left[(fault(image) != image) == failed]
        out += [len(left)] * (b in (10, 100, 1000))
    return out, s in left


for short, fault, most in ((False, "a low bit stuck at 0", 1000), (True, "a low bit stuck at 0", 5), (True, "bit 3 stuck at 0", 1)):
    got = [candidates(seed, FAULTS[fault], 0, short) for seed in range(25)]
    expect(all(x[1] and x[0][2] <= most for x in got), "modulo 65,537, s %s, %s, 25 seeds, least, median and most: " % ("in -4 to 4" if short else "uniform", fault)
           + "; ".join("%d, %d, %d after %d batches" % (x.min(), np.median(x), x.max(), b) for x, b in zip(np.array([x[0] for x in got]).T, (10, 100, 1000))))
got = [candidates(0, FAULTS["an added error"], 0, short) for short in (False, True)]
expect(got == [([65537] * 3, True), ([9] * 3, True)], "control, an added error, which fails each check whatever s is: %d, %d and %d, and for s in -4 to 4 %d, %d and %d" % (*got[0][0], *got[1][0]))
got = [candidates(seed, FAULTS["a low bit stuck at 0"], 1) for seed in range(25)]
expect(not any(x[1] for x in got), "control, one degree more: the same move, which takes degree 2, keeps the true value on %d of 25 seeds" % sum(x[1] for x in got))
for extra in (0, 1):      # For each candidate, the number of polynomials through it and the corrupt points that give the verdict.
    rng, form, even = np.random.default_rng(4), Form("", 257, 2, extra), 0
    s, grid = rng.integers(0, 257), np.arange(257)
    for _ in range(100):
        failed, mine = batch(form, rng, s, FAULTS["a low bit stuck at 0"])
        w = M.lagrange([0, 1, 2, 9][:3 + extra], form.faulty, 257)
        image = (w[0] * grid[:, None] + w[1] * mine[1] + w[2] * mine[2] + (w[3] * grid[None, :] if extra else 0)) % 257
        even += len(set(((image & 1 == 1) == failed).sum(1))) == 1
    expect(even == 100 * extra, "counted modulo 257, degree %d: batches of 100 whose verdict is equally likely for all candidates: %d" % (2 + extra, even))

print("Part 5. The faulty party loses its share of the nonce. Seeds on which one response gives the key, of 5.")


def second(seed, how, fault):
    """A wipe in memory strikes all computations, and a passing fault skips the nonce in the first one alone. Only how guards the opening of r."""
    form = Form("additive", q)
    rng, key, run, c = ring(form, seed)
    i = form.faulty
    run.y[i] = run.y[i] * (fault != "wiped")
    parts = {j: run.local(j, c) for j in form.parties}
    if fault == "passing":
        parts[i] = (parts[i][0] - run.y[i]) % q, parts[i][1]
    b = rng.integers(0, q, (2, 5, 256)) * (how == "blinded")
    again = ((run.y[i] + b[0]) + M.mul(c, run.s[i] + b[1]) - run.r[i] - b[0] - M.mul(c, b[1])) % q
    check, z = run.opened(parts)
    passes = {"MAC": not check.any(), "skipped": True}.get(how, (again == parts[i][0]).all())
    return bool(passes) and forges(key.pk, M.divide(z - sum(run.y[j] for j in form.corrupt), c), rng)


for how, text, wanted in (("again", "a second computation from the same memory", [5, 0, 0]), ("blinded", "the same under blinds", [5, 0, 0]),
                          ("MAC", "control, the check on the MAC share", [0, 0, 0]), ("skipped", "a worker that skips this check", [5, 5, 0])):
    n = [sum(second(seed, how, fault) for seed in range(5)) for fault in ("wiped", "passing", "")]
    expect(n == wanted, "%s: %d after a wipe in memory, %d after a passing fault in the first computation, %d with no fault" % (text, *n))
sys.exit(1 if bad else 0)
