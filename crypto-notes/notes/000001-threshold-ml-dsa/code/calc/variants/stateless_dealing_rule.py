"""Attacks on a lasting shared key in place of seeds, and cases of the rule on re-dealing (proofs/stateless-dealing.md).

Run:  python3 stateless_dealing_rule.py   (under a minute)

A form computes on values in the clear and gives the adversary its openings only, so sharings, products and tags are ideal. A form has no check or test but those that its line names, and a test
is an ideal refusal. Of 25 dealers 8 are corrupt, and all add to each dealt value. An honest part is a hash of the dealer's seed and the history, so it repeats with the request, and the adversary
names the parts of the cheaters in each run. A move gets the function ask and public values. Each line sets a form that breaks the rule beside forms that keep it, but for two lines on one form.
"Another secret fits" counts the places at which a form with another secret gives equal openings in all runs of the move.
The modulus is that of ML-DSA. Keys, nonces, matrices and challenges have the sizes of ML-DSA-65, apart from the moves by linearization, which take keys of 6 to 32 values.
"""
import sys
from itertools import combinations_with_replacement
from math import factorial

from _seeded_tools import solved
from _unaided_gyre import *

N, F, P8, ARC, T, bad = 25, 8, (Q - 1) // 8, 523579, 300, []
GOOD, INV8, RHO = range(F + 1, N + 1), pow(8, -1, Q), bytes(32)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def honest(n, *label): return np.array([1 + stream(n, "seed", i, *label) % (Q - 1) for i in GOOD])
def join(how, parts): return parts.sum(0) % Q if how == "added" else functools.reduce(lambda a, b: a * b % Q, parts)
def sign_bit(a): return (a <= Q // 2) * 1      # the bit of the square gadget: whether a is the smaller root
def bits(v): return v[..., None] >> np.arange(23) & 1
def secret(n, *label): return stream(n, "secret", *label) % 9 - 4
def ball(*label): return sample_in_ball(flow(48, *label))
def half(k, n): return abs(k - n / 2) < 2 * n ** .5


class Form:
    """The runs of one move. first holds the secret of the first run, for the judge."""

    def __init__(f, run): f.run, f.seen, f.first, f.count = run, [], None, 0

    def ask(f, *x):
        out, hidden = f.run(*x)
        f.first, f.count = hidden if f.first is None else f.first, f.count + 1
        f.seen.append(out)
        return out


def play(move, run):
    """The guess of the move, and the form after it."""
    f = Form(run)
    return move(f.ask), f


def right(move, run):
    got, f = play(move, run)
    return int((got == f.first).sum())


def fits_too(move, run, other):
    """The number of places at which two forms have other secrets and equal openings in all runs."""
    f, g = play(move, run)[1], play(move, other)[1]
    return int(((f.first != g.first) & np.all([np.all(x == y, axis=0) if np.ndim(x) > 1 else x == y for x, y in zip(f.seen, g.seen)], axis=0)).sum())


def shifted(ask):
    """Two runs, between which one cheater adds d to its part."""
    own, d = 1 + stream(F * T, "own").reshape(F, T) % (Q - 1), 1 + stream(T, "d") % 1000
    return ask(own), ask(np.append([(own[0] + d) % Q], own[1:], 0)), d


# values dealt under one history, opened twice

def additive(t=0):
    x, h = (stream(T, "x") + t) % Q, honest(T, "V", "r")
    h[0] += t
    return lambda own: ((x - join("added", np.append(h, own, 0))) % Q, x)


def square(how, t=1):
    h = honest(T, "V", "a")
    h[0] = h[0] * t % Q

    def run(own):
        a = stream(T, "label") if how == "fixed" else join(how, np.append(h, own, 0))
        return a * a % Q, sign_bit(a)
    return run


def root_move(ask):
    o, o2, d = shifted(ask)
    return sign_bit((o2 - o - d * d) % Q * inv(2 * d) % Q)


def product(how, t=1):
    x, h = (1 + stream(T, "x") % (Q - 1)) * t % Q, honest(T, "V", "r")
    h[0] = h[0] * pow(t, -1, Q) % Q
    return lambda own: (x * join(how, np.append(h, own, 0)) % Q, x)


def quotient_move(ask):
    o, o2, d = shifted(ask)
    return (o2 - o) * inv(d) % Q


def slot(how, t=0):
    """D = x - R. The bits of R are sums modulo 2 of dealt bits or signs of values with multiplied parts, and then slots of q or more are dropped in the open and the others serve in order.
    Or R is the sum of values that are dealt whole. The numbers of the slots that serve open beside D, and so do the squares."""
    x, h = (stream(T, "x") + t) % Q, honest((T + 9) * 23, "V", "R").reshape(-1, T + 9, 23)

    def run(own):
        if how == "whole":
            return np.array([(x - (h[:, :T, 0].sum(0) + t + number(own[:, :T] % 2).sum(0))) % Q, np.arange(T)]), x
        a = join("multiplied", np.append(h, own, 0))
        R = ((sign_bit(a) if how == "signs" else (h.sum(0) + own.sum(0)) % 2) << np.arange(23)).sum(1)
        kept = np.flatnonzero(R < Q)[:T]
        return np.array([(x - R[kept]) % Q, kept] + list((a * a % Q)[kept].T) * (how == "signs")), x
    return run


def flip_move(ask):
    """One cheater puts q less its part in all 23 places of a slot, which flips a bit and negates a factor. If all bits of R flip, R + R' = 2^23 - 1. A slot that the flip drops is left as it was."""
    own = 1 + stream(F * (T + 9) * 23, "own").reshape(F, T + 9, 23) % (Q - 1)
    flip = lambda at: ask(np.append([np.where(np.isin(np.arange(T + 9), at)[:, None], Q - own[0], own[0])], own[1:], 0))[:2]
    D, kept = ask(own)[:2]
    D2, then = flip(kept)
    if not np.array_equal(kept, then):
        D2 = flip(np.intersect1d(kept, then))[0]
    return (D + (2 ** 23 - 1 - D + D2) * HALF) % Q


def weighted(late, t=0):
    """x - alpha r, with alpha from the history or from all headers."""
    alpha = lambda own: 1 + stream(T, "alpha", "V", own if late else None) % (Q - 1)
    x, h = (stream(T, "x") + alpha(None) * t) % Q, honest(T, "V", "r")
    h[0] += t
    return lambda own: (np.array([(x - alpha(own) * join("added", np.append(h, own, 0))) % Q, alpha(own)]), x)


def weight_move(ask):
    own = stream(F * T, "own").reshape(F, T)
    (o, a), (o2, a2) = ask(own), ask(np.append([own[0] + 1], own[1:], 0) % Q)
    r = (o - o2 - a2) % Q * inv(a2 - a) % Q
    return (o + a * r) % Q


def live(late):
    """A mask from the 17 dealers that a request names, by one row of the matrix on their numbers. The known parts of the cheaters are left out."""
    x = stream(50, "x")
    return lambda S: ((x - sum(i ** 3 * v for i, v in zip(GOOD, honest(50, "V", None if late else S)) if i in S)) % Q, x)


def set_move(ask):
    sets = [tuple(sorted(np.argsort(stream(N, "set", k))[:2 * F + 1] + 1)) for k in range(30)]
    got = solved(np.array([[1] + [-i ** 3 * (i in S) for i in GOOD] for S in sets]), np.array([ask(S) for S in sets]))
    return got.get(0, zeros(50) - 1)


# openings that are algebraic in a lasting key

def linear(fresh):
    """psi = xi + 8 c s1 on each attempt. xi is zeta, or zeta with three fresh low bits. The key has six ring elements."""
    k, s1 = stream(1536, "k").reshape(6, 256), secret(1280, "s1")

    def run(a):
        g, c = stream(5 * 1536, "G", a).reshape(5, 6, 256), ball("c", a)
        xi = back((g * k % Q).sum(1) % Q)
        xi = xi - xi % 8 + stream(1280, "low", a) % 8 if fresh else xi
        return (g, c, (xi + 8 * by(c, s1)) % Q), np.append(k, s1 % Q)
    return run


def linear_move(ask):
    seen, out = [(g, 8 * fwd(c) % Q, fwd(psi).reshape(5, 256)) for g, c, psi in map(ask, range(3))], zeros(11, 256)
    for i in range(256):      # one system on 11 unknowns for each slot of the transform
        got = solved(np.concatenate([np.append(g[:, :, i], c[i] * np.eye(5, dtype=np.int64), 1) for g, c, _ in seen]), np.concatenate([v[:, i] for _, _, v in seen])[:, None])
        out[:, i] = [got[j][0] for j in range(11)]
    return np.append(out[:6], back(out[6:]))


def algebraic(n, gate, keyed=True):
    """An opening of gate(zeta, label) for zeta = <G(label), k>, or for a hash of the label. The judge holds zeta at ten other labels."""
    G, k = lambda x: stream(n, "G", x), stream(n, "k")
    zeta = lambda x: int((G(x) * k % Q).sum() % Q if keyed else stream(1, "hash", x)[0])
    return lambda x: ((G(x), gate(zeta(x), x) % Q), np.array([zeta(("next", i)) for i in range(10)]))


def masked(values): return lambda z, x: z * (values[int(stream(1, "pick", x)[0]) % len(values)] if values else 1 + int(stream(1, "mask", x)[0]) % (Q - 1))


def monomials(g, d):
    """The coefficients of <g, k>^d on the monomials of degree d."""
    out = []
    for m in combinations_with_replacement(range(len(g)), d):
        w = factorial(d)
        for i in set(m):
            w = w // factorial(m.count(i))
        out.append(functools.reduce(lambda a, i: a * int(g[i]) % Q, m, w))
    return out


def guess(n, k): return np.array([(stream(n, "G", ("next", i)) * k % Q).sum() % Q for i in range(10)])


def power_move(n, m, count, bare=False):
    """Openings of zeta^m, bare or as the power m of zeta under a root of unity of order m, for m = 2 or 3."""
    def move(ask):
        seen = [ask(x) for x in range(count)]
        got = solved(np.array([monomials(g, m) for g, _ in seen]), np.array([[o if bare else pow(o, m, Q)] for _, o in seen]))
        first = np.array([got.get(i, [0])[0] for i in range(n)])      # k_0^(m - 1) k_i
        k0 = max(int(roots()[first[0]]), 0) if m == 2 else pow(int(first[0]), pow(3, -1, (Q - 1) // 3), Q)
        return guess(n, first * inv(k0 ** (m - 1) % Q) % Q)
    return move


def mask_move(n, values, count):
    def move(ask):
        A, y = [], []
        for g, o in map(ask, range(count)):
            co = [1]      # the product of r zeta - o over the values r
            for r in values:
                co = [(a * -o + b * r) % Q for a, b in zip(co + [0], [0] + co)]
            A, y = A + [[co[d] * w % Q for d in range(1, len(co)) for w in monomials(g, d)]], y + [[-co[0]]]
        got = solved(np.array(A), np.array(y))
        return guess(n, np.array([got.get(i, [0])[0] for i in range(n)]))
    return move


def views(keyed):
    """One product under the masks <G(V), k'> of many histories, or under hashes of the histories."""
    xy, k = stream(1, "xy"), stream(32, "k")
    return lambda V: ((g := stream(32, "G", V), (xy - ((g * k % Q).sum() if keyed else stream(1, "hash", V))) % Q), xy)


def views_move(ask):
    seen = [ask(V) for V in range(33)]
    return solved(np.array([np.append(1, -g) for g, _ in seen]), np.array([o for _, o in seen])).get(0, np.array([-1]))


def local(checked):
    """A nonce that adds the rounded shares of 25 parties, under the two tests of norms on true values. A cheater shifts its rounded share, unless shares are checked."""
    s1, s2, A = secret(1280, "s1"), secret(1536, "s2"), matrix(RHO)

    def run(msg, shift):
        if checked and shift.any():
            return None, s1
        y = centre(sum(P8 * stream(1280, "share", i, msg) // Q for i in range(N)) + shift, P8)
        w = times(A, y)
        c = sample_in_ball(challenge(flow(64, msg), high_bits(w)))
        z, r = y + centre(by(c, s1)), (w - by(c, s2)) % Q
        return ((z, c) if np.abs(z).max() <= ARC and np.abs(centre(r - high_bits(w) * 2 * G2)).max() < G2 - BETA else None), s1
    return run


def local_move(ask):
    msg, (z, c) = next((m, o) for m in range(99) if (o := ask(m, zeros(1280))))
    for i in range(60):
        shift = (np.arange(1280) == i) * 1
        if o := ask(msg, shift):
            return centre(over(z - o[0] + shift, c - o[1]))
    return zeros(1280) + Q


# slots of the seedless form

def nonce(z1, R, D): return ((z1 - (D + R - (R > Q - 1 - D)) % 8 + (R == Q - 1 - D)) % Q * INV8 - P8 // 2) % Q      # from zeta', the value of the bits of the slot and the returned D


def early(late, checked=False):
    """The coordinator returns D + d. The slots of the rounding read the history after D, or precede it. A check before them refuses a false D, or is absent."""
    z1, R = stream(1280, "zeta"), join("added", honest(1280, "V", "nonce"))

    def run(d):
        if checked and d.any():
            return None, z1
        return ((Q - 1) // 2 - 16 * times(matrix(RHO), nonce(z1, R, (z1 - R + d) % Q)) - join("added", honest(1536, "V", d if late else None))) % Q, z1
    return run


def search(moved, top):
    """For each place the least value in 0 to top at which moved gives True."""
    lo, hi = 0 * top, top
    while (lo < hi).any():
        mid = (lo + hi) // 2
        got = moved(mid)
        lo, hi = np.where(got | (lo == hi), lo, mid + 1), np.where(got, mid, hi)
    return lo


def early_move(ask):
    true, A = ask(zeros(1280)), matrix(RHO)[:5].transpose(2, 0, 1)
    step = lambda d: d * 0 if (o := ask(d)) is None else centre(back(solve(A, fwd((o - true)[:1280] * HALF % Q).reshape(5, 256).T).T))      # 8 (y - y'), since the opening moves by 16 A (y - y')
    t = search(lambda t: step(8 * t) != 0, zeros(1280) + P8)
    seen, low = [step(zeros(1280) + d) for d in range(1, 8)], lambda v: v % Q % 8 - (v % Q == Q - 1)
    out = zeros(1280) - 1
    for k in range(8):
        z = Q - 1 - 8 * t + k
        out = np.where(np.all([low(z + d) - low(z) == x for d, x in enumerate(seen, 1)], 0), z, out)
    return out


def arc(late, checked=False):
    """psi less a slot, under the true challenge and under one from a false w1. The slot reads the challenge, or precedes it. A test of E refuses a false w1, or is absent. No response is released."""
    s1, zeta = secret(1280, "s1"), stream(1280, "zeta")
    w1 = high_bits(times(matrix(RHO), P8 * zeta // Q - P8 // 2))

    def run(lie):
        if checked and lie.any():
            return None, s1
        c = sample_in_ball(challenge(bytes(64), (w1 + lie) % 16))
        return (c, (zeta + 8 * by(c, s1) - join("added", honest(1280, "V", c if late else None))) % Q), s1
    return run


def arc_move(ask):
    (c, o), other = ask(zeros(1536)), ask((np.arange(1536) == 0) * 1)
    return centre(over((o - other[1]) * INV8 % Q, c - other[0])) if other else zeros(1280) + Q


def apart(how):
    """A cheater deals the bits of v for the slot of one coefficient, and the residue 0. The residue counts as dealt, is tested against the bits, or is formed from them. w1 opens."""
    z1, R = stream(1280, "zeta"), join("added", honest(1280, "V", "nonce"))

    def run(i, v):
        if how == "tested" and v:
            return None, z1[:40] // 8
        B = (R + v * (np.arange(1280) == i)) % Q
        return high_bits(times(matrix(RHO), nonce(z1, B, (z1 - (R if how == "dealt" else B)) % Q))), z1[:40] // 8
    return run


def apart_move(ask):
    true = ask(0, 0)
    return np.array([P8 - search(lambda d: np.array_equal(ask(i, 8 * int(d[0]) + 1), true) + zeros(1) > 0, zeros(1) + P8)[0] for i in range(40)])


def rounding(exact, count=3000):
    """The attempts in which two histories, each with its own slots and digits, give two values of w1 on one w, which is drawn uniform."""
    rng, two, true = np.random.default_rng(1), 0, 0
    for _ in range(count):
        w, out = rng.integers(0, Q, 1536), []
        for _ in range(2):
            R, u = rng.integers(0, Q, 1536), rng.integers(0, 16, 1536)
            if exact:
                D = ((Q - 1) // 2 - 16 * w - R) % Q
                out.append((D + R - (R > Q - 1 - D)) % 16)
            else:
                D = (16 * (w + NINE["v0"]) + u - R) % Q
                out.append((digit_of_gyre(bits(u)[:, :4], bits(R), D) - D) % 16)
        two, true = two + (out[0] != out[1]).any(), true + (out[0] == high_bits(w)).all()
    return int(two), int(true)


if __name__ == "__main__":
    a, b = (right(linear_move, linear(x)) for x in (False, True))
    check("psi over a nonce that is linear in the key: three attempts give %d of the 2816 values of k and s1, and %d with fresh low bits" % (a, b), a == 2816 and b == 0)
    a, b = int((play(lambda ask: (x := shifted(ask))[0] - x[1] - x[2], additive())[0] % Q == 0).sum()), fits_too(shifted, additive(), additive(5))
    check("an additive mask: the opening moves by the known shift at %d of %d places, and another secret fits at %d" % (a, T, b), a == b == T)
    a, b, c, d = *(right(root_move, square(x)) for x in ("added", "fixed", "multiplied")), fits_too(root_move, square("multiplied"), square("multiplied", Q - 1))
    check("a bare square: the bit is right at %d of %d places with added parts, %d with an input fixed by the label, %d with multiplied parts, where another secret fits at %d" % (a, T, b, c, d), a == d == T and half(b, T) and half(c, T))
    a, b, c = right(quotient_move, product("added")), right(quotient_move, product("multiplied")), fits_too(quotient_move, product("multiplied"), product("multiplied", 2))
    check("a multiplicative mask: x at %d of %d places with added parts, and %d with multiplied parts, where another secret fits at %d" % (a, T, b, c), a == c == T and b == 0)
    a, b, c, d = *(right(flip_move, slot(x)) for x in ("xor", "signs", "whole")), fits_too(flip_move, slot("whole"), slot("whole", 5))
    check("a slot whose bits a cheater flips: the value under it at %d of %d places for sums modulo 2, %d for bits from squares, %d for values dealt whole, where another secret fits at %d" % (a, T, b, c, d), min(a, b) > T - 3 and d == T and c == 0)
    a = play(flip_move, slot("signs"))[1].seen
    check("the negated parts leave all squares as they were", np.array_equal(a[0][1:], a[-1][1:]) and (a[0][0] != a[-1][0]).sum() > T - 3)
    a, b, c = right(weight_move, weighted(True)), right(weight_move, weighted(False)), fits_too(weight_move, weighted(False), weighted(False, 5))
    check("a coefficient of the mask: x at %d of %d places if it is hashed from all headers, and %d if the history fixes it, where another secret fits at %d" % (a, T, b, c), a == c == T and b == 0)
    a, b = right(set_move, live(True)), right(set_move, live(False))
    check("sets of 17 dealers in 30 runs: the masked value at %d of 50 places if the set is named after the dealing, and %d if the history holds it" % (a, b), a == 50 and b == 0)
    unity = lambda m: [pow(10, (Q - 1) // m * j, Q) for j in range(m)]
    up_to = lambda m, got, f: int(max((got * w % Q == f.first).sum() for w in unity(m)))
    a, b = (up_to(2, *play(power_move(12, 2, 78, True), algebraic(12, lambda z, x: z * z, keyed))) for keyed in (True, False))
    check("squares of values linear in a key of 12 values: 78 openings, one for each monomial of degree 2, give %d of 10 further values up to one sign, and %d on hashed values" % (a, b), a == 10 and b == 0)
    for n, m, k in ((12, 2, 78), (6, 3, 56)):
        a, b = (up_to(m, *play(power_move(n, m, k), algebraic(n, masked(x)))) for x in (unity(m), ()))
        check("a mask from the %d roots of unity of order %d on a key of %d values: %d openings give %d of 10 further values up to one such root, and %d under a uniform mask" % (m, m, n, k, a, b), a == 10 and b == 0)
    for n, values, k in ((12, (1, 5), 90), (6, (1, 5, 25), 83)):
        a, b = (right(mask_move(n, values, k), algebraic(n, masked(x))) for x in (values, ()))
        check("a mask from the values %s on a key of %d values: %d openings give %d of 10 further values, and %d under a uniform mask" % (values, n, k, a, b), a == 10 and b == 0)
    a, b = right(views_move, views(True)), right(views_move, views(False))
    check("masks that are linear in a key of 32 values: 33 histories give the product, %d of 1, and %d under hashed masks" % (a, b), a == 1 and b == 0)
    a, b = right(local_move, local(False)), right(local_move, local(True))
    check("a shifted rounded share under a second challenge: %d of 1280 coefficients of s1, and %d if shares are checked" % (a, b), a == 1280 and b == 0)
    (x, f), b, c = play(early_move, early(False)), right(early_move, early(True)), right(early_move, early(False, True))
    check("slots of the rounding before D returns, with no check between: %d lying runs give %d of 1280 coefficients of zeta, %d under slots for the new history, and %d behind a check" % (f.count - 1, (x == f.first).sum(), b, c), (x == f.first).all() and b == c == 0)
    a, b, c = right(arc_move, arc(False)), right(arc_move, arc(True)), right(arc_move, arc(False, True))
    check("an arc slot before c, with no test of E: the openings under one false challenge give %d of 1280 coefficients of s1, %d under a slot after c, and %d behind the test" % (a, b, c), a == 1280 and b == c == 0)
    (x, f), b, c = play(apart_move, apart("dealt")), right(apart_move, apart("tested")), right(apart_move, apart("formed"))
    check("a residue apart from its bits: %d histories for each coefficient give %d of 40 coefficients of the nonce, %d if bits are tested against the residue, and %d if it is formed from them" % (round((f.count - 1) / 40), (x == f.first).sum(), b, c), (x == f.first).all() and b == c == 0)
    (a, _), (b, c) = rounding(False), rounding(True)
    check("two histories on one w give two values of w1 in %d of 3000 attempts with the rounding of Gyre, and in %d with the exact rounding, which gives HighBits in %d" % (a, b, c), a > 30 and b == 0 and c == 3000)
    sys.exit(bool(bad))
