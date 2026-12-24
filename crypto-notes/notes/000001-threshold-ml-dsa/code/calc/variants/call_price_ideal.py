"""Numbers of the call on free pair correlations: bytes and rounds of four witnesses, and the split of the pooled pick's printed bytes.

Run:  python3 call_price_ideal.py              prints the figures and checks each against the text
      python3 call_price_ideal.py --controls   changes a premise of each figure; each check must then fail
Models: S (seeds serve all pairs) and F (fresh for each pair), p for passive and a for active parties. Batches that are checked ahead, and the toss for the lists, are spread over a pool and count as zero. A kit is counted in bits as
(wires among all, wires per level of a tree, drawn bits that never open, plain openings, masked openings after the message), with a mark if its tree adds and it is priced in F.
"""
import re
import sys
from functools import cache
from math import ceil, exp, log, log2, sqrt
from pathlib import Path

import numpy as np
from numpy.polynomial.hermite_e import hermeval
from scipy.optimize import brentq, linprog, minimize_scalar
from scipy.special import log_ndtr, logsumexp

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def about(name, x, printed, tol=.03):
    global count
    count += 1
    holds = abs(x / printed - 1) < tol
    print(("ok   " if holds else "FAIL ") + name + (f": {x:.3g}" if x < 999.5 else f": {x:,.0f}"), flush=True)
    if not holds:
        failed.append(name)


T, EPS, MORE = 17, 2.0 ** (-40 if CONTROLS else -64), .6 if CONTROLS else 1      # the controls also shrink each kit and widen each block
MODELS = ("Sp", "Sa", "Fp", "Fa")


def cut(b):
    def err(lg):
        k = (b * b / 2 - lg) / b
        return exp(lg + log_ndtr(b - k)) - 2 * exp(lg / 2 - b * b / 8 + log_ndtr(b / 2 - k)) + exp(log_ndtr(-k)) - EPS * exp(lg)
    return exp(-brentq(err, -9.9 * b, -3 * b))


def book(alpha, n=256, lam=70):
    """Bits of an index into a list of latents (joint-engines.md, Proposition 3), with 45 more for the dither."""
    f = lambda s: lam + (lam + n * (s / 2 * log2(1 / (1 - alpha)) - .5 * log2(1 - s * s * alpha))) / s
    return MORE * (minimize_scalar(f, bounds=(1e-3, .999), method="bounded").fun + 45)


def size(kit, model):
    a, t, d, x, y = kit[:5]
    tree = 15 + 4 * 16 if kit[5:] else 15      # a sum bit is linear, so the drawn bit and the masks of four carries meet all partners; Fa ties the drawn bits with the mask x
    return MORE * {"Sp": a + 4 * t + x + y, "Sa": a + 4 * t + x + 3 * y, "Fp": 16 * (a + y) + tree * t + 15 * d + x, "Fa": 16 * (a + 4 * t + 3 * y + x) + 15 * d}[model] / 8


hot = lambda k: 2 ** k - k - 1
coin = lambda j: hot((j + 1) // 2) + hot(j + 1 - (j + 1) // 2) + 2 * (33 - j)
LOW = 36 + 72                                    # beside cheaters: a low part of 36 bits, and 72 more bits for keys modulo a power of 2
single = lambda j, pr, act: (coin(j) + 19 + 5 * sum(pr) + pr[0] * pr[1], sum(pr), 54, log2(np.prod(pr)) + LOW * act, 1)
token = lambda j, act: (coin(j) + 4 * j + 225 + hot(j), j + 58.75, 34, log2(19 * 2 ** j) + LOW * act, 1)
COMPARE, POINT, COARSE, EXACT = (150, 21, 0, 19, 13), (361, 281, 0, 12, 0), (75, 20, 0, 72, 16, "adds"), (193, 50, 0, 72, 48, "adds")
TAGS = MORE * (T - 1) * 72 / 8                   # one tag of 72 bits for each partner, in one ring
FOUR = MORE * 16 * 44                            # a test on four rings: 10 B for each odd prime and 14 modulo a power of 2, or 10, 15, 9 and 10 for tokens
wire = lambda model: MORE * 72 / 8 * (T - 1 if model[0] == "F" else 1)      # a value of 72 bits made a wire, or a sign; in F it takes T - 1 times its length (Lemma 4)
toss = lambda model: TAGS + wire(model)          # a drawn value that opens with its own tags
tested = lambda p, model: 2 * p * wire(model) + toss(model) + MORE * (27 + 270 * (model[0] == "F")) + TAGS      # a reported pass is tested as an inner product, in one step; in F the random pair is tied
noise = lambda j, act: T * (log(2) / 2 ** j) ** 2 * (13 / 12 if act else 1 / 6)


def total(values, masses, K, G, n):
    """The distribution of a sum of K values on a grid, mixed over the squared length of the summed latent."""
    rho = np.linspace(.7, 2.3, 17) if K > 1 else np.ones(1)
    lr = 127 * np.log(rho) - 128 * rho
    big = values > G - 2 * G / n
    j = np.maximum(values[~big], 0) / (G / n)
    lo = np.floor(j).astype(int)
    tot, over = np.zeros(n), 0.
    for r, l in zip(rho, lr - logsumexp(lr)):
        m = masses(r)
        pm, o, k = np.bincount(lo, m[~big] * (1 - j + lo), n) + np.bincount(lo + 1, m[~big] * (j - lo), n + 1)[:n], m[big].sum(), K
        while k > 1:
            c = np.convolve(pm, pm)
            pm, o, k = c[:n], 2 * o + c[n:].sum(), k // 2
        tot, over = tot + exp(l) * pm, over + exp(l) * o
    return np.arange(n) * G / n, tot, over


X = np.linspace(-13, 13, 1301)


def sphere(r, K):
    u = X * X / (256 * r)
    lw = np.where(u < 1, 126.5 * np.log1p(-np.minimum(u, 1 - 1e-12)), -1e9) if K > 1 else -X * X / 2
    return np.exp(lw - logsumexp(lw))


def least(y, tot, over, G, room):
    t1, t2 = np.cumsum(tot[::-1])[::-1], np.cumsum((tot * y)[::-1])[::-1]
    ok = np.flatnonzero(t2 - y * t1 + 2 * G * over < room)
    return y[ok[0]] if len(ok) else np.inf


def exact(b, K):
    """Nonces per pass of the ideal pick, under the error of masked_sharing_calls.py."""
    G = 2.2 * K + 3 * exp(9.6 * b - b * b / 2)
    y, tot, over = total(np.exp(b * X - b * b / 2), lambda r: sphere(r, K), K, G, 1400)
    return next(R for R in y[1::2] if (tot * (np.sqrt(np.maximum(y / R, 1)) - 1) ** 2).sum() + 2 * over * G / R <= EPS * K / R) / K


@cache
def tokens(v, K, extra):
    """The line for tokens: each weight moves at random to one of the two powers of 2 around it. The best of four phases, and 3% for a whole length."""
    g = np.linspace(-11, 11, 45)
    mg = np.exp(-g * g / 2) / np.exp(-g * g / 2).sum()
    th, G, out = (sqrt(v) * X[:, None] + sqrt(extra) * g - (v + extra) / 2).ravel(), 2.2 * K + 6 * exp(9.6 * sqrt(v + extra) - (v + extra) / 2), []
    for ph in (0, .25, .5, .75):
        t = th / log(2) + ph
        fl = np.floor(t)
        up = 2 ** (t - fl) - 1
        masses = lambda r: np.concatenate([(w := (sphere(r, K)[:, None] * mg).ravel()) * (1 - up), w * up])
        out.append(least(*total(np.concatenate([2 ** (fl - ph), 2 ** (fl + 1 - ph)]), masses, K, G, 1400), G, EPS * K))
    return 1.03 * min(out)


@cache
def envelope(v, K, D):
    """The line and the mean of an envelope of degree D, for shifts of one length."""
    s, He = sqrt(v), lambda i, x: v ** (i / 2) * hermeval(x / sqrt(v), [0] * i + [1])
    hi = brentq(lambda h: log_ndtr(-(h - v) / s) - log(h / v) - log(EPS / 2), 1.5 * v, v + 17 * s)
    g, best = np.linspace(-1.5 * hi, hi, 500), (np.inf, 0)
    for lam in (1e-5, 1e-4, 3e-4, 1e-3, 3e-3):
        c = np.array([1.] + [0] * D) + lam * np.array([He(i, hi) + He(i, -hi) for i in range(D + 1)])
        a = linprog(c, A_ub=-np.array([He(i, g) for i in range(D + 1)]).T, b_ub=-(1.002 * np.exp(g - v / 2) + .01), bounds=[(None, None)] * (D + 1)).x
        G = 2 * K * a[0] + 3 * exp(hi - v / 2) + (D == 2) * 10 * a[2] * v * sqrt(51 * K)
        best = min(best, (least(*total(sum(a[i] * He(i, s * X) for i in range(D + 1)), lambda r: sphere(r, K), K, G, 1200), G, EPS / 2 * K), a[0]))
    return best


def one(b, model, image, blocks, response=3200):
    """One challenge: kB per signature, attempts, bytes of the call per attempt, rounds. blocks: one expected pass side by side, or one attempt at a time."""
    act, out = model[1] == "a", []
    for j, pr in ((4, (5, 7, 11)), (5, (5, 11, 13)), (6, (7, 11, 17))):
        for al in ((.9, .95, .97) if model == "Fa" else (1,)):
            A = cut(sqrt(b * b / al + noise(j, act))) / (1 - exp(-3.5)) * (2 ** (8 / 2 ** j) if model == "Fa" else 1)
            B = round(A / MORE) if blocks else 1
            runs, call = 1 / (1 - (1 - 1 / A) ** B), size(single(j, pr, act), model) + (15 * book(al) / 8 if model == "Fa" else 0)
            last = tested(pr[2], model)
            out.append(((runs * (B * (image + call) + FOUR * act) + response + last * act) / 1e3, A, call, runs * 3 + 1 + 3 * act, j, al))
    return min(out)


def by_tokens(b, model, K, side, image=1900, response=3200):
    act = model == "Sa"
    runs = 1 / (1 - (1 - K / tokens(b * b, K, noise(5, act))) ** side)
    return (runs * (side * (image + K * (size(token(5, act), model) + size(COMPARE, model)) + size(COMPARE, model) + size(POINT, model)) + FOUR * act) + response + TAGS * act) / 1e3, runs * (7 + act) + 1


def by_squares(b, model, D, K, radix=2, side=1, halve=False, image=1900, response=3200, p=1., line=None):
    act, fresh = model[1] == "a", model[0] == "F"
    R, a0 = line or envelope(round(b * b / (.95 if fresh else 1), 4), K, D)
    per = MORE * 9 * {"Sp": D / 2 - 1, "Fp": 16 * (D / 2 - 1), "Sa": D, "Fa": 32 if halve else 16 * D}[model]
    co, ex, check, steps = size(COARSE, model), size(EXACT, model), 2 * TAGS * act, halve * int(log2(2 * K))
    weights = steps * wire(model) + TAGS         # one toss for each bit of the index, under one tag, in a round of their own
    end = MORE * (27 + 270 * fresh) + TAGS       # three values with their tags, and in F the ties on the random pair
    runs, searches, levels = 1 / (1 - (1 - p * K / (1.02 * R)) ** side), a0 / p, ceil(log(K) / log(radix) - 1e-9)
    nonce = image + K * per + 3 * co + 15 * wire(model) + fresh * (15 * book(.95) / 8 + 15 * wire("Sp"))
    sent = runs * (side * nonce + check + halve * ((2 * steps + 2) * wire(model) + (steps + 1) * toss(model) + end + weights)) + searches * (levels * ((radix - 1) * co + check) + TAGS * act + 74 * wire(model) + 2 * ex + check) + (response + TAGS * act) / p
    s = MORE * 5
    return sent / 1e3, runs * (D // 2 + (act and not halve) + halve * (2 * steps + 3) + s) + searches * ((levels + 1) * s + 2) + 1 / p


print("Controls: nonces per pass of the ideal pick, as masked-sharing.md prints them")
for b, row in ((.441, (43, 6.4, 2.4, 1.4)), (.513, (83, 11, 3.6, 1.7))):
    for K, a in zip((1, 8, 32, 128), row):
        about(f"shift {b}, {K} challenges", exact(b, K), a, .06)
about("bits of an index at 0.95", book(.95), 908)
about("bits of an index at 0.97", book(.97), 1005)
about("ties on these indices toward 15 partners, B", 15 * book(.95) / 8, 1700, .01)
about("  and", 15 * book(.97) / 8, 1900, .01)
about("ties on the low part of a point, B", 15 * wire("Sp"), 135, .01)
about("a wire or a sign of 72 bits in S, B", wire("Sp"), 9, .01)
about("  in F", wire("Fp"), 144, .01)
about("a test on one challenge or on tokens, B", FOUR, 704)
about("a test for squares, B", 2 * TAGS, 288, .01)
about("a token, B, as the toy sends among 17", size(token(5, False), "Sp"), 75)
about("a token beside cheaters, B", size(token(5, True), "Sa"), 89)
for name, kit_, row in (("exact comparison, 19 bits", COMPARE, (33, 37)), ("point for tokens", POINT, (187, 187)), ("coarse comparison", COARSE, (30, 34, 388, 550)), ("exact comparison, 49 bits", EXACT, (64, 76, 985, 1218))):
    for m, a in zip(MODELS, row):
        about(f"{name}, {m}, B", size(kit_, m), a)
about("test of a pass, S, B", tested(17, "Sa"), 630, .01)
about("test of a pass, F, B", tested(17, "Fa"), 5600, .01)
about("the coin on fresh correlations, B", MORE * (16 * (coin(4) + 19) + 15 * 54) / 8, 265)
about("coin and test beside cheaters on fresh correlations, B", size(single(6, (7, 11, 17), True), "Fa"), 1300)
about("wires among all for one challenge at J = 16, which the toy also counts", MORE * single(4, (5, 7, 11), False)[0], 232, .001)
about("a tree of adders on 20 bits in F, with its last carry, B", size((20, 20, 0, 0, 0, "adds"), "Fp"), 238, .01)
print("One challenge, shift 0.441: bytes of the call per attempt; kB and rounds on images of 750 B, one attempt at a time and in blocks; kB on 1.9 kB, singly and in blocks")
for m, row in zip(MODELS, ((51, 39, 136, 60, 5.7, 91, 141), (75, 73, 141, 64, 8.7, 126, 147), (611, 67, 142, 104, 5.7, 121, 189), (3190, 254, 162, 335, 8.7, 314, 433))):
    x, y, w, z = one(.441, m, 750, False), one(.441, m, 750, True), one(.441, m, 1900, False), one(.441, m, 1900, True)
    for name, v, a in zip(("call", "kB alone", "rounds alone", "kB in blocks", "rounds", "kB alone, wide images", "kB in blocks, wide images"), (x[2], x[0], x[3], y[0], y[3], w[0], z[0]), row):
        about(f"{m}, {name}", v, a)
about("free call, kB", (cut(.441) * 750 + 3200) / 1e3, 36)
about("Fa at shift 0.345, kB alone", one(.345, "Fa", 750, False)[0], 111, .01)
about("  rounds", one(.345, "Fa", 750, False)[3], 73)
about("Sa at shift 0.513, kB in blocks", one(.513, "Sa", 750, True)[0], 118)
about("  rounds", one(.513, "Sa", 750, True)[3], 8.7)
about("a toss in S, B", toss("Sa"), 153, .01)
about("  in F", toss("Fa"), 288, .01)
about("Sp at shift 0.513, kB in blocks", one(.513, "Sp", 750, True)[0], 112)
print("A pick: kB and rounds, on images of 1.9 kB")
ROWS = ((.441, "Sp", dict(D=4, K=128), 9.6, 55), (.441, "Sa", dict(D=4, K=64, radix=8), 15, 35), (.441, "Fp", dict(D=2, K=512), 46, 97), (.441, "Fa", dict(D=4, K=32), 101, 58), (.441, "Fa", dict(D=4, K=32, halve=True), 90, 101),
        (.513, "Sp", dict(D=4, K=128), 11, 58), (.513, "Sa", dict(D=4, K=64, radix=8), 19, 41), (.513, "Fp", dict(D=2, K=512), 68, 140), (.513, "Fa", dict(D=4, K=32), 151, 73), (.513, "Fa", dict(D=4, K=64, halve=True), 122, 113),
        (.441, "Sp", dict(D=4, K=128, radix=16), 10.3, 30), (.441, "Fp", dict(D=4, K=64, radix=8), 56, 33), (.441, "Fa", dict(D=4, K=32, radix=8), 106, 43))
for b, m, kw, a, r in ROWS:
    x = by_squares(b, m, **kw)
    about(f"squares, shift {b}, {m}, {kw}: kB", x[0], a)
    about("  rounds", x[1], r)
for b, m, K, side, a, r in ((.441, "Sp", 64, 2, 30, 11.3), (.441, "Sp", 64, 3, 36, 9.5), (.441, "Sa", 64, 2, 35, 13.1), (.441, "Sa", 64, 3, 42, 11), (.513, "Sp", 64, 3, 43, 11.4), (.513, "Sa", 64, 3, 51, 13.3)):
    x = by_tokens(b, m, K, side)
    about(f"tokens, shift {b}, {m}, K = {K}, {side} nonces: kB", x[0], a)
    about("  rounds", x[1], r)
about("a free call at 128 challenges, kB", (exact(.441, 128) * 1900 + 3200) / 1e3 / MORE, 6)

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
text, out = (here / "pooled_pick_costs.py").read_text(), (here / "pooled_pick_costs.out").read_text()
exec(text.split("\n\nok = True")[0])
exec("F65, F87" + text.split("F65, F87", 1)[1].split("FAST =")[0])


def split(fmt, r, a0, p, K, more=0, t=17):
    """The printed bytes of form E by parts, and the ties that its kits, with the latent's 257 masks, would take on fresh correlations."""
    n, searches, lg = r / (K * p), a0 / p, int(np.log2(K))
    steps = K.bit_length() - 1 + (1 + (t / 2 + 2) * r / 2 ** 15 / a0) / K
    use = {"score4": n * K, "point": n, "step": n + searches * steps, **{k: searches for k in ("guard", "exp", "fraction", "exact", "release")}}
    S, masks = lambda i: sum(x * KITS[k][i] for k, x in use.items()), n + searches * (steps + 1 + more)
    parts = [n * (32 * fmt.k * 11 + 96) + 32 * fmt.l * 20 / p, OP * (S(6) + 4 * masks + 3 * t / p - 51 * searches), OP * (S(0) + S(3) + S(4) - S(5)), n * (257 * OP + 400)]
    whole = price(fmt, r, a0, p, K, 4, None, True, t)[0] * 1e3 + 216 * more * searches
    return [x / 1e3 for x in [whole] + parts + [whole - sum(parts), 15 * OP * (S(0) + S(1) + S(4) - S(5) + 8 * masks + searches + 257 * n)]]


print("The pooled pick as printed: whole; images and response; openings after the message; openings ahead; inputs and proof; making the correlations; ties")
for name, i, plain, row, lean in (("87", 4, None, (90, 10.9, 2.4, 6.9, 5.8, 64, 218), ((13, 50), (18, 52), (48, 51), (85, 53), (76, 84))), ("87, plain rule", 4, (79, 1.028, .915), (107, 12.8, 2.8, 7.8, 7.3, 76, 259), None),
                                  ("65", 3, None, (322, 16.2, 14.6, 23.1, 15.0, 253, 767), ((26, 102), (51, 108), (187, 108), (540, 114), (355, 225)))):
    nm, fmt, _, _, _, _, _, first, second, K = LINES[i]
    m = re.search(re.escape("  %s (%d, %d): " % (nm, first, second)) + r"\S+ \d+, (\d+),.*?\n +envelope ([\d.]+)", out)
    r, a0, p = plain or (float(m[1]), float(m[2]), passes(fmt, first, second))
    for part, v, a in zip(("whole", "images", "after", "ahead", "inputs", "making", "ties"), split(fmt, r * MORE, a0 * MORE, p / MORE, K, plain is not None), row):
        about(f"{name}, {part}", v, a)
    v = round(variance(*LINES[i][1:5], first, second), 3)
    for (model, halve), a in zip([(x, False) for x in MODELS] + [("Fa", True)], lean or ()):      # on fresh correlations the list stretches the variance by 1/0.95
        x = by_squares(0, model, 4, K, halve=halve, image=32 * fmt.k * 11 + 96, response=32 * fmt.l * 20, p=p, line=pp.room(round(v / .95, 3), K, 4)[:2] if model[0] == "F" else (r, a0))
        about(f"{name}, lean kits, {model}{', wires under a halving' * halve}: kB", x[0], a[0])
        about("  rounds", x[1], a[1])
    if lean:
        x = by_squares(0, "Fa", 4, K // 2, image=32 * fmt.k * 11 + 96, response=32 * fmt.l * 20, p=p, line=pp.room(round(v / .95, 3), K // 2, 4)[:2])
        about(f"{name}, lean kits, Fa, half the challenges: kB", x[0], 73 if i == 4 else 461)
        parts, whole = split(fmt, r * MORE, a0 * MORE, p / MORE, K), float(re.search(r"  %s: \d+, \d+, \d+ \| (\d+);" % nm, (here / "pooled_vole_costs.out").read_text())[1])
        about(f"{name}, MACs from vector OLE, {whole:.0f} kB: share outside images, openings and inputs", 1 - sum(parts[1:5]) / whole, .51 if i == 4 else .55)

print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
