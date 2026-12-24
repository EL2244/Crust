"""Chances, constants and counts of bytes of Moulin in two rounds (proofs/moulin-two-rounds.md, ideas/test-hidden/moulin-two-rounds.md).

Run: python3 majority-two-rounds.py   (about two minutes)

Bytes are counted message by message (_majority_two_rounds.py) for the steps of the proof file, with P1 to P3 before the
commit point, true openings, seven echoes with tags, and a dense code for values modulo small primes. Lists and chances are exact means
over a batch of 32. The chance 0.580 that an attempt of majority Moulin signs is an input. Four rows take
chosen primes. For the others a search picks primes under 300, so these cells are upper bounds. Helpers, any T of N and the scaled
window are sketches, so their cells price an outline, and no run stands behind them. The circuit of the scaled coin is counted on the
gadgets of the batch, with sums for each candidate and no change to the check, which is rough. Part 5 holds the
mean of rounds against played runs, and the price of bits and products against the model of a batch.
"""
import random
from math import erfc, log, sqrt
from multiprocessing import Pool
from statistics import mean, stdev

from mpmath import mp, mpf

from _majority_model import Run, later, six_rounds, three_rounds
from _majority_two_rounds import *
from _moulin import THRESHOLDS

model.SEALED = False

CHOSEN = {(3, 5, False): (2, 3, 5, 7, 11, 13, 17, 19, 29, 181), (7, 10, True): (2, 3, 5, 7, 11, 13, 17, 19, 47, 109),
          (17, 25, True): (3, 5, 7, 11, 13, 17, 19, 23, 43, 53), (17, 25, False): (2, 3, 5, 7, 11, 13, 17, 19, 23, 53, 109)}
PLAIN = [*CHOSEN, (67, 100, True), (86, 128, True)]
HELPED = [(2, 3, 3), (3, 5, 5), (5, 9, 9), (9, 25, 25), (13, 25, 25), (34, 100, 100), (43, 128, 127)]  # T, N and the parties that prepare
kb = lambda x, d=0: f"{x / 1e3:,.{d}f}"
cell = lambda form, k: f"{kb(form.signer(k)[0])}; {form.signer(k)[1]:.2f}"
name = lambda t, n, packed=False: f"{t} of {n}" + " packed" * packed


def check(words, ok):
    print("ok  " if ok else "FAIL", words)


def search(job):
    return cheapest(*job[0], **job[1])


def below(x):
    """The distribution function of the noise E, from its thresholds, with the four fine terms as continuous."""
    mass = np.array([1 - THRESHOLDS[11] / 2**46, (THRESHOLDS[11] - THRESHOLDS[12]) / 2**46, THRESHOLDS[12] / 2**46])
    for t in reversed(THRESHOLDS[:11]):
        mass = np.outer(mass, (1 - t / 2**46, t / 2**46)).ravel()
    mass = np.concatenate([np.zeros(4), mass, np.zeros(5)])
    x = np.clip(x / STEP, 0, len(mass) - 5)
    k, u = np.floor(x).astype(int), x % 1
    spline = lambda y: sum((-1) ** i * comb(4, i) * np.maximum(y - i, 0) ** 4 for i in range(4)) / 24
    return np.cumsum(mass)[k] + sum(mass[k + 4 - i] * spline(u + i) for i in range(4))


def tilt(form, shift):
    """The slope of ln Pr[b = 1] in theta on the range that the window serves, its value at 0, and its largest gap to a multiple of e^theta."""
    ok, least = admitted(form.g, form.e)
    nodes, weights = np.polynomial.legendre.leggauss(12)
    place = form.e - shift + (nodes + 1) / 2 * P / form.g
    low = np.where(ok, least, P).min(1)[:, None] + place
    high = np.where(ok, least + CELL_HI - CELL_LO, 0).max(1)[:, None] + place
    chance = lambda y: sum(((below(high - y + wrap) - below(low - y + wrap)) @ weights).mean() / 2 for wrap in (-P, 0, P))
    theta = np.linspace(-16.79 * B, 9 * B, 61)
    ratio = np.array([chance(x * UNIT) * exp(-x) for x in theta])
    return 1 + np.polyfit(theta, np.log(ratio), 1)[0], chance(0), (ratio.max() - ratio.min()) / (ratio.max() + ratio.min())


def coin_errors(g, s, power_of_two=False):
    """The scaled coin with rounded weights and thresholds of 46 bits: the largest gap of Pr[E > x] to a multiple of e^-x on the range
    of the test, and log2 of the chance of a wrap above the range for a normal theta of deviation B. Fine terms are continuous."""
    mp.dps = 40
    nat, w, n = mpf(s * UNIT), mpf(P) / g, (g - 1).bit_length()
    steps = next(i for i in range(44) if round(P / g / 2**i) <= 2**-9.5 * s * UNIT)
    cut = lambda x: mp.nint(x * 2**46) / 2**46
    low, high = [(mpf(0), mpf(1))], [mpf(1)]
    for x in (mp.nint(w / 2**i) for i in range(steps, 0, -1)):
        b = cut(1 / (1 + mp.exp(x / nat)))
        low = [(y, m * (1 - b)) for y, m in low] + [(y + x, m * b) for y, m in low]
    for b in (cut(1 / (1 + mp.exp(2**i * w / nat))) for i in range(n)):
        high = [m * (1 - b) for m in high] + [m * b for m in high]
    over, last = cut(mp.exp(-2**n * w / nat)), mp.nint(w / 2**steps)
    fine = mpf(2) ** int(log2(last)) if power_of_two else last
    above = lambda y: 1 if y <= 0 else 0 if y >= 4 else 1 - sum((-1) ** i * comb(4, i) * (y - i) ** 4 for i in range(int(y) + 1)) / 24
    ratio = []
    for j in range(3 * 2**steps):
        u = (j + mpf(1) / 3) * w / (3 * 2**steps)
        part = [sum(m * above((u + k * w - y) / fine) for y, m in low) for k in (0, 1)]
        for k in range(u < 0.0132 * nat, g):
            tail = sum(high[k + 1:]) + high[k] * part[0] + (high[k - 1] * part[1] if k else 0)
            ratio.append((over + (1 - over) * tail) * mp.exp((u + k * w) / nat))
    room = [(9 * B + 0.0132 + B * B / 2 + float((2 * w - y - 4 * last - (j + 1) * w / 64) / nat), float(m) / 64) for y, m in low for j in range(64)]
    return float((max(ratio) - min(ratio)) / (max(ratio) + min(ratio))), log2(sum(m * erfc(x / B / sqrt(2)) / 2 for x, m in room))


def played(p, length, rng, batches=18):
    """Lists and signatures of a run of batches."""
    waves = signed = 0
    for _ in range(batches):
        left = sum(rng.random() >= VOID for _ in range(K))
        while left:
            waves += 1
            for _ in range(min(length, left)):
                left -= 1
                if rng.random() < p:
                    signed += rng.random() < SIGNS
                    break
    return waves, signed


if __name__ == "__main__":
    jobs = [((t, n, w), dict(packed=x)) for t, n, x in PLAIN for w in (False, True)] + [((t, n), dict(bits=256)) for t, n, _ in PLAIN[4:]]
    jobs += [((t, n, w), dict(helpers=True, m=m, limit=x)) for x in (300, 2**14) for t, n, m in HELPED for w in (False, True)]
    with Pool() as pool:
        found = pool.map(search, jobs, 1)
    best, window, long_best, helped, helped_window = found[0:12:2], found[1:12:2], found[12:14], found[14:28:2], found[15:28:2]
    forms = [Form(t, n, CHOSEN[t, n, x], x) for t, n, x in CHOSEN] + best[4:]
    main = forms[2]

    print("1. The link and the test")
    miss = lambda p: f"{100 * (1 - SIGNS * p / STANDARD):.1f}%"
    print(f"an accepted attempt gives no signature with {miss(STANDARD)} ({miss(0.581)} to {miss(0.579)} if an attempt signs with 0.581 to 0.579); an attempt is void with {100 * VOID:.1f}%")
    print("log2 B_e at f = 1, 8, 42:", *(f"{log2(2 * (x.f + 1) * (w - v) / P):.1f}" for x in (forms[0], main, forms[5]) for v, w in [link(384 * K, x.f, x.modulus)]))
    refused = lambda f, q=None: refused(f, 1 - (1 - 10 / (61 * (f + 1))) ** (f + 1)) if q is None else sum(comb(R, i) * mpf(q) ** i * (1 - mpf(q)) ** (R - i) for i in range(205, R + 1))
    print(f"honest refusals pass 204 with at most 2^{max(log2(refused(f)) for f in range(1, 64)):.1f}; a false link passes with 2^{log2(sum(comb(R, i) for i in range(205))) - R:.1f}")
    counts = lambda e: sorted(set(admitted(main.g, e)[0].sum(1).tolist()))
    print(f"17 of 25 packed: e_max is {main.e / UNIT:.4f} on the scale of theta; cells that a digit admits {counts(main.e)}, with the margin for f = 63 {counts(margin(63, main.modulus))}")
    for words, shift in (("no shift", 0), ("a shift of e_max", main.e), ("a shift of -e_max", -main.e), ("control, a shift of P/16, which the link refuses", P // 16)):
        slope, at_zero, gap = tilt(main, shift)
        print(f"    {words}: slope of ln Pr[b = 1] in theta {slope:.3f}, value at 0 {at_zero:.4f}, gap to a multiple of e^theta " + (f"{gap:.2f}" if gap > 1e-9 else "under 1e-9"))
    check("each set meets the conditions on M", all(x.ok for x in forms + found))
    check("the closed form of the chance to accept meets the integral over the noise", all(abs(tilt(x, 0)[1] / x.p - 1) < 1e-9 for x in forms))
    check("with many digits and no margin it nears the chance of majority Moulin's test; control: with eight digits it does not",
          abs(accept(4001, 0) - test_rate("small")) < 0.001 and abs(accept(8, 0) - test_rate("small")) > 0.1)

    print("\n2. Honest majority: six rounds | three | log2 M, G | accept | added ahead; body | K = 1 | 3 | 5 | scaled, K = 5 | labels of 256 bits, K = 5")
    for (t, n, x), form, other in zip(PLAIN, forms, window):
        form.six = later(form.base, six_rounds(form.f, t, 1), STANDARD)
        three = (Run(t, n, form.f, n, K, pack=x, three=True).sent[0] / K + three_rounds(t, 1)) / STANDARD
        form.long = Form(t, n, form.primes, x, bits=256)
        print(f"{name(t, n, x)}: {kb(form.six)} | {kb(three)} | {log2(form.modulus):.1f}, {form.g} | {form.p:.3f} | {kb(form.added)}; {kb(form.body, 1)} | "
              + " | ".join(cell(form, k) for k in (1, 3, 5)) + f" | {cell(other, 5)} | {cell(form.long, 5)}")
    print("primes that the search picks, and kB at K = 5:", "; ".join(f"{x.primes} {kb(x.busiest())}" for x in best))
    print("the same for labels of 256 bits at 67 of 100 and 86 of 128:", "; ".join(f"{x.primes} {kb(x.busiest())}" for x in long_best))
    print("scaled: primes, s, candidates, accept, void:", "; ".join(f"{x.primes}, {x.window[0]}, {x.window[1]}, {x.p:.3f}, {100 * x.void:.2f}%" for x in window))
    print("K = 5 over six rounds:", *(f"{x.busiest() / x.six:.3f}" for x in forms), "| more kB at 17 of 25 packed:", kb(main.busiest() - main.six), "or", kb(main.long.busiest() - main.six))
    print("labels of 256 bits add:", *(f"{100 * (x.long.busiest() / x.busiest() - 1):.1f}%" for x in forms), "| the scaled window saves kB:", *(kb(x.busiest() - y.busiest()) for x, y in zip(forms, window)))
    print(f"17 of 25 packed: label {main.label:.0f} B, table {kb(main.live['table'], 1)}, rows {kb(main.live['rows'], 1)}, round 1 {kb(main.first, 1)}; other parts of an attempt, B:",
          ", ".join(f"{k} {v / K:,.0f}" for k, v in main.fixed.items()) + f", D {main.live['D']:,.0f}")
    body = main.body + (17 - 9) * main.label + main.live["table"] + main.live["rows"] * 17 / 9
    after = lambda k, x=None: after(k, lists(main.p, k)) if x is None else (x[0] * main.first + x[1] * body) / x[2]
    print(f"any 17 of 25: a body {kb(body)}, after the message {kb(after(1))} at K = 1 and {kb(after(5))} at K = 5")
    big = forms[5]
    listed = R * big.kept * (VALUE + big.whole) + big.blinds + 10 * VALUE + 2 * (vp(8) + vq(16))
    print(f"points that must fit, as lists that a tester reads at 86 of 128: {kb(86 * listed / K)} kB an attempt")

    print("\n3. Helpers: helped Moulin | k' | tags an attempt | signer; helper; rounds at K = 1 | K = 5 | scaled, K = 5 | labels of 256 bits, K = 5")
    both = lambda x, k: f"{kb(x.signer(k)[0])}; {kb(x.helper())}; {x.signer(k)[1]:.2f}"
    for (t, n, m), form, other in zip(HELPED, helped, helped_window):
        form.long = Form(t, n, form.primes, helpers=True, m=m, bits=256)
        print(f"{name(t, n)}: {kb(max(Run(t, n, t - 1, n, K, helped=True).sent) / K / STANDARD)} | {form.k} | {kb(form.tags / K)} | {both(form, 1)} | {both(form, 5)} | {both(other, 5)} | {both(form.long, 5)}")
    print("primes, accept:", "; ".join(f"{x.primes}, {x.p:.3f}" for x in helped))
    print("scaled: primes, s, candidates, accept:", "; ".join(f"{x.primes}, {x.window[0]}, {x.window[1]}, {x.p:.3f}" for x in helped_window))
    print("labels of 256 bits add, signer and helper:", *(f"{100 * (x.long.signer(5)[0] / x.signer(5)[0] - 1):.0f}% {100 * (x.long.helper() / x.helper() - 1):.0f}%;" for x in helped))
    print("with primes up to 2^14, K = 5, plain window and scaled:", " | ".join(f"{name(x.t, n)}: {x.primes} {both(x, 5)}, {y.primes} {both(y, 5)}" for (_, n, _), x, y in zip(HELPED, found[28::2], found[29::2])))
    flat = helped[4]
    check("at 13 of 25 the tags of an attempt are 13 labels and one value for each of 257 + 127/32 values; control: 12 labels miss",
          abs(flat.tags / K / ((13 * flat.label + flat.one) * (257 + 127 / K)) - 1) < 1e-9 < abs(flat.tags / K / ((12 * flat.label + flat.one) * (257 + 127 / K)) - 1))
    big = helped[-1]
    products = (big.m - big.t) * sum(big.t * least_power(p, 2**200) + 1 for p in big.primes) * 257 / big.k
    print(f"43 of 128, a signer: {(big.m - big.t) * big.tags / K / 1e6:.1f} MB of PRF output an attempt; {big.tags * big.k / 1e6:.0f} MB stored a batch, or {products:.1e} products for a listed attempt")

    print("\n4. The scaled coin: G, s: gap of its tail; with half a unit for whole thresholds, the scale (P - 1)/P and the 2^-45 of Lemma 2; log2 of a wrap above the range")
    worst = 0
    for g, s in sorted({(x.g, x.window[0]) for x in window + helped_window}):
        gap, wrap = coin_errors(g, s)
        whole = gap + 0.5 / (s * UNIT) + 16.8 * B / P + 2**-45
        worst = max(worst, whole)
        print(f"{g}, {s}: {gap:.1e}; {whole:.1e}; {wrap:.1f}")
    check(f"the sums stay under 2^-41; control: fine terms of a width that is a power of two give a gap of 2^{log2(coin_errors(31, 3, True)[0]):.1f}", worst < 2**-41)
    rng, x = np.random.default_rng(1), window[2]
    nat, draws = x.window[0] * UNIT, 4 * 10**6
    steps = next(i for i in range(44) if round(P / x.g / 2**i) <= 2**-9.5 * nat)
    last = P / x.g / 2**steps / nat
    noise = last * (rng.geometric(-expm1(-last), draws) - 1 + rng.random((4, draws)).sum(0))
    share = lambda s: np.mean(rng.normal(-B * B / 2, B, draws) + noise > 9 * B + 0.0132 + x.e / nat + rng.random(draws) * P / x.g / (s * UNIT))
    seen, other = share(x.window[0]), share(1)
    check(f"the scaled test at 17 of 25 packed passes {seen:.4f} of {draws:,} draws (error 0.0002), for {x.p:.4f}; control with cells of the base scale {other:.3f}",
          abs(seen - x.p) < 0.001 < abs(other - x.p))

    print("\n5. Second counts")
    rng = random.Random(1)
    for t, n, x in CHOSEN:
        form = Form(t, n, CHOSEN[t, n, x], x, bits=256)
        waves, _, signed = lists(form.p, 5)
        runs = [played(form.p, 5, rng) for _ in range(2000)]
        rounds, full = [2 * a / b for a, b in runs], 2 / (SIGNS * (1 - (1 - form.p) ** 5))
        close = lambda y: abs(2 * mean(a for a, _ in runs) / mean(b for _, b in runs) - y) < 4 * stdev(rounds) / sqrt(len(runs))
        check(f"{name(t, n, x)}: 2,000 played runs meet the mean of {2 * waves / signed:.2f} rounds; control: lists that stay full give {full:.3f}", close(2 * waves / signed) and not close(full))
    price, before = coin_bytes(8, 17, 1, 17, 900, 900, 0, 0), total(model.plain_batch(8, 17, K))
    model.SIGNS, model.MASKS, model.OPENED[0], model.OPENED[1] = model.SIGNS + 900, model.MASKS + 900, model.OPENED[0] + 900, model.OPENED[1] + 900
    check("the price of bits and products meets the model of a plain batch", abs(total(model.plain_batch(8, 17, K)) - before - price) < 100)
