#!/usr/bin/env python3
"""Numbers of specs/moulin-unaided-three-rounds.md and proofs/moulin-unaided-three-rounds.md.

Run: python3 three_rounds.py          the two sets, pass rates, layouts, bytes, rounds and proof terms; controls return
                                       the four-round figures of specs/moulin-unaided.md and specs/moulin-signing.md
     python3 three_rounds.py --plant  alters one rule or constant at a time; each change must fail a check
Needs numpy. The one simulation (offsets against hints) is seeded.
"""
import sys
from math import comb, e, erfc, exp, expm1, lgamma, log, log2, pi, sqrt
import numpy as np

q = 8380417
P = 240 * q * 2**13 + 1
VAR = 472433829120
U, J, CELL, N = 6 * VAR, 2**31, 2**37, 16384
VOID = (1 - P / 2**44) ** 2
SETS = {"small": dict(g=(5, 20), lo=1341888974713, hi=10705314658420,
                      wide=((20, 715 * 2**44), (19, 925 * 2**41)), narrow=((20, 661 * 2**43), (19, 651 * 2**41))),
        "large": dict(g=(6, 24), lo=1608560234020, hi=10207528307714,
                      wide=((20, 658 * 2**44), (19, 754 * 2**41)), narrow=((20, 527 * 2**44), (19, 509 * 2**41)))}
NARROW_SMALL_UP_TO = 70


# ---- Select
def admitted(v, s):
    return [j for j in range(120) if s["lo"] <= (v - min(CELL * (j + 1), P) + 1) % P <= (v - CELL * j) % P < s["hi"]]


def select(adm, cap=7, plant=None):
    """The set of cells and the set of octets, walking down from the last admitted cell."""
    inside = set(adm)
    j = next(a for a in adm if (a + 1) % 120 not in inside)
    fine, coarse = [], []
    while j % 8 != 7 and j in inside:
        fine.append(j); j = (j - 1) % 120
    while len(coarse) < cap and all(j - k in inside for k in range(8 if plant != "octet read in part" else 7)):
        coarse.append(j // 8); j = (j - 8) % 120
    if plant == "sets overlap":
        j = (j + 1) % 120
    while len(fine) < cap and j in inside:
        fine.append(j); j = (j - 1) % 120
    return fine, coarse


def c_noise():
    x = exp(-J / U)
    return (1 - x) / (1 - x**6144) * (expm1(J / U) / (J * expm1(1 / U))) ** 4 / J * U


def test_rates(s, plant=None):
    """Mean chance of acceptance at theta = 0 with all admitted cells and with the two sets, its largest value, and checks."""
    ends = [min(CELL * j, P) for j in range(121)]
    cuts = sorted({(x + w + d) % P for x in ends for w in (s["lo"], s["hi"]) for d in (-1, 0)} | {0})
    full = part = top = 0.0
    ok, least = True, 120
    for a, b in zip(cuts, cuts[1:] + [P]):
        adm = admitted(a, s)
        ok &= adm == admitted(b - 1, s)
        fine, coarse = select(adm, plant=plant)
        cells = fine + [8 * h + k for h in coarse for k in range(8)]
        ok &= len(set(cells)) == len(cells) and set(cells) <= set(adm) and len(fine) <= 7 and len(coarse) <= 7
        least = min(least, len(cells))
        mass = lambda cs: c_noise() * sum(exp(-((a - ends[j + 1] + 1) % P) / U) * -expm1(-(ends[j + 1] - ends[j]) / U) for j in cs)
        mean = -expm1(-(b - a) / U) * U / P
        full += mass(adm) * mean; part += mass(cells) * mean; top = max(top, mass(cells))
    return full, part, top, least, ok


# ---- dithers and smoothing (the bound of Lemma 2 in proofs/moulin-signing.md)
def chain(m, last):
    a = [1, 6]
    while len(a) < m:
        a.append(7 * a[-1] - a[-2])
    tot, tau = 1, 99.0
    for w in a[1:m] + [last]:
        tau = min(tau, 13.2 / sqrt(1 + w * w / tot)); tot += w * w
    return 13.2 * sqrt(tot) / P, tau


def dual_mean(s1, s2):
    def table(sr):
        s = q / (2 * pi * sr) * sqrt(2 * pi)
        L, small = [0.0] * 257, [None] * 257
        for j in range(256, -1, -1):
            best = (256 - j) * log2(s) + 1e-9
            c = q ** (j / 256) / (s * 16) * (1 - 1e-12)
            if c > 1 / sqrt(2 * pi):
                k = 256 * (log2(c * sqrt(2 * pi * e)) - pi * c * c * log2(e))
                if k < -1:
                    small[j] = k + 1; best = min(best, log2(1 + 2 ** max(small[j], -1000)))
            if j < 256:
                best = min(best, log2(q) + L[j + 1])
            L[j] = best
        return L, small
    (L1, _), (L2, small) = table(s1), table(s2)
    terms = []
    for j in range(256):
        two = 6 * L2[j] if small[j] is None or small[j] >= -10 else min(6 * L2[j], small[j] + log2(6.1))
        terms.append((lgamma(257) - lgamma(j + 1) - lgamma(257 - j)) / log(2) + two + 5 * (L1[j] - (256 - j) * log2(q)))
    m = max(terms)
    return m + log2(sum(2 ** (x - m) for x in terms))


# ---- hints: the picked offset among 8,192 independent ones, then the exact chance of at most 55 hints
def picked_positions(trials=240):
    rng = np.random.default_rng(20261202)
    score = np.maximum(0, np.abs(np.arange(1024) - 512) - 390).astype(np.int32) ** 2
    out = []
    for _ in range(trials):
        w = rng.integers(0, 1024, (8192, 1536), dtype=np.int16)
        order = np.argsort(score[w].sum(1), kind="stable")
        out.append(w[order[min(rng.geometric(0.69) - 1, 15)]] - 512)
    return np.array(out)


def hints_pass(pos, sd):
    grid = np.arange(-513, 513.01, 0.25)
    tail = lambda x: np.array([erfc(t / sqrt(2)) / 2 for t in x])
    u = sd / (q / 2**14)
    p = np.interp(pos, grid, tail((512 - grid) / u) + tail((512 + grid) / u))
    d = np.zeros((len(pos), 56)); d[:, 0] = 1
    for k in range(1536):
        d[:, 1:] = d[:, 1:] * (1 - p[:, k:k + 1]) + d[:, :-1] * p[:, k:k + 1]
        d[:, 0] *= 1 - p[:, k]
    return d.sum(1).mean()


def pass_rate(pos, s, dither, t, test):
    e1, e2 = (chain(*x)[0] for x in s[dither])
    s1 = sqrt(VAR / (4 * s["g"][0] ** 2) + t * e1 * e1)
    gap = sqrt(VAR / (4 * s["g"][1] ** 2) + t * e2 * e2 + 49 * 8192**2 / 12 + (t + 3) * (q / 2**14) ** 2 / 12)
    return (1 - VOID) * test * (1 - erfc(524091.5 / s1 / sqrt(2))) ** 1280 * hints_pass(pos, gap)


# ---- layouts (section 5.3 of specs/moulin-unaided-engine.md)
def layout(na, t=None, plant=None, nonce=(21, 1, 1), group=99):
    """Ciphertexts, pairs and the largest row sum of B^2 for a batch; t = None gives the four-round layout.
    A coordinate of the nonce takes free signs, twins of Product and twins of BySign, and each group of stacks has three copies."""
    stride, grid = (1363 if t is None else 1067), (na + 2) // 12 + 1
    need = 429 * na if t is None else 6 * (2 * t + 2) * na
    masks = np.zeros((grid + need // N + 2) * N, dtype=np.int8)      # masks in use at each place
    copy = np.zeros((3 * -(-grid // group), N), dtype=bool)
    masks[:2946] = 3
    for i in range(na):
        a = N * ((i + 3) // 12) + stride * ((i + 3) % 12)
        masks[a:a + stride] = 3
        k = np.arange(2816); copy[3 * (a // N // group) + k % 3, (a + k // 3) % N] = True
    masks[np.flatnonzero(masks == 0)[:982]] = 3
    left = np.flatnonzero(masks[:N * grid] == 0)
    over = max(0, need - len(left))
    masks[left[:need]] = 1 if t is None else 3
    masks[N * grid:N * grid + over] = 1 if t is None else 3
    wd = [3] * grid + [1 if t is None else 3] * ((over + N - 1) // N)
    base = np.cumsum([0] + [3 + w for w in wd])
    free, twins, signed = (x * 2816 * na for x in nonce)
    plain, runs = 2946 + (0 if t is None else 3 * na), free + (764 + (1165 if t is None else 959)) * na
    spare = [(v, l) for b, w in enumerate(wd) for v in N * b + np.flatnonzero(masks[N * b:N * b + N] == 0) for l in range(w)][:twins]
    rest = twins + signed - len(spare)
    first, tw = base[-1] + len(copy), (rest + N - 1) // N
    used = np.zeros((first + 2 * tw, N), dtype=bool)
    for b, w in enumerate(wd):
        m = masks[N * b:N * b + N]
        used[base[b]:base[b] + 3] = m > 0
        for g in range(w):
            used[base[b] + 3 + g] = m > g
    if spare:
        v, l = np.array(spare).T
        used[base[v // N] + l, v % N] = True; used[base[v // N] + 3 + l, v % N] = True
    used[base[-1]:first] = copy
    for k in range(tw):
        used[first + 2 * k:first + 2 * k + 2, :min(N, rest - N * k)] = True
    flat = used.reshape(-1); flat[np.flatnonzero(~flat)[:plain]] = True
    pairs = [(base[b] + l, base[b] + 3 + g) for b, w in enumerate(wd) for g in range(w) for l in range(3)]
    pairs += [(base[b] + 3 + g, base[-1] + 3 * (b // group) + g) for b in range(len(wd) if plant == "copies on all stacks" else grid) for g in range(3) if wd[b] == 3]
    pairs += [(first + 2 * k, first + 2 * k + 1) for k in range(tw)]
    sources = {first + 2 * (v // N) for v in [*range(rest - signed, rest, N), rest - 1] if signed}
    squared, have = [], 0
    never = set() if t is None or plant == "masks squared" else {base[b] + 3 + g for b in range(len(wd)) for g in range(3)}
    for k in range(len(used)):
        empty = N - int(used[k].sum())
        if k in sources or (empty >= 5461 and have < runs and k not in never):
            squared.append(k); have += empty
    extra = max(0, runs - have + N - 1) // N
    n_ct = len(used) + extra
    pairs += [(k, k) for k in squared + list(range(len(used), n_ct))]
    B = np.zeros((n_ct, n_ct), dtype=int)
    for a, b in pairs:
        B[a, b] += 1; B[b, a] += 1
    return n_ct, len(pairs), int((B @ B.sum(1)).max())


fits = lambda x: x[0] <= 176 and x[1] <= 192 and x[2] <= 24


passes = lambda t: (1 - 24 * 15 * 2**134 / (9 * 2**152) - 2 * N * 17 * 2**15 / (3 * 2**47)) ** t      # no honest party declines


def batch_bytes(na, t, short):
    n_ct, n_pairs, _ = layout(na, t if short else None)
    each = 320 + 5632 + 128 + 2816 + 611 + 2816 + 256 + 2 + 1
    each += 3198 + 28 + 15 * 2 * (2 * t + 2) if short else 3315 + 426 + 234 + 120
    opened = 8835 + 3 * 2946 + 2816 * min(na, 12) + na * each
    engine = 52224 + 483328 + 278528 + 139264 + 45696 + 110208 + 157696 + 3584 + 170752 + 661120 + 39424
    channel = 64 + 3 * (128 + 64) + (81 + 64) + 6 * 32 * (t - 1)      # nonce, tosses, the check of the key, tags
    load = 32423 + na * ((2688 + 64) if short else 4224)
    total = n_ct * N * 114 // 8 + n_pairs * N * (40 + (15 * t).bit_length()) // 8 + opened * 5.5 + engine + channel + load
    return total / passes(t)


def online(t, short):
    return (64 + 22 + 66 * t + 3680, 64 * t + 22) if short else (4224 + 6 + 17 + 7040, 4224 + 6 + 17)


def guarded(place, t, plant=None):
    """The places that a place guards."""
    out = {(place + k) % t for k in range(1, (t - 1) // 2 + 1)}
    return out | ({place + t // 2} if t % 2 == 0 and place < t // 2 and plant != "opposite pair unguarded" else set())


gate = lambda t, short: 32 * (t // 2) if short else 0      # parts of gate keys that the busiest party sends for one request


def costs(t, p, short, na):
    r, (up, down) = (3 if short else 4), online(t, short)
    tries, each, up = (1 - VOID) / p, up, up + gate(t, short)
    later = batch_bytes(na, t, short) / (na * p) + up * tries
    four = 1 - (1 - p) ** 4
    first = (batch_bytes(4, t, short) + 4 * (1 - VOID) * each + gate(t, short)) / four
    two = 1 - (1 - p / (1 - VOID)) ** 2
    return dict(later=later, first=first, up=up * tries, down=down * tries, rounds=r * tries, rounds_first=(r + 20 / passes(t) * (1 - four)) / four,
                two=batch_bytes(na, t, short) / (na * (1 - VOID) / 2 * two) + (2 * each + gate(t, short)) / two, rounds_two=r / two)


def run(plant=None, out=print):
    ok = True
    def chk(name, cond, val):
        nonlocal ok
        ok &= bool(cond); out(("pass " if cond else "FAIL ") + name + ": " + val)
    rates = {}
    for name, s in SETS.items():
        full, part, top, least, fine = rates[name] = test_rates(s, plant)
        chk(f"{name}: control, all cells", abs(full - {"small": 0.590862, "large": 0.531128}[name]) < 2e-6, f"{full:.4f}")
        chk(f"{name}: the sets are disjoint, admitted and of seven at most", fine, f"test {part:.4f}, ratio {part / full:.4f}, largest p0 {top:.4f}, loss of late approval {-log2(1 - top):.2f} bits, least cells {least}")
        (e1, t1), (e2, t2) = (chain(m, w if plant != "dither too narrow" else w * 0.9) for m, w in s["narrow"])
        rest = [x * x - VAR / (640 * g * g) for x, g in zip((e1, e2), s["g"])]
        dm = dual_mean(e1, e2)
        chk(f"{name}: narrow dithers", min(t1, t2) > 1.9258 and min(rest) > 100**2 and dm < -441,
            f"sigma_e {e1:.0f}, {e2:.0f}; sigma_r {sqrt(abs(rest[0])):.0f}, {sqrt(abs(rest[1])):.0f}; mean of dual 2^{dm:.1f}")
    def powers(x):      # the schedule of squares in section 2
        sq = lambda y: y * y % P
        x2 = sq(x); x4, s3 = sq(x2), sq(x2 + (x if plant != "schedule of squares" else -x))
        x3 = (s3 - x4 - x2) * pow(2, -1, P) % P
        x6, s5, x8, s7 = sq(x3), sq(x3 + x2), sq(x4), sq(x4 + x3)
        return [x, x2, x3, x4, (s5 - x6 - x4) * pow(2, -1, P) % P, x6, (s7 - x8 - x6) * pow(2, -1, P) % P]
    chk("powers by seven squares", all(powers(x) == [pow(x, k, P) for k in range(1, 8)] for x in range(128)), "all cell numbers")
    want = {4: (24, 30, 12), 8: (44, 51, 12), 12: (66, 75, 12), 16: (86, 95, 23), 20: (106, 115, 12), 24: (126, 140, 24), 28: (146, 159, 24), 32: (167, 176, 12)}
    chk("control, four-round layouts", all(layout(k) == v for k, v in want.items()), "Table 5 of the engine's specification")
    sizes = range(2, 129) if plant is None else (17, 50, 100, 128)
    bad = {t: [na for na in range(4, 33, 4) if not fits(layout(na, t, plant))] for t in sizes}
    cap = lambda t: 32 if t <= 113 else 28
    chk("three-round layouts keep the caps", all(min(b, default=99) > cap(t) for t, b in bad.items()),
        "first size refused: " + ", ".join(f"{na} attempts from {min(t for t in bad if na in bad[t])} signers" for na in range(4, 33, 4) if any(na in b for b in bad.values())))
    seed = 6 * log2(P) if plant != "short seed" else 3 * log2(P)
    chk("seeds", 180 - seed < -80, f"a lock seed has {seed:.1f} bits; Q_h / P^6 = 2^{180 - seed:.1f} and Q_h 2^-512 = 2^-332 at Q_h = 2^180; Q_s / P^3 = 2^{60 - 3 * log2(P):.1f}; 4 Q^2 / P^6 meets 2^-65.6 at Q = 2^{(seed - 65.6 - 2) / 2:.1f}")
    once = all((j in guarded(i, t, plant)) != (i in guarded(j, t, plant)) for t in range(2, 129) for i in range(t) for j in range(i))
    most = all(32 * max(len(guarded(i, t, plant)) for i in range(t)) == gate(t, True) for t in range(2, 129))
    chk("gate", once and most, f"each pair has one guard; bytes for a request {[gate(t, True) for t in (3, 17, 67, 128)]}; Q_h 2^-256 = 2^-76; 4 Q^2 2^-256 meets 2^-65.6 at Q = 2^{(256 - 65.6 - 2) / 2:.1f}")
    if plant:
        return ok
    pos = picked_positions()
    table3 = {3: 0.580, 7: 0.577, 17: 0.567, 40: 0.526, 67: 0.504, 100: 0.450, 128: 0.354}
    four = {t: pass_rate(pos, SETS[n], "wide", t, rates[n][0]) for t in (2, 3, 7, 17, 40, 67, 100, 128) for n in ["small" if t <= 40 else "large"]}
    chk("control, pass rates of four rounds", all(abs(four[t] - v) < 0.004 for t, v in table3.items()), ", ".join(f"{t}: {four[t]:.3f}" for t in four))
    c = costs(17, four[17], False, 32)
    chk("control, costs of four rounds at 17", abs(c["later"] - 3.44e6) < 2e4 and abs(c["first"] - 11.8e6) < 6e4 and abs(c["rounds"] - 7.0) < 0.06, f"{c['later'] / 1e6:.2f} MB, first {c['first'] / 1e6:.1f} MB, {c['rounds']:.1f} rounds")
    for t in (24, 27, 28, 32, 40, 41, 48, 56, 64):
        n = "small" if t <= 40 else "large"
        a, b = (costs(t, pass_rate(pos, SETS[n], "wide", t, rates[n][k]), k == 1, 32)["later"] / 1e6 for k in (0, 1))
        out(f"later MB at {t} signers: four rounds {a:.2f}, three rounds {b:.2f}")
    for t in (64, 70, 76):
        out(f"narrow dithers at {t} signers: small {pass_rate(pos, SETS['small'], 'narrow', t, rates['small'][1]):.3f}, large {pass_rate(pos, SETS['large'], 'narrow', t, rates['large'][1]):.3f}")
    for form, short, dither in (("four rounds", False, "wide"), ("three rounds", True, "wide"), ("four rounds, narrow dithers", False, "narrow"), ("three rounds, narrow dithers", True, "narrow")):
        out(form)
        for t in (2, 3, 7, 17, 67, 100, 128):
            n = "small" if t <= (40 if dither == "wide" else NARROW_SMALL_UP_TO) else "large"
            p = pass_rate(pos, SETS[n], dither, t, rates[n][1 if short else 0]); na = cap(t) if short else 32
            c = costs(t, p, short, na)
            out(f"  {t:3} signers, batch {na} {layout(na, t if short else None)[:2]}: p {p:.3f}; a request of one attempt {online(t, short)[0] + gate(t, short):,} B; later {c['later'] / 1e6:.2f} MB, online {c['up'] / 1e3:.1f} kB up, "
                f"{c['down'] / 1e3:.1f} down, {c['rounds']:.1f} rounds; two at a time {c['two'] / 1e6:.2f} MB, {c['rounds_two']:.1f}; first {c['first'] / 1e6:.1f} MB, {c['rounds_first']:.1f}")
    return ok


if __name__ == "__main__":
    if "--plant" in sys.argv:
        if not run(out=lambda x: None): sys.exit("a check fails with no plant")
        missed = 0
        for plant in ("octet read in part", "sets overlap", "dither too narrow", "copies on all stacks", "masks squared", "schedule of squares", "short seed", "opposite pair unguarded"):
            lines = []; good = run(plant, lines.append); missed += good
            print(("MISSED " if good else "seen ") + plant + ": " + "; ".join(x[5:].split(":")[0] for x in lines if x.startswith("FAIL")))
        sys.exit(1 if missed else 0)
    sys.exit(0 if run() else 1)
