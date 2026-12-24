"""The counts of moulin_tables_costs.py and names_tables_costs.py as functions of the parameter set, the row and the sizes of the engine."""
import contextlib
import io
from functools import lru_cache
from math import ceil, comb, exp, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr

import _cores as CO
from _sets import Q, Set
from _sets_frazil import FIT, HOEFF, SMOOTH, FILTER, WIDTHS

HERE = Path(__file__).resolve().parent
SE = {"__file__": str(HERE / "seed_engine_costs.py"), "__name__": "engine"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_engine_costs.py").read_text().split('print("1. Controls")')[0], SE)
blocks, values, LABEL = SE["blocks"], SE["values"], SE["LABEL"]
KIT = {16: (305, 495, 647), 32: (350, 490, 1410), 64: (467, 484, 4427), 128: (708, 477, 16428)}      # gates, bits of squares, products (shallow_circuits.py)
primes = lambda n0: (31, 37, 41, 43, 47) if n0 < 2 ** 15 else (41, 43, 47, 53, 59)
# Seconds for one offset and one coefficient in Pick, or 2.5 ms for a position on ML-DSA-65. No row times Pick alone. At 3 of 4 in two rounds all work of
# a signer after the message takes 2.4 ms for a position (cpu-party-online over bodies in benchmarks/rows/frazil.jsonl).
PICK = 0.2e-9
SETS = {n: Set(n) for n in (44, 65, 87)}


def degree(prof, points):
    """The degree of the check fields: a multiple of 8, or of 5 where the points lie in GF(32)."""
    return prof.ell if points > 32 else 5 * ceil(prof.ell / 5)


def parts(row):
    """For each part: places, ring of the lowest bit, bits of a magnitude, index bits, compared bits."""
    S = SETS[row["set"]]
    return ((256 * S.L, row["n"], row["m"][0], row["idx"][0], row["t"][0]), (256 * S.K, row["n"] - row["w"], row["m"][1], row["idx"][1], row["t"][1]))


def gates(row, depth):
    """Rows in one block, or alias tables on all magnitudes, compared in groups, with as many fair bits."""
    if depth == "deep":
        return [t - 1 + 2 ** i - i - 1 + m for _, _, m, i, t in parts(row)], 10
    return [t + i - m + 2 ** m - 1 for _, _, m, i, t in parts(row)], 60


lifts = lambda n, m, odd: [n - i for i in range(m)] + [n - m * odd]
ring = lambda row: row["n"] + row["odd"]
nonce_bits = lambda row, depth="deep", twice=1: sum(c * (twice * g + sum(lifts(n, m, row["odd"]))) for (c, n, m, _, _), g in zip(parts(row), gates(row, depth)[0])) + 256 * ring(row)


@lru_cache(None)
def check_cost(prof, M, f, slots, rows, n, products, points):
    """Name, Join and check of a batch with bits and one ring of n bits. A check that folds has blocks for the products of one slot, and in each slot an Open and two blinds.
    'same' is the part of 'stream' that stands for the forms of one blind in further slots: they come from pieces already drawn, so a slower stream does not slow them."""
    flat, l, keys = M > 3 * f, degree(prof, points), comb(M - 1, f)
    tk = SE["T256"] * (ceil(l / 64) / 4) ** 1.58

    def count(k):
        main, out = blocks(int(rows / k)), []
        for rings in ([(l / 8, main)], [(l / 8, main), (l / 2, blocks(int(products / k), len(main)))]):
            fold, each = sum(e * values(b) for e, b in rings) * (not flat), sum(e for e, _ in rings)
            last = each * (not flat)
            out.append(dict(sent=prof.digest + prof.mac * (M - 1) + fold * (2 * f + 1) / M + last * (f + 1) / M + each * (M - 1), down=prof.digest * (M - 1) + prof.mac + fold + last + each,
                            stream=8 * (fold + last + M * (2 - flat) * each) * keys,
                            secs=tk * int(rows / k) * (SE["FLAT"] if flat else SE["FOLD"]) + (len(rings) - 1) * int(products / k) * SE["TRING"] * (prof.ell / 256) ** 1.58 * (SE["FLAT"] if flat else SE["WIDE"]) + 3 * keys * LABEL))
        return {z: out[0][z] + (out[1][z] - out[0][z]) * n / 4 for z in out[0]}

    out = count(1)
    if flat or slots == 1:
        same = (slots - 1) * M * keys * prof.ell * (1 + n)
        return out | dict(stream=out["stream"] + same, same=same)
    one, more = count(slots), (slots - 1) * l / 8 * (1 + n)
    return dict(sent=one["sent"] + more * (f + 1) / M, down=one["down"] + more, stream=one["stream"] + 8 * more * (2 * M + 1) * keys, same=8 * more * M * keys, secs=out["secs"])


def shape(row, n0, two):
    """B, the circle, the step of the narrow part, the margin and the chance that the test passes."""
    S, (v1, v2) = SETS[row["set"]], row["v"]
    d2 = row["k"] * Q / 2 ** (row["n"] - row["w"])
    d1 = d2 * row["rho"] / 2 ** row["w"]
    B, L, M0, cap = row["nu"] / (sqrt(v1) * d1), 2 ** row["n"] / (v1 * d1), float(np.prod(primes(n0), dtype=float)), FILTER[row["set"]]
    eta = L * (HOEFF[row["set"]] * sqrt(n0 * (2.0 ** -44 + two * (S.TAU + S.TAU ** 2 + 4 * cap) / M0 ** 2)) + two * ceil(S.TAU + sqrt(127 * cap) + .5) / M0)
    test = exp(-row["level"] * B - eta - two * 2.5 * L / row.get("p", 1)) * -np.expm1(-L / row["G"]) * row["G"] / L
    return B, L, d1, d2, eta, test


def widths(row, d1, d2, f, T1, T2, r):
    S, (v1, v2), (s1, s2), (a, b) = SETS[row["set"]], row["v"], row["s"], SMOOTH[row["set"]]
    wide = sqrt(d1 ** 2 * (v1 + s1 * T1 / (T1 - f)) + a * T1 / (T1 - f))
    narrow = sqrt(d2 ** 2 * (v2 + s2 * T2 / (T2 - f)) + b * T2 / (T2 - f) + (Q / 2 ** r) ** 2 * T2 / 12)
    fit = float(np.interp(narrow, WIDTHS[S.name], FIT[S.name, row.get("rows", 16)], right=0)) * (1 - 2 * ndtr(-(S.G1 - S.BETA) / wide)) ** (256 * S.L)
    return wide, narrow, fit


def rows(ROWS, prof, M, f, T, slots, depth="deep", size=36, first=0, N=None, field=None, layer=False, slow=1, twice=1, digits=(11, 12, 13, 14), most=99):
    """slow: the time of a stream over that of AES."""
    N = N or M
    show, keys, out, lanes = 1 / slots if slots > 1 else (2 * f + 1) / M, comb(N - 1, f), [], T - f
    size, wide8, AES = first or slots * round(size / slots), (field or N + slots) > 32, CO.AES / slow
    points = field or M + slots
    t16, t32, tk = (0.73e-9, 1.75e-9, 7e-9) if wide8 else (0.38e-9, 1.04e-9, 7e-9)
    E, EP, lab = ceil(degree(prof, field or N + slots) / 8), ceil(49 * prof.degree(2 ** 48.8) / 8), prof.secret + 1
    tk = (tk + (slow - 1) * 256 / CO.AES) * prof.ell / 256
    t16 = t16 if M > 3 * f else t32
    for row in ROWS:
        two, S = row["form"] == 2, SETS[row["set"]]
        if row.get("small") and comb(N, f) >= 2 ** 15 or row.get("large") and comb(N, f) < 2 ** 15:
            continue
        n, G, (gs, extra), PRIMES, pt = ring(row), row["G"], gates(row, depth), primes(comb(N, f)), parts(row)
        bits, (kg, kl, kp), places = nonce_bits(row, depth, twice), KIT[G], 256 * (S.L + S.K)
        kg += row.get("more", 0) * (4 + (G != 128))
        kit, products = kg + kl + 22, sum(x[0] * (g + extra) for x, g in zip(pt, gs))
        each = [(c, x) for c, r_, m, _, _ in pt for x in lifts(r_, m, row["odd"])]
        big, lifted = sum(c for c, x in each if x > 16), sum(c for c, _ in each)
        fair = sum(c * (t + i) for c, _, _, i, t in pt) if row["odd"] else 1280 * 51 + 1536 * 63
        work = (bits + fair + 256 * S.L * 23 + 256 * n) * keys / AES + keys * (big * t32 + (lifted - big) * t16 + 512e-9 * S.L + 512e-9) + places * 16e-6
        B, L, d1, d2, eta, test = shape(row, comb(N, f), two)
        resp, held, deep = 736 * S.L, 448 * S.K, max(row["m"]) + 1
        for T1 in range(f + 1, min(M, f + most, 2 * f + 2) + 1):
            for T2 in sorted({f + 1, f + 2, (3 * f + 3) // 2, 2 * f + 1, (M + 2 * f + 1) // 2, M}):
                for r in digits:
                    wide, narrow, fit = widths(row, d1, d2, f, T1, T2, r)
                    if fit < 0.8:
                        continue
                    a = 1 / (test * fit)
                    for K in (1, 2, 3, 4, 5, 6):
                        for ahead in (0, 1) if not two else (1,):
                            steps = 1 / (1 - (1 - test) ** K) / fit
                            bodies, lists = K * steps, 1 / fit
                            if first:
                                if (K, ahead) != (first, two):
                                    continue
                                a, steps, bodies, lists = K, 1, K, 1
                            point = resp / lanes
                            if two:
                                kits, rounds = a, lists + steps
                                online = lists * (2 * E + T * E) + bodies * (len(PRIMES) * (lab * (f + 1) + 1) + point)
                                table = (sum(p - 1 for p in PRIMES) + row["p"] - G) * lab + 2 * (M - 1) * prof.secret
                                more, cap = kits * ((f + 1) * (table + 784) + (2 * f + 1) * G * (f + 1) * E), kits * (table + 784 + G * (f + 1) * E)
                                early = kits * keys * (385 * 10e-9 + 235 * (f + 1) * 1e-9 * lab / 33 * (1 + (slow - 1) / 6) + 2 * (f + 1) * tk + 128 * 98 / AES + (slow - 1) * 385 * 49 / CO.AES) + lists * keys * 3 * T * tk
                                picks = bodies
                            else:
                                kits, rounds = bodies + ahead * K * lists, (1 + ahead) * lists + (2 - ahead) * steps
                                online = lists * (2 * E + T * E) + 7 * kits + steps * (f + 1) * EP + bodies * (T * E + point)
                                more = cap = 0
                                early, picks = keys * tk * (bodies * (2 * T + f + 1) + lists * 3 * T + steps * (f + 1)), kits
                            one = check_cost(prof, M, f, slots, int(size * (products + kits / a * kp)), 22, int(size * (places * (deep + 1 - layer) + kits / a * 40)), points)
                            cn, ck = check_cost(prof, M, f, slots, int(size * products), n, int(size * places * (deep + 1 - layer)), points), check_cost(prof, M, f, slots, 256 * kp, 22, 256 * 40, points)
                            apart = {x: cn[x] + ck[x] * kits / a * size / 256 for x in cn}
                            fx = one if two or first or one["sent"] < apart["sent"] else apart
                            base = bool(first) * a * 32 * n * ((2 * f + 1) / M - show) + a * bits * show * (1.01 if slots > 1 else 1) / 8 + kits * kit * show / 8 + a / size * (fx["sent"] + two * EP * (M - 1))
                            commit = a * (resp * T1 + 32 * S.K * r * T2)
                            move, cap = commit + more, cap + a * (resp + 32 * S.K * r)
                            x = min(cap, (move + T * online) / M) if M > T else 0
                            secs = a * work + kits * keys * ((kit + 700) / AES + 40 * t32) + a / size * (((fx["stream"] - fx["same"]) / AES + fx["same"] / CO.AES) * keys / comb(M - 1, f) + fx["secs"]) + early
                            out.append(dict(any=(base + move / M + online) / 1e3, fixed=max(base + online + (move - (M - T) * x) / T, base + x) / 1e3, rounds=rounds, after=online / 1e3, secs=secs,
                                            pick=picks * PICK * 512 * (64 if row.get("rows") == 64 else 16) * 256 * S.K, row=row, a=a, bodies=bodies, kits=kits, lists=lists, steps=steps, T1=T1, T2=T2, test=test, fit=fit, n=n, bits=bits, apart=fx is apart, chk=cn if fx is apart else fx,
                                            down=(a * (bits / 8 + held + fx["down"] / size) + kits * (kit / 8 + two * 784) + 100 * bodies + 200 * lists) / 1e3, wide=wide, narrow=narrow, r=r, K=K,
                                            keep=(resp + held + (two and (f + 1) * table + G * (f + 1) * E)) / 1e3, fill=size * (base + move / M) / a / 1e6, size=size, profile=(row["row"], row.get("p"), T1, T2, r),
                                            signs=(1 - (1 - test) ** K) * fit, minutes=size * secs / a / 60,
                                            at=f"row {row['row']}" + (f", p' {row['p']}" if two else "") + f", panels {T1} and {T2}, {r} digits, widths {wide:.0f} and {narrow:.0f}, test {test:.3f}, format {fit:.3f}; "
                                               f"{K} a step{', masks ahead' if ahead and not two else ''}; {a:.2f} attempts, {bodies:.2f} bodies, {kits:.2f} kits; a nonce {bits * show / 8e3:.1f} kB"))
    return out


def pick(res, at, key="any"):
    """The least bytes at this mean number of rounds, on one schedule or on a mix of two, under one profile."""
    best, by = None, {}
    for x in res:
        by.setdefault(x["profile"], []).append(x)
    for own in by.values():
        for x in (x for x in own if x["rounds"] <= at):
            for y in [x] + [y for y in own if y["rounds"] > at]:
                w = (at - x["rounds"]) / (y["rounds"] - x["rounds"]) if y is not x else 0
                if best is None or (1 - w) * x[key] + w * y[key] < best[key]:
                    best = dict(x if w < 0.5 else y, **{z: (1 - w) * x[z] + w * y[z] for z in x if isinstance(x[z], float) and x[z] != y[z]})
    return best


def dims(N, f, P, slots):
    return P - slots - f * (P - 1) / (N - 1)


def robust(x, prof, N, M, f, rho, slow=1):
    """A row of the base with the layer for names on (names_tables_costs.py). rho: audited attempts in a batch."""
    S, AES = SETS[x["row"]["set"]], CO.AES / slow
    slots, keys, size, n, E, D, places = M - 2 * f, comb(N - 1, f), x["size"], x["n"], ceil(prof.ell / 8), prof.digest, 256 * (S.L + S.K)
    U = degree(prof, N + f + 1) / 8; EK = ceil(U)      # bytes for a bit of a ring element, and for a single element, as in unit()
    show, k = 1 / slots if slots > 1 else 1, prof.secret
    made = x["a"] * size / (size - rho)
    batches = made / size
    up, down, secs = (batches - x["a"] / size) * x["chk"]["sent"], (batches - x["a"] / size) * x["chk"]["down"], 0
    for rg, times, old in [(n if x["apart"] else 22, batches, x["a"] / size)] + [(22, x["kits"] / 256, x["kits"] / 256)] * x["apart"]:
        e = U * (1 + rg)
        up += times * (2 * D + (D + k) + e + (D + k) - (M - 1) * (prof.mac + e))
        down += times * (2 * D + M * (D + k + e + D + k) + k - (prof.mac + e))
        secs += keys * (times * (8 * ((E + e) * dims(N, f, M, 1) + e * slots * (1 if M > 3 * f else 2)) / AES + 2 * LABEL) - old * 8 * M * e * slots * (1 if M > 3 * f else 2) / AES)
    e, levels = U * n, [] if M > 3 * f else blocks(places)
    fold = values(levels) + slots if levels else 0
    up += batches * (D + D + k + e * (1 + fold))
    down += batches * (D + M * (k + e) + e * fold + 8)
    secs += batches * keys * (8 * (size * 32 * n * show * dims(N, f, M, slots) + e * (1 + fold) * dims(N, f, M, 1) + e * (fold + 2 * slots)) / AES + (4 + len(levels)) * LABEL)
    secs += batches * (2.5 if levels else 0.2) * places * slots * 16e-6 + made * places * SE["FLAT"] * SE["TRING"] * n / 4
    extra, T1, T2, w = made - x["a"], x["T1"], x["T2"], 8 if N + f + 1 > 32 else 5
    top = max(T1, T2)
    a_sent = top / M * (EK * top + E + 736 * S.L) + (T1 * 256 * S.L * n + T2 * 256 * S.K * (n - x["row"]["w"])) / 8 / M + 2 * 64 * w * n / 8 + EK + k
    a_secs = keys * (comb(top, 2) * comb(N - 3, f) / comb(N - 1, f) + top) * EK * 8 / AES * 2 + places * 64 * 20e-9
    up += extra * (x["bits"] * show * (1.01 if slots > 1 else 1) / 8 + a_sent) + x["a"] * k * top / M
    down += extra * (x["bits"] / 8 + k)
    secs += extra / x["a"] * x["secs"] * 0.9 + extra * a_secs + made * keys * 8 * EK * (1 + (top - 1) * comb(N - 2, f) / keys) / AES + batches * keys * 2 * LABEL
    late = prof.tag * (x["steps"] + 2 * x["bodies"]) + (x["lists"] - 1) * (f + 1) * E
    return dict(x, any=x["any"] + (up + late) / 1e3, down=x["down"] + (down + (x["lists"] - 1) * 64) / 1e3, after=x["after"] + late / 1e3, secs=x["secs"] + secs)


def names(ROWS, prof, N, f, M, at=3.2, rho=1, **k):
    res = [robust(x, prof, N, M, f, rho, k.get("slow", 1)) for x in rows(ROWS, prof, M, f, 2 * f + 1, M - 2 * f, N=N, field=N + f + 1, layer=True, **k)]
    return next(x for x in (pick(res, r) for r in (at, at + 0.03, at + 0.1)) if x)


def plans(p, four):
    """Means for one list on deposits (moulin_alone_costs.py): rounds after List, kits, opens, bodies, steps with bodies."""
    for a in range(1, 7):
        q, n = (1 - p) ** a, 1 / (1 - (1 - p) ** a)
        if not four:
            yield 2 * n, a * n, 0, a * n, n
            yield 1 + n, a * n + a, 0, a * n, n
            continue
        yield 3 * n, a * n, a * n, a * n, n
        yield 1 + 2 * n, a * n + a, a * n, a * n, n
        yield 2 + n, a * n + 2 * a, a * n + a, a * n, n
        for b in range(1, 5):
            m = 1 / (1 - q * (1 - p) ** b)
            yield m * (3 + q), m * (a + b), m * (a + b), m * (a + q * b), m * (1 + q)


def alone(ROWS, prof, M, f, T, slots, four, size=36, digits=(11, 12, 13, 14), most=99):
    """f + 1 named signers sign alone, on deposits of helpers: kB sent by the busiest party, and received by a signer."""
    show, out, H, size = 1 / slots if slots > 1 else (2 * f + 1) / M, [], 2 * f + 1 - T, slots * round(size / slots)
    EK, EP, D = ceil(degree(prof, M + slots) / 8), ceil(49 * prof.degree(2 ** 48.8) / 8), 2 * ceil(prof.ell / 8)
    for row in ROWS:
        S, G, bits, (gs, extra) = SETS[row["set"]], row["G"], nonce_bits(row), gates(row, "deep")
        (kg, kl, kp), resp, places = KIT[G], 736 * S.L, 256 * (S.L + S.K)
        kit, products, point = kg + kl + 22, sum(x[0] * (g + extra) for x, g in zip(parts(row), gs)), resp / (T - f)
        B, L, d1, d2, eta, test = shape(row, comb(M, f), False)
        for T1 in range(f + 1, min(M, f + most, 2 * f + 2) + 1):
            for T2 in sorted({f + 1, f + 2, (3 * f + 3) // 2, 2 * f + 1, M}):
                for r in digits:
                    fit = widths(row, d1, d2, f, T1, T2, r)[2]
                    if fit < 0.8 or T2 > M:
                        continue
                    for rounds, kits, opens, bodies, steps in plans(test, four):
                        lists, a, w = 1 / fit, 1 / (test * fit), 32 * S.K * r
                        kits, opens, bodies, steps, rounds = (v * lists for v in (kits, opens, bodies, steps, rounds + 1))
                        online = lists * (D + EK + T * EK) + 7 * kits + EP * (opens if four else kits) + EK * opens + steps * T * EP + bodies * (1 + four) * T * EK + bodies * point
                        each = EP * T + EK * (G + 2 * T) if four else 2 * EP * T + EK * G * T
                        dep = a * 256 * EP + kits * (EP + each) + lists * EK * (1 + (1 if four else 3) * T)
                        one = check_cost(prof, M, f, slots, int(size * (products + kits / a * kp)), 22, int(size * (places * 7 + kits / a * 40)), M + slots)
                        base = a * bits * show * (1.01 if slots > 1 else 1) / 8 + kits * kit * show / 8 + a / size * one["sent"]
                        all_, dh = a * (resp * T1 + w * T2), dep * H / (M - T)
                        lo, hi = max(0, a * (resp * max(T1 - T, 0) + w * max(T2 - T, 0)) / (M - T)), a * (resp * min(T1, M - T) + w * min(T2, M - T)) / (M - T)
                        y = min(hi, max(lo, (T * (online - dh) + all_) / M))
                        out.append(dict(any=max(base + online + (all_ - (M - T) * y) / T, base + dh + y) / 1e3, rounds=rounds, profile=(row["row"], T1, T2, r),
                                        down=(a * (bits / 8 + 448 * S.K + one["down"] / size) + kits * kit / 8 + 100 * kits + 200 * lists) / 1e3))
    return out


def outside(row, prof, M, h, slots, T=17, plan=2, size=36, digits=(11, 12, 13, 14), most=99):
    """Helpers prepare for outside signers (outside_tables_costs.py), two positions a step: kB sent by a signer and by a helper, and rounds."""
    S, n, out, R1, d = SETS[row["set"]], h + 1, [], 49 / 8, prof.degree(2 ** 48.8)
    show, size, K, short, D = 1 / slots if slots > 1 else (2 * h + 1) / M, slots * round(size / slots), ceil(degree(prof, M + slots) / 8), 4, prof.digest
    wires, prods, (gs, extra), bits, G, places, resp = (h + slots) / slots / M, (2 * h + slots) / slots / M, gates(row, "deep"), nonce_bits(row), row["G"], 256 * (S.L + S.K), 736 * S.L
    (kg, kl, kp), (B, L, d1, d2, eta, test) = KIT[G], shape(row, comb(M, h), False)
    kit, products, steps = kg + kl + 22, sum(x[0] * (g + extra) for x, g in zip(parts(row), gs)), 1 / (1 - (1 - test) ** plan)
    for T1 in range(n, min(M, h + most, 2 * h + 2) + 1):
        for T2 in sorted({n, h + 2, (3 * h + 3) // 2, 2 * h + 1, (M + 2 * h + 1) // 2, M}):
            for r in digits:
                fit = widths(row, d1, d2, h, T1, T2, r)[2]
                if fit < 0.8 or T2 < T1:
                    continue
                rounds, a, kits, lists = (2 + 2 * steps + 1 / test) / fit, 1 / test / fit, plan * steps / fit, 1 / fit
                one = check_cost(prof, M, h, slots, int(size * (products + kits / a * kp)), 22, int(size * (places * 7 + kits / a * 40)), M + slots)
                cn, ck = check_cost(prof, M, h, slots, int(size * products), ring(row), int(size * places * 7), M + slots), check_cost(prof, M, h, slots, 256 * kp, 22, 256 * 40, M + slots)
                apart = cn["sent"] + ck["sent"] * kits / a * size / 256
                base = a * bits * show * (1.01 if slots > 1 else 1) / 8 + kits * kit * show / 8 + a / size * min(one["sent"], apart)
                drawn, locks = short * R1 + K + n * ((d + 2) * R1 + 2 * K), n * (d * R1 + 2 * K)
                batches = a / size * (1 + (apart <= one["sent"]) * kits / a * size / 256)
                hand = wires * (a * 256 * R1 + kits * (R1 + drawn)) + prods * (a * 256 * short * R1 + kits * (short * R1 + G * K + locks)) + n / M * (a * (D + 2 * n * K) + lists * D) + batches * prof.mac * T
                out.append(dict(up=(base + a * (resp * T1 + 32 * S.K * r * T2) / M + hand) / 1e3, sent=(lists * prof.secret * n + kits * 7 + kits * (short * R1 + K) + a * locks + resp * lists + batches * D) / 1e3, rounds=rounds))
    return min(out, key=lambda x: x["up"] + 2 * x["sent"])
