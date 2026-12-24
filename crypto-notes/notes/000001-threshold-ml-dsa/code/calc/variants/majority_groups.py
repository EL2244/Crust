"""Bytes of Nilas on groups and of its rivals under an honest majority. Run: python3 majority_groups.py

Groups of m among T signers, n of them, so that any f signers miss one. n is a covering number C(T, T - m, f): the values
are the upper bounds of the La Jolla Covering Repository (April 2026), or sums of two of them for two parts.
"""
import importlib
import sys
from math import ceil, comb, exp, log1p, log2, pi, sqrt
from pathlib import Path

import numpy as np

from _groups import FAMILY44
from _majority_rows import Q, SIG, TAU, best, controls, gap_fail, life, outage, served, tail, widths

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "margins"))
primal = importlib.import_module("_coresvp").primal

COVER17 = {1: {m: ceil(17 / (17 - m)) for m in range(2, 17)},  # f: {m: n}
           2: dict(zip(range(14, 1, -1), (46, 26, 16, 12, 9, 7, 6, 5, 4, 3, 3, 3, 3))), 3: dict(zip(range(13, 1, -1), (183, 68, 44, 27, 18, 13, 11, 7, 6, 4, 4, 4))),
           4: dict(zip(range(12, 1, -1), (491, 188, 98, 53, 28, 23, 15, 10, 7, 5, 5))), 5: dict(zip(range(11, 1, -1), (1202, 398, 177, 79, 48, 30, 17, 11, 7, 6))),
           6: dict(zip(range(10, 1, -1), (2048, 614, 241, 118, 58, 34, 17, 11, 7))), 7: dict(zip(range(9, 1, -1), (2946, 840, 301, 125, 64, 26, 15, 8))),
           8: dict(zip(range(8, 1, -1), (3239, 947, 282, 122, 42, 20, 10)))}
LINK, PART, DAY = 64, 32, 1440
# Packed Moulin at 17 of 25, by the count of moulin/majority-costs.py: a signature with its share of a batch of 32 in stock, or with a fresh batch of four.
# The root's own key generation and resharing, and the signature by which its key certifies their report, are not counted.
ROOT, FRESH = 363_000, 1_048_000
rows = lambda k, m: ceil(k / m) / k  # share of k ring elements that a party sends when m share a row


def key_bytes(t, f, m, n):
    """Anchor, seeds led (m - 1 wraps and a digest), digest, share of t, opening, parts, link and vouch."""
    return LINK + ceil(n / t) * 32 * m + 64 + 4416 * rows(96, m) + 48 + PART * f + LINK + SIG


def packed(t, f, m, n, extra=0, **o):
    return best(1 / n, [(t, rows(96, m))], rows(80, m), PART * f + LINK, key_bytes(t, f, m, n) + extra, **o)


def packed_mean(t, f, m, n, extra=0, **o):
    """The mean over keys on which the roles of witness and leader turn."""
    lock = ((f + 1) * (PART * f + LINK) + (t - f - 1) * PART * (f + 1)) / t
    return best(1 / n, [(t, rows(96, m))], rows(80, m), lock, LINK + n / t * 32 * m + 64 + 4416 * rows(96, m) + 48 + lock + SIG * (f + 1) / t + extra, **o)


def slices(t, f, extra=0, **o):
    m = t // (f + 1)
    return best(1 / (f + 1), [(f + 1, 1 / m)], 1 / m, PART * f + LINK, key_bytes(t, f, m, f + 1) + extra, coded=1 / (f + 1), **o)


def nilas(t, extra=0, **o):
    return best(1 / t, [(t, 1)], 1, LINK, 4480 + 48 + LINK + SIG + extra, coded=1 / t, **o)


width = lambda u: 12.8 * sqrt(sum(x * x for x in u))
theta = lambda x: 2 * sum(exp(-2 * (pi * x * k) ** 2) for k in range(1, 9))
joins = lambda u: [12.8 * width(u[:i]) / width(u[: i + 1]) for i in range(1, len(u))]


def whole(t, f, m, n, extra=0, most=1e9, least=1):
    """The cheapest row with whole bits, P = 2^b_z - 1 and weights on Nilas's base draw."""
    out = None
    for us in ((1, 1), (1, 2), (1, 3), (1, 4)):
        for uy in [(1, 7, k) for k in range(20, 50)] + [(1, 7, 49, k) for k in range(10, 340, 3)]:
            budget = int((width(uy) ** 2 - 4) * (1 / 7.5**2 - 1 / width(us) ** 2) // 100 * 100)
            z2, n_life = n * (width(uy) ** 2 + TAU * width(us) ** 2), life(budget)
            for bw in range(8, 14):
                for bz in range(12, 19):
                    fail = 1 - (1 - gap_fail(sqrt(z2 + t * (Q / 2**bw) ** 2 / 12))) * (1 - 2 * tail(2 ** (bz - 1) / sqrt(z2))) ** 1280
                    session = 2 * ceil(96 / m) * bw + 2 * ceil(80 / m) * bz + PART * f + LINK
                    if fail < .3 and n_life > least and min(joins(uy)) >= 1.81:
                        cost = session / (1 - fail) + (key_bytes(t, f, m, n) + extra) / min(n_life * (1 - fail), most)
                        if out is None or cost < out[0]:
                            out = (cost, us, uy, bw, bz, budget, n_life, fail, session, 2.4 * sqrt(z2 + t * (Q / 2**bw) ** 2 / 12 + 49 * 2**26 / 12))
    return out


def in_turn(t, f):
    """All T parties share the root's work, and only a loss among the f + 1 signers ends a key."""
    mean = lambda r, x: ((f + 1) * (r["bytes"] - x) + (t - f - 1) * PART * (f + 1)) / t / 1e3 + x / 1e3
    return mean(nilas(f + 1), 0), mean(nilas(f + 1, extra=ROOT, most=DAY), ROOT / DAY), mean(nilas(f + 1, loss=outage(f + 1)), 0)


listed = lambda t, f, tag: ((f + 1) * SIG + (t - f - 1) * (f + 1) * tag) / t / 1e3  # f + 1 signatures in turn, tags from all others


def free(m, phi1, phi2, phi_s=None, post=7.5, wide=1.0):
    """Shares of one m-th at 17 with 8 corrupt and no fixed bytes, with a hidden share for each part and a hint that bears wide times the gap."""
    out = 1e9
    for budget in np.geomspace(500, 3e5, 70):
        z, g = widths(post, budget, phi1, phi_s or phi1)[2], widths(post, budget, phi2, phi_s or phi2)[2]
        for dev in range(2000, 19001, 500):
            for k in (4.0, 4.2, 4.4, 4.6, 4.8, 5.0):
                ok = (1 - gap_fail(sqrt(g * g + dev * dev) / wide)) * (1 - 2 * tail(min(k, 524092 / z))) ** 1280
                if ok > 0 and life(budget) >= 1:
                    out = min(out, (192 * log2(Q / sqrt(12 * dev * dev / 17)) + 160 * log2(2 * k * z)) / m / ok + (4416 / 9 + SIG * 9 / 17) / life(budget) / ok)
    return f"{out / 1e3:.2f}"


kb = lambda r: "none" if r is None else f"{r['bytes'] / 1e3:.2f}"
cases = lambda fn, t: (fn(), fn(least=1000), fn(extra=ROOT, most=DAY), fn(loss=outage(t)), fn(extra=FRESH, loss=outage(t)))

if __name__ == "__main__":
    controls()
    print("\n17 signers: f | slices on f + 1 groups | packed: m, n, groups of a party, kB, life | the same with at most 50 groups of a party | Nilas on f + 1 in turn, mean")
    for f, table in COVER17.items():
        got = {m: packed(17, f, m, n) for m, n in table.items() if n * m / 17 <= 300}
        line = lambda ms: (lambda m: f"{m}, {table[m]}, {table[m] * m / 17:.0f}, {kb(got[m])}, {got[m]['life']:.0f}")(min(ms, key=lambda m: got[m]["bytes"]))
        turn = ((f + 1) * nilas(f + 1)["bytes"] + (16 - f) * PART * (f + 1)) / 17
        print(f, "|", kb(slices(17, f)) if f < 8 else "-", "|", line([m for m in got if got[m]]), "|", line([m for m in got if got[m] and table[m] * m / 17 <= 50]), f"| {turn / 1e3:.2f}")
    print("\n17 signers, 8 corrupt. kB under vouches; with a life of 1,000 or more; under the root, keys of a day; under outages, vouches; under outages, root")
    for m, n in COVER17[8].items():
        c = cases(lambda **o: packed(17, 8, m, n, **o), 17)
        print(f"packed, m = {m}, n = {n}:", *map(kb, c), "| row:", *(f"{c[0][k]:.0f}" for k in ("B", "life", "P", "gap")) if c[0] else "", f"W {2 ** c[0]['bw'][0]:.0f}" if c[0] else "")
    for t in (17, 9):
        c = cases(lambda **o: nilas(t, **o), t)
        print(f"trimmed Nilas on {t}, busiest:", *map(kb, c))
    part = 8 * 9 * PART / 17
    root = lambda r, x, n: (9 / 17 * (r["bytes"] - x / n) + x / n + part) / 1e3
    print(f"the same on 9 in turn with parts from 8, mean of 17: {root(c[0], 0, 1):.2f} {root(c[1], 0, 1):.2f} {root(c[2], ROOT, DAY):.2f} {root(c[3], 0, 1):.2f} {root(c[4], FRESH, served(c[4]['life'], outage(9)) * (1 - c[4]['fail'])):.2f}")
    print(f"among 25: with parts from 16 {in_turn(25, 8)[0]:.2f}, from 8 {(9 * c[0]['bytes'] + 8 * 9 * PART) / 25e3:.2f}; of 17, if the nine also send parts to each other {(9 * (c[0]['bytes'] + 8 * PART) + 8 * 9 * PART) / 17e3:.2f}")
    print(f"a list of 9 in turn with tags of 32 bytes from 8, mean of 17: {(9 / 17 * SIG + part) / 1e3:.2f}; mean of 25, tags from 8: {(9 * SIG + 8 * 9 * PART) / 25e3:.2f}")
    cyc = best(1 / 17, [(9, 9 / 17)], 9 / 17, PART * 8 + LINK, LINK + 64 + 64 + 4416 * 9 / 17 + 48 + PART * 8 + LINK + SIG, coded=2 / 17)
    print("slices on an odd cycle of 17 pairs:", kb(cyc))
    print("with parts to the witnesses of the own half only (4 parts in place of 8): m = 4, 5:", *(kb(best(1 / n, [(17, rows(96, m))], rows(80, m), 4 * PART + LINK, key_bytes(17, 8, m, n))) for m, n in ((4, 44), (5, 182))))
    print("\nother sizes: T, f, m, n | kB under vouches, life 1,000, root, outages | the mean signer: vouches, outages | Nilas on f + 1 in turn, mean: vouches, root, outages | a list of f + 1 in turn, tags of 32 and 16 bytes")
    for t, f, m, n in ((3, 1, 2, 3), (5, 2, 2, 4), (5, 2, 3, 10), (7, 3, 2, 5), (7, 3, 3, 12), (9, 4, 3, 12), (7, 3, 4, 35), (9, 4, 4, 30), (9, 4, 5, 126), (17, 1, 16, 17), (17, 4, 8, 28), (17, 4, 9, 53), (17, 8, 4, 44), (17, 8, 5, 122), (25, 8, 6, 44), (25, 8, 8, 150), (25, 8, 9, 283),
                       (25, 12, 4, 14 + 42), (25, 12, 5, 59 + 99), (25, 12, 6, 132 + 264)):
        print(t, f, m, n, "|", *map(kb, cases(lambda **o: packed(t, f, m, n, **o), t)[:4]), "|", kb(packed_mean(t, f, m, n)), kb(packed_mean(t, f, m, n, loss=outage(t))), "|",
              *(f"{x:.2f}" for x in in_turn(t, f)), f"| {listed(t, f, 32):.2f} {listed(t, f, 16):.2f}")
    print("\nrows with whole bits: T, f, m, n | weights of key and nonce, b_w, b_z, B, L, radius | posterior, K_9, log2 excess of a draw | life, failed %, session, new key, per signature | received: session, new key, per signature | drops that end a key, seeds per message in bits over Nilas's 17 for 2,200")
    for t, f, m, n, o in ((3, 1, 2, 3, {}), (5, 2, 3, 10, {}), (9, 4, 4, 30, {}), (17, 1, 16, 17, {}), (17, 4, 9, 53, {}), (17, 8, 4, 44, {}), (17, 8, 5, 122, {}),
                          (17, 8, 4, 44, dict(extra=ROOT, most=DAY)), (25, 8, 8, 150, {}), (25, 12, 5, 158, {})):
        c, us, uy, bw, bz, budget, n_life, fail, session, radius = whole(t, f, m, n, **o)
        got, got_key = 192 * bw + LINK * (f + 1), 64 * t + 32 * n + 32 * n * m / t + 64 * t + 4416 + 48 * t + LINK * (f + 1)
        post = (1 / width(us) ** 2 + budget / (width(uy) ** 2 - 4)) ** -.5
        tab = 2816 * (sum(theta(j) for j in joins(uy)) + len(uy) * 2.0**-94)
        print(t, f, m, n, "|", us, uy, bw, bz, budget, budget // 49, f"{radius:.0f}", f"| {post:.3f} {exp(2816 * log1p(theta(post / 9))):.4f} {log2(tab):.1f} |",
              f"{n_life:.0f} {100 * fail:.1f} {session} {key_bytes(t, f, m, n):.0f} {c:.0f} | {got} {got_key:.0f} {(got + got_key / n_life) / (1 - fail):.0f} |",
              (budget - 450) // 2402 + 1, f"{log2(n / n_life / (1 - fail) * 2200 / 17):.1f}")
    led = max(sum(g[k % 4] == x for k, g in enumerate(FAMILY44)) for x in (0, 1, 2, 4, 8, 9, 10, 11, 12))
    print(f"the written family of 44: a witness leads up to {led} groups, so a new key costs it {key_bytes(17, 8, 4, 44) + (led - 3) * 128:.0f}")
    print(f"44 groups with a life of 1,000 or more, whole bits: {whole(17, 8, 4, 44, least=1000)[0]:.0f}")
    print(f"control: K_9 at (26, 7.5) is 1.0035 in Nilas's proof: {exp(1536 * log1p(theta(7.5 / 9))):.4f}; at (7.5, 7.5): {exp(2816 * log1p(theta(7.5 / 9))):.4f}")
    small = 2.0**128 * (5 * 2**-256 + 2**-384 + 2 * 2.0**-512 * 2**40) + (8 + 2**48) * 2.0 ** (256 - 512)  # up to 2^8 groups
    print(f"small terms at 2^128 calls, 2^40 runs, 2^43 seeds, L < 2^11: log2 eps_0 {log2(small):.1f}, log2 U_s eps_set {43 + 11 + 128 - 876}")
    lq, sizes = log2(Q), []
    for g in FAMILY44:  # three members answer c and one c': 320 unknowns of width 484, under the nonce and the rounding of four shares of w
        sv = [np.linalg.svd([[z ** (r * p) for p in g] for r in range(4)], compute_uv=False) for z in np.exp(1j * pi * np.arange(1, 32, 2) / 16)]
        sizes.append(primal(320, lq, [(float(np.hypot(968, Q / 1024 / sqrt(12) * x)), 24) for x in np.ravel(sv)] + [(484.0, 320)])[0])
    print("block size of the primal attack: control, a stock key", primal(1280, lq, [(sqrt(20 / 3), 2816)])[0], "| one split session, over the 44 groups:", min(sizes), "to", max(sizes))
    print("\nbounds at 17 with 8 corrupt. m | hidden share C(9,m)/C(17,m) as 1/x, least covering over it | kB with no fixed bytes, key at a ninth of t and 9/17 of a vouch;",
          "with a dealt key, a fifth more room and posterior 6; with the share 1/17 on the second part | width and bits of one term | sets of m that hold one signer")
    ent = lambda y: log2(y * sqrt(2 * pi * exp(1)))
    for m in range(2, 10):
        phi = comb(9, m) / comb(17, m)
        r = best(phi, [(17, 1 / m)], 1 / m, 0, 4416 / 9 + SIG * 9 / 17)
        term = r["y"][0] / sqrt(comb(9, m)) if r else 0
        print(m, f"| {1 / phi:.0f} {COVER17[8].get(m, 24310) * phi:.2f} |", kb(r), free(m, phi, phi, 9 / 17, 6.0, 1.2), free(m, phi, 1 / 17), f"| {term:.0f} {1280 * ent(term):.0f} |" if r else "| - |", comb(16, m - 1))
    dealt = lambda g, m=9, h=9: 1 / m + max((m - u) / u * comb(h - g, u - g) / comb(h, u) for u in range(g, m + 1)) / m
    print("dealt terms with g holders, m = 9. g: bound, reached with masks on sets of g + 1:", *(f"{g}: {dealt(g):.3f}, {1 / 9 + (9 - g) / 81:.3f};" for g in (1, 2, 3, 4)),
          f"single dealers at 16 and 10 bits: {(160 * 16 * dealt(1) + 192 * 10 / 9) / 1e3:.2f} kB")
    print(f"control: at g = 1 the bound is 1/m + (m - 1)/(m h) = {1 / 9 + 8 / 81:.3f}")
    print(f"entropy for nine honest signers: response at width 608: {160 * ent(608) / 9:.0f} B, 947: {160 * ent(947) / 9:.0f} B; commitment to within 12,000: {192 * (lq - ent(12000) - 0.05) / 9:.0f} B,",
          f"{1536 * (lq - ent(12000)):.0f} bits; for sixteen at width 1,533: {(160 * ent(1533) + 192 * (lq - ent(12000) - 0.05)) / 16:.0f} B; left of a response given w and t: {(1280 * ent(600) - 1536 * (lq - ent(12000))) / 72:.0f} B")
