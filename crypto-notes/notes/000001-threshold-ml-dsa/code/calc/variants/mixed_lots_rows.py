"""Rows, conditions (M1) and (M2), constants and costs of packed Nilas on mixed lots.

Run: python3 mixed_lots_rows.py          (M1) on at most 100 sets of honest makers for each row
     python3 mixed_lots_rows.py --all    (M1) on all sets, which takes 25 minutes at f = 8 and two hours at f = 12 for 25 makers
"""
import sys
from math import ceil, exp, log, log1p, log2, pi, sqrt

import numpy as np

from _majority_rows import Q, gap_fail, tail
from _mixed_lots import ROWS, build, check, counted, necklaces, spectra

BANDS = {3: [(16, 3), (8, 3), (3, 3)], 4: [(16, 4), (4, 4)], 5: [(16, 5)], 9: [(8, 9), (1, 8)], 13: [(4, 13), (3, 10)], 17: [(4, 17), (1, 12)]}
# Packed Moulin as root of a list of 25 with 8 corrupt, by the count of moulin/majority-costs.py: a signature with its share of a batch of 32 in stock, or with a fresh batch of four.
# The root's own key generation and resharing, and the signature by which its key certifies their report, are not counted.
ROOT, FRESH, DAY = 363000, 1048000, 1440


def sizes(n, t, f, r, bw, bz):
    """Bytes: a dealer's new key, another maker's, a batch, a session, a session's download and a new key's."""
    size, b = 2 * bz, BANDS[t - f]
    points = lambda u: n - 1 - t + u
    other, rows = 64 + 32 * (n - 1), sum(h for h, _ in b)
    return (other + 4480 + 48 + 3309 + size * sum(16 * points(u) for _, u in b), other, r * (192 * bw + size * sum(h * points(u) for h, u in b)),
            rows * size + 64 + 16 * (t - 1), 192 * bw + rows * size + 64 * (t - 1) + 16 + t, 64 * (n - 1) + 112 * (f + 1) + 4416 + 32 + 16 * size * len(b))


def outages(n, t, k, ahead, ok, runs=20000):
    """Mean messages and batches of a key. Each live maker is lost with chance 1 - e^-0.01 after each message. A key starts with
    ahead batches, takes one more when its stock is spent and nobody is lost, and ends with no nonce or under t makers."""
    rng = np.random.default_rng(7)
    up, left, dealt, signed = np.full(runs, n), np.full(runs, float(ahead * k)), np.full(runs, ahead), np.zeros(runs)
    live = np.ones(runs, bool)
    while live.any():
        more = live & (left < 1 / ok) & (up == n)
        left, dealt = left + k * more, dealt + more
        live &= left >= 1 / ok
        left, signed = left - live / ok, signed + live
        up = up - rng.binomial(up, 1 - exp(-0.01)) * live
        live &= up >= t
    return signed.mean(), dealt.mean()


def costs(n, t, f, r, k, batches, bw, p, z, gap):
    dealer, other, batch, online, got, keygot = sizes(n, t, f, r, bw, p.bit_length())
    ok, cap = (1 - gap_fail(gap)) * (1 - 2 * tail(p / 2 / z)) ** 1280, k * batches
    key, fixed, turn = other + (dealer - other) * (f + 1) / n, 64 + 16 * (t - 1), online * (1 - t / n) / ok
    plain = (online + batch / k) / ok
    sent, lists = plain + key / (cap * ok), [((f + 1) * 3309 + (t - f - 1) * (f + 1) * 16) / x for x in (t, n)]
    out = (f"fail {100 * (1 - ok):.1f}%; sent {sent:.0f}, after the message {online}, received {(got + keygot / cap) / ok:.0f}; mean of all makers {sent - turn:.0f}; "
           f"witnesses in turn {sent - fixed * (1 - (f + 1) / t) / ok:.0f}; 16 messages a request {sent - fixed * 15 / 16 / ok:.0f}; 32-byte echoes {sent + 16 * (t - 1) / ok:.0f}; "
           f"key {dealer} or {other}, batch {batch}; a list of f + 1 in turn, mean of T and of all makers {lists[0]:.0f}, {lists[1]:.0f}")
    if f == 8:
        out += f"; root, a day {plain + (key + ROOT) / DAY:.0f}"
    for ahead in (1, 2) if n > t else (1,):
        m, b = outages(n, t, k, ahead, ok)
        lost = online / ok + (key + b * batch) / m
        out += f"\n  outages, batches ahead {ahead}: {m:.1f} messages a key, {lost / 1e3:.2f} kB (mean of all makers {(lost - turn) / 1e3:.2f})" + (f", root {(lost + FRESH / m) / 1e3:.0f} kB" if f == 8 else "")
    return out


print("control: one hidden nonce a response, a count of 1,024 needs a budget of 84,368 in Nilas's script:", round(49 * counted(np.ones((1, 1)), 1024, 232 * log(2) + log(128)), -2))
print("control: the toy counts 25,533 or 832, 27,896 and 626 bytes:", *(round(x) for x in sizes(25, 17, 8, 4, 11, 17)[:4]))
print("control: under outages a key of 17 signers serves 6.4 messages in the note on roots:", round(outages(17, 17, 10**6, 1, 1.0)[0], 1))
rng, done, kernel = np.random.default_rng(1), {}, {}
for (n, t, f), x in ROWS.items():
    m, sets = build(x["g"], x["e"], x["r"]), necklaces(n, n - f)
    k = m.shape[1]
    if (n, f) not in done:
        few = sets if "--all" in sys.argv or len(sets) <= 100 else sets[rng.choice(len(sets), 100, replace=False)]
        done[n, f] = spectra(m, sets), check(m, few), len(few)
    eig, (index, top), tried = done[n, f]
    beta = 49 * counted(x["y"] ** 2 * eig - 4, x["batches"])
    post, d = (1 / x["s"] ** 2 + beta) ** -0.5, ((n - f) * x["r"] - k) * x["batches"]
    kernel[n, t, f] = d
    print(f"\n{t} of {n}, f = {f}: r {x['r']}, k {k}, L {k * x['batches']}, d {d}, widths {x['s']:.1f} and {x['y']:.0f}, b_w {x['bw']}, P {x['p']}, R {x['radius']}, z {x['z']:.0f}, gap {x['gap']:.0f}")
    print(f"  (M1) on {tried} of {len(sets)} sets: index {index:.0f}, largest singular value {top:.0f} against {x['y'] / 12.2:.0f}: {index == 1 and top <= x['y'] / 12.2}")
    print(f"  (M2) on all sets: posterior {post:.3f}: {post >= 7.5}; control, with 10% more batches: {(1 / x['s'] ** 2 + 49 * counted(x['y'] ** 2 * eig[np.argsort(eig[:, 0])[:1000]] - 4, 1.1 * x['batches'])) ** -0.5 >= 7.5}")
    print(f"  hidden share of the noise: mean 1/{(x['nu'] / eig).mean(1).max():.1f}, worst direction 1/{x['nu'] / eig[:, 0].min():.0f}, as charged 1/{x['nu'] * beta * x['y'] ** 2 / 49 / (k * x['batches']):.1f}")
    print("  " + costs(n, t, f, x["r"], k, x["batches"], x["bw"], x["p"], x["z"], x["gap"]))

x = ROWS[17, 17, 8]
gap = sqrt(x["z"] ** 2 + 34 / 12 * (Q / 2**11) ** 2)
ok = (1 - gap_fail(gap)) * (1 - 2 * tail(x["p"] / 2 / x["z"])) ** 1280
d, o, batch, online = sizes(17, 17, 8, 8, 0, 17)[:4]
print(f"\nshared images at 17 of 17, 11 bits: {(online + 242 + (batch + 8 * 85 * 22) / 51 + (o + (d - o) * 9 / 17) / 1479) / ok:.0f}; images in exact shares modulo q at 17 of 25: about {1194 - 169 + 23 / 8 * (176 + 173 * 16 * 4 / 50):.0f}")
y, s = 12.8 * sqrt(2451 + 182**2), 12.8 * sqrt(17)
z = sqrt(24 * y * y + 441 * s * s)
gap = sqrt(z * z + 2 * (Q / 4096) ** 2)
print(f"5,000 nonces at 17 of 25: posterior {(1 / s**2 + 49 * counted(y * y * done[25, 8][0] - 4, 100)) ** -0.5:.3f} on all sets, bound on the singular value {y / 12.2:.0f}, d 1800, R {2.4 * sqrt(gap**2 + 49 * 2**26 / 12):.0f};",
      costs(25, 17, 8, 4, 50, 100, 12, 131071, z, gap).split(",")[0])
g, e = (rng.permutation(200) % 4).reshape(2, 100), rng.choice([-1, 1], (2, 100))
e[0, 7] = e[1, 30] = 0
print(f"67 of 100, f = 33, r 4, k 200: the determinant forces a singular value of {exp(np.log(spectra(build(g, e, 4), rng.permutation(100)[None, :67])).sum() / 136):.0f} or more, where widths near 1,310 allow 107")
up = lambda bits: f"{ceil(10 * bits) / 10:.1f}"  # losses are rounded up
both = max(kernel[17, 17, 8], kernel[25, 17, 8])  # the table for 17 signers has both rows, and the bound takes the larger kernel
print(f"the factor U (d + 1) on MLWE over 2^30 keys of 25 makers and one table, rounded up: {up(30 + log2(25 * (both + 1)))} bits at 17 signers, or {up(30 + log2(9 * (both + 1)))} if only dealers' offers count;",
      f"{up(30 + log2(25 * (kernel[25, 25, 8] + 1)))} at 25 of 25, {up(30 + log2(25 * (kernel[25, 25, 12] + 1)))} with 12 corrupt, {up(30 + log2(25 * 1801))} for 5,000 nonces;",
      f"Nilas at 17: {up(30 + log2(17))}; guess of an echo 2^{ceil(30 + log2(25) - 128)}")

ripple = lambda a: 2 * sum(exp(-2 * (pi * a * j / 9) ** 2) for j in range(1, 9))
print(f"\nK_9 at 7.5: {exp(2816 * log1p(ripple(7.5))):.4f}; log2 delta_9 at 12: {log2(ripple(12)):.1f}; log2 of the factor on the ripples less 1: {log2(2816 * 1800 * 2**-49):.1f} at d = 1800")
print(f"tail: log2(128 e^-166) = {log2(128) - 166 / log(2):.1f}; polynomial: roots {int(1280 / log2(Q))}, log2 mass {4 - 640 * log2(3):.1f}; d + 1 in bits, rounded up:",
      ", ".join(f"{up(log2(d + 1))} at {d}" for d in sorted({*kernel.values(), 1800})))
