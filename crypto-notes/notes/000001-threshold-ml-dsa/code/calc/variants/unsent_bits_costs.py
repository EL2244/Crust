"""Nunatak with unsent bits (ideas/test-opened/nunatak-unsent-bits.md): the chance that an attempt signs, delays and
bytes for a signature, the distance of its signatures from those of one signer, the share of calm challenges,
and the chance to pass at a challenge chosen not to be calm.

It serves the lists of rivals at 2 of 3.
Views are ideal: psi, psi', w1, the dither of piece C and the offsets are uniform, and c is drawn apart from w1.
The chance that all fine arcs are inside is exact. Band, cap and hints are played on 40,000 views,
each with a new key and challenge. A batch is counted as in specs/nunatak.md, at precisions 17 and 16, with one tag of 32 bytes
for each signer and attempt. Messages carry the fields of steps 1 to 5 at the lengths below, in both schedules.
Direct links leave out the dealer's parts for E2 from what E1 sends. No unused attempt is counted.
Run: python3 unsent_bits_costs.py     (about four minutes)
"""
import sys

import numpy as np

from _nunatak_bytes import G, GAMMA1, GAMMA2, L65, batch, cell, few, packed, products, q, side

NZ, NW, BETA, OMEGA = L65.nz, L65.nw, L65.beta, L65.omega
B, BW, TOP, TOPW, KEPT, CAP = 17, 16, 5, 6, 6, 190
LOW, LOWW = cell(B) + 8 * BETA, cell(BW) + 16 * BETA
VIEWS, PART = 40000, 1000
checks = []


def check(name, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", name)


def arc(base, va, vb, bits):
    """Start and length of the arc from the cells of 2^bits values of va and vb. base is piece C less both offsets."""
    sa, sb = va >> bits << bits, vb >> bits << bits
    return (base + sa + sb) % q, np.minimum(sa + 2**bits, q) - sa + np.minimum(sb + 2**bits, q) - sb - 1


def inside(a, low):
    return (a[0] >= low) & (a[0] + a[1] <= q - low)


def hints(a, w1, ct0, u, dithers=30, zero=1):
    """Whether a coefficient may hint, and whether it must."""
    shift = w1 - 8 * G - u
    up, down, bot = (a[0] + a[1] - 1 + shift) // 16 + ct0, ct0 - (dithers - a[0] - shift) // 16, -GAMMA2 - zero * (w1 == 0)
    return (up > GAMMA2) | (down <= bot), (down > GAMMA2) | (up <= bot)


def draw(rng, n, low, given):
    """Uniform values, or values given that their fine arcs are inside."""
    v = rng.integers(0, q, (3, PART, n))
    while given:
        out = ~inside(arc(*v, KEPT), low)
        if not out.any():
            break
        v[:, out] = rng.integers(0, q, (3, out.sum()))
    return v


def play(rng, ct0, given):
    """For each view: places of the band on psi and on psi', the verdict, and the verdict if the band opened whole."""
    v, w = draw(rng, NZ, LOW, given), draw(rng, NW, LOWW, given)
    w1, u = rng.integers(0, 16, (2, PART, NW))
    coarse = arc(*w, 23 - TOPW)
    may, must = hints(coarse, w1, ct0, u)
    bz, bw = ~inside(arc(*v, 23 - TOP), LOW), ~inside(coarse, LOWW) | (may & ~must)
    verdicts = []
    for kept in (KEPT, 0):
        fine = arc(*w, kept)
        norms = (inside(arc(*v, kept), LOW) | ~bz).all(1) & (inside(fine, LOWW) | ~bw).all(1)
        count = np.where(bw, hints(fine, w1, ct0, u)[0], may).sum(1)
        verdicts.append((bz.sum(1) + bw.sum(1) <= CAP) & norms & (count <= OMEGA))
    return bz.sum(1), bw.sum(1), *verdicts


rng, free, given, stock, mean = np.random.default_rng(1), [], [], [], []
span = 2 * (GAMMA2 - BETA) - 1
for part in range(VIEWS // PART):
    ct0 = products(L65, PART, 100 + part)
    mean.append(abs(ct0).mean(1))
    free.append(play(rng, ct0, False))
    given.append(play(rng, ct0, True)[2])
    stock.append(few(np.maximum(np.where(ct0 > 0, ct0 - BETA - 1, -ct0 - BETA - 1 / 16), 0) / span, OMEGA))
nz, nw, passed, whole = (np.concatenate(x) for x in zip(*free))
given, stock, mean = np.concatenate(given), np.concatenate(stock), np.concatenate(mean)
error = lambda x: x.std() / len(x) ** 0.5

# The start of a fine arc is uniform. A fine cell has 64 values, but for the last one.
last = q % 2**KEPT
more = 2 * ((2**KEPT - 1) * (1 - last / q) + (last - 1) * last / q)
norms = (1 - (2 * LOW + more) / q) ** NZ * (1 - (2 * LOWW + more) / q) ** NW
p, dp = norms * given.mean(), norms * error(given)
under = nz + nw <= CAP
above, fine = 1 - under.mean(), -(-((23 - TOP - KEPT) * nz + (23 - TOPW - KEPT) * nw) // 8)
print(f"all fine arcs are inside with chance {norms:.4f}; then cap and hints pass in {given.sum():,} of {VIEWS:,} views, {given.mean():.4f} +- {error(given):.4f}")
print(f"an attempt signs with chance {p:.5f} +- {dp:.5f}, so a signature takes {1 / p:.2f} attempts")
print(f"band: {nz.mean():.1f} and {nw.mean():.1f} places in the mean; above the cap in {(~under).sum()} of {VIEWS:,} views, {above:.4f} +- {error(under):.4f}; Fine has {fine[under].mean():.0f} bytes under the cap")
check(f"free views pass in {passed.sum():,} of {VIEWS:,}, {passed.mean():.4f} +- {error(passed):.4f}, within three errors of the computed chance", abs(passed.mean() - p) < 3 * error(passed))
check(f"control: on points in place of fine arcs they pass in {whole.mean():.4f}, above this range", whole.mean() - p > 3 * error(passed))


# The rule on hints against FIPS 204, on true values behind fine arcs that are inside, with c t0 set within 12 of a cut.
edge = np.random.default_rng(2)
w = draw(edge, 4096, LOWW, True).reshape(3, -1)
w1, u, ua = edge.integers(0, 16, (3, w.shape[1]))
rest = w.sum(0) % q + w1 - 8 * G - u - ua
r = rest // 16
ct0 = np.where(r > 0, GAMMA2, -GAMMA2) - r + edge.integers(-12, 13, len(r))
x = (G * w1 + r + ct0) % q
low = (x + GAMMA2 - 1) % G - GAMMA2 + 1
true, used = np.where(x - low == q - 1, 0, (x - low) // G) != w1, abs(ct0) <= L65.tau * 2**12


def wrong(**change):
    may, must = hints(arc(*w, KEPT), w1, ct0, u, **change)
    return int((used & (true & ~may | must & ~true)).sum())


check(f"of {used.sum():,} places near a cut, each has its low part under gamma2 - beta, each true hint may hint, and each that must is one", abs(r).max() < GAMMA2 - BETA and wrong() == 0)
check(f"control: with no term 30 this breaks at {wrong(dithers=0):,} places, and with no term for w1 = 0 at {wrong(zero=0):,}", min(wrong(dithers=0), wrong(zero=0)) > 0)

# Lengths: a seal adds a tag of 64 bytes, a Mac has 64, a key, salt or one-time tag 32, a string or c~ 48, a flag 1.
# An ask holds a length (4), the plan with both fresh strings (66) and t (4) in the clear. f bytes of Fine come on top of third and fourth.
TAG, MAC, KEY, STRING = 64, 64, 32, 48
opening, top = packed(NW, 4) + STRING + 32, packed(NZ, TOP) + packed(NW, TOPW) + KEY
relay = KEY + MAC + TAG
size = dict(first=opening + TAG, second=opening + top + TAG, third=top + 1 + TAG + TAG, third_end=top + 1 + TAG,
            ask=4 + 66 + 4 + STRING + packed(NZ + NW, 1) + STRING + TAG, fourth=1 + TAG + TAG, end=1 + TAG,
            reply=2 * (KEY + MAC) + relay + TAG, relay=relay, release=1 + packed(NZ, 23 - TOP) + KEY + TAG + TAG)
print("bytes of messages through E1:", ", ".join(f"{k} {v:,}" for k, v in size.items()))
# The shorter schedule: four steps with no flag, two asks with the step in one byte, and three answers of a key and a Mac.
short = dict(first=opening + TAG, second=top + TAG, third=TAG + TAG, release=size["release"] - 1, ask=size["ask"] + 1 - packed(NZ + NW, 1),
             ask_band=size["ask"] + 1, answer=relay)
print("bytes of messages in the shorter schedule:", ", ".join(f"{k} {v:,}" for k, v in short.items()))
check("bodies and plain parts have the stated lengths, 848, 1,984, 2,976, 96 and 448 bytes",
      [opening, top, short["release"] - TAG, short["ask"] - 75 - TAG, short["ask_band"] - 75 - TAG] == [848, 1984, 2976, 96, 448])
check("a coordinate has the products of the check, 74 and 72 in the dealer's proof, 42 and 43 in a signer's", side(B, 3)[2:] + side(BW, 4)[2:] == (74, 42, 72, 43))
check("control: at the precisions of masked Nunatak it has others", side(16, 3)[2:] + side(14, 4)[2:] != (74, 42, 72, 43))


def ahead(n):
    """Bytes of a batch of n attempts. The plan has two bytes and stands in two messages of E1, and the label is longer by five."""
    x = batch([(NZ * n, B, 3), (NW * n, BW, 4)], n, 0, key_tags=0, attempt_tags=32)
    x["first"] += 2 * (2 - (4 + n)) + 5
    return x


def after(w, heads):
    """Sets, attempts and bytes for one signature in sets of w. heads: bytes at the head of a message, of an item and of a start."""
    message, item, start = heads
    sets = 1 / (1 - (1 - p) ** w)
    a = w * sets
    asked, ended, passes, asking = a * (1 - above), a * above, a * p, sets * (1 - above**w)
    f = asked * fine[under].mean()
    first = a * (size["first"] + start + 2 * item) + asked * (size["third"] + size["ask"] + item) + f + ended * size["third_end"] + message * (2 * sets + asking)
    second = a * (size["second"] + 2 * item) + asked * size["fourth"] + f + ended * size["end"] + size["release"] + (passes - 1) * size["end"] + passes * item + message * (2 * sets + 1)
    return sets, a, dict(dealer=asked * (size["reply"] + item) + message * asking, first=first, second=second, relayed=passes * (relay + item) + message)


def after_short(w, head):
    """The same in the shorter schedule, with a head on each message to a signer. A failed test sends nothing."""
    sets = 1 / (1 - (1 - p) ** w)
    a = w * sets
    asked = a * (1 - above)
    signer = a * (short["first"] + short["second"] + 2 * head) + asked * (short["third"] + fine[under].mean() + head)
    return sets, a, dict(dealer=(2 * a + asked) * (short["answer"] + head), first=signer + a * short["ask"] + asked * short["ask_band"],
                         second=signer + short["release"] + head)


for n in (16, 32):
    x = ahead(n)
    print(f"a batch of {n}: dealer {x['dealer']:,}, E1 {x['first']:,} and {x['relayed']:,} relayed, E2 {x['second']:,} bytes, {x['rounds']} round trips")
for w in (1, 4):
    sets, a, _ = after(w, (0, 0, 0))
    print(f"{w} at once: {a:.2f} attempts; through E1 {4 * sets + 2:.1f} delays ({2 * sets + 1:.1f} round trips), or {4 * sets + 1:.1f} with a direct link; in the shorter schedule {3 * sets + 1:.1f}")
print("kB sent for a signature, before the message + after it = in all; with roles in turns a party receives what it sends")
for name, count, heads in (("in turns through E1, bodies and tags", after, (0, 0, 0)),
                           ("the same, with heads of 2 bytes for a message, 7 for an item and 68 more for the name at a start", after, (2, 7, 68)),
                           ("the shorter schedule, bodies and tags", after_short, 0),
                           ("the same, with the name, sender and step (70 bytes) on each message to a signer", after_short, 70)):
    print(name)
    for n in (16, 32):
        for w in (1, 4):
            (_, a, y), x = count(w, heads), ahead(n)
            rows = {k: (x[k] * a / n / 1e3, y[k] / 1e3) for k in y}
            if "relayed" in rows:
                rows["first with the relay"] = tuple(u + v for u, v in zip(rows["first"], rows.pop("relayed")))
            rows["all three"] = tuple(sum(rows[k][i] for k in ("dealer", "first", "second")) for i in (0, 1))
            rows["roles in turns"] = tuple(u / 3 for u in rows["all three"])
            print(f"  batches of {n}, {w} at once: " + "; ".join(f"{k} {u:.1f} + {v:.1f} = {u + v:.1f}" for k, (u, v) in rows.items()))

# The distance from one signer. Signatures are stock ones weighted by their chance to fit, whose mean is
# p / (kappa p_s). One less this mean bounds the distance above, and values that never fit bound it below.
kappa, width = (2**23 / q) ** NZ, 2 * (GAMMA1 - BETA) - 1
plain = (width / (2 * GAMMA1)) ** NZ * (16 * span / q) ** NW
ps = plain * stock.mean()


def fit(at, sizes, back, low):
    """The chance that a fine arc is inside, where its start is at plus uniform terms of these sizes, less back."""
    law = np.ones(1)
    for m in sizes:
        law = np.convolve(law, np.ones(m) / m)
    upto = np.concatenate([[0], np.cumsum(law)])
    upto[-1] = 1
    return upto[np.clip(q - low - 127 - at + back + 1, 0, len(law))] - upto[np.clip(low - at + back, 0, len(law))]


zs, rs = np.arange(1 - GAMMA1 + BETA, GAMMA1 - BETA), np.arange(1 - GAMMA2 + BETA, GAMMA2 - BETA)
fz = fit(8 * (zs + G), (8, 8, 8, 8, 64, 64), 7 + 126, LOW)  # psi = 8 (z + G) + U - g, less the places in both cells
fr = np.concatenate([fit(16 * rs + 8 * G - w1, (16, 16, 16, 64, 64), 126, LOWW) for w1 in range(16)])
windows = fz.mean() ** NZ * fr.mean() ** NW
check(f"the windows let {windows:.4f} of the stock values fit, which is the chance of fine arcs over kappa and the norm tests", abs(windows * kappa * plain / norms - 1) < 1e-4)
check("control: with kappa over half of the places it is not", abs(windows * kappa**0.5 * plain / norms - 1) > 0.1)
DRAWS, weight, some = 10**6, 0, 1
for f, n in ((fz, NZ), (fr, NW)):  # places that fit in part, given that no place never fits
    part, count = f[(f > 0) & (f < 1)], rng.binomial(n, ((f > 0) & (f < 1)).sum() / (f > 0).sum(), DRAWS)
    weight = weight + np.bincount(np.repeat(np.arange(DRAWS), count), np.log(rng.choice(part, count.sum())), DRAWS)
    some *= (f > 0).mean() ** n
direct, least, most = 1 - some * np.minimum(1, np.exp(weight) / windows).mean(), 1 - some, 1 - p / (kappa * ps)
print(f"a stock pass signs with chance {ps:.4f}, kappa {kappa:.3f}; z lies in [{zs[fz > 0].min():,}, {zs[fz > 0].max():,}]")
print(f"distance from one signer: at least {1 - (fz > 0).mean() ** NZ:.3f} by the range of z, {least:.3f} with that of the low part, at most {most:.3f}; {direct:.3f} by the windows alone, on {DRAWS:,} draws")
check("the count by the windows lies between the bounds", least < direct < most)

# A challenge is calm for a key if the mean size of c t0 is at most 14,000.
CALM, KEYS, EACH = 14000, 4000, 500
calm, shares = mean <= CALM, []
print(f"mean size of c t0: {mean.mean():,.0f}, deviation {mean.std():.0f}; calm in {calm.sum():,} of {VIEWS:,} pairs of key and challenge, {calm.mean():.4f} +- {error(calm):.4f}")
for key in range(KEYS):
    t0 = (rng.integers(0, q, (NW // 256, 256)) + 2**12 - 1) % 2**13 - 2**12 + 1
    twice = np.concatenate([-t0, t0], axis=1)
    shifts = np.stack([twice[:, 256 - k : 512 - k].ravel() for k in range(256)]).astype(np.float32)  # row k is X^k t0; sums stay under 2^24
    c = np.zeros((EACH, 256), np.float32)
    np.put_along_axis(c, rng.random((EACH, 256)).argsort(axis=1)[:, : L65.tau], rng.choice([-1.0, 1.0], (EACH, L65.tau)), axis=1)
    shares.append((abs(c @ shifts).mean(1, dtype=float) <= CALM).mean())
shares = np.sort(shares)
print(f"by key, on {KEYS:,} keys and {EACH} challenges each: mean {shares.mean():.4f} +- {error(shares):.4f}, median {np.median(shares):.3f}; one key in 100 has {shares[KEYS // 100]:.2f} or less, and the lowest {shares[0]:.2f}")
check("the two shares agree within three errors", abs(shares.mean() - calm.mean()) < 3 * (error(shares) ** 2 + error(calm) ** 2) ** 0.5)

# A challenge chosen with t0 in view: from a random one, move a nonzero coefficient whenever the mean size of c t0 grows.
CHOSEN, TRIES, sizes, rates, rng = 56, 3000, [], [], np.random.default_rng(2)
for key in range(CHOSEN):
    t0 = (rng.integers(0, q, (NW // 256, 256)) + 2**12 - 1) % 2**13 - 2**12 + 1
    twice = np.concatenate([-t0, t0], axis=1)
    shifts = np.stack([twice[:, 256 - k : 512 - k].ravel() for k in range(256)])
    c = np.zeros(256, int)
    c[rng.permutation(256)[: L65.tau]] = rng.choice([-1, 1], L65.tau)
    ct0 = c @ shifts
    for _ in range(TRIES):
        i, j, sign = rng.choice(np.flatnonzero(c)), rng.choice(np.flatnonzero(c == 0)), rng.choice([-1, 1])
        moved = ct0 - c[i] * shifts[i] + sign * shifts[j]
        if abs(moved).sum() > abs(ct0).sum():
            c[i], c[j], ct0 = 0, sign, moved
    if abs(ct0).mean() > CALM and abs(c).sum() == L65.tau and (c @ shifts == ct0).all():
        sizes.append(abs(ct0).mean())
        rates.append(norms * play(rng, np.broadcast_to(ct0, (PART, NW)), True)[2].mean())
check(f"a search with t0 in view finds a challenge that is not calm for {len(rates)} of {CHOSEN} keys", len(rates) == CHOSEN)
print(f"at these challenges the mean size is {min(sizes):,.0f} to {max(sizes):,.0f}; views pass with chance {min(rates):.2f} to {max(rates):.2f}, on {PART:,} views each, and {np.mean(rates):.3f} in the mean")
check("this mean is below the chance over random challenges", np.mean(rates) < p - 3 * dp - 3 * error(np.array(rates)))
print(f"{sum(checks)} of {len(checks)} checks hold")
sys.exit(0 if all(checks) else 1)
