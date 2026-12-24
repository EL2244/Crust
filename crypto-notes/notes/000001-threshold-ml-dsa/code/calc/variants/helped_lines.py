"""Helped Moulin on lines, and Moulin on keys that groups share (ideas/test-hidden/moulin-helped-lines.md).

Run:  python3 helped_lines.py

Bytes are those that the busiest party sends, by the counts of code/calc/moulin/_majority_model.py and those of a block in
specs/signs-on-lines.md. A dealer lists told(s, g) values for a polynomial if each stream is known to g parties
(proofs/wedge-dealing.md), and g = 2 is pair keys. Section 1 returns 14 printed figures, and doubling the signs must miss them all.
Prices on keys of three or more parties are counts of listed values alone. They take one digest for all keys of a run unless a line says otherwise,
packed prices take nothing for binding these keys, and no deal is left partly unused. Section 5 tests the count for masks of full degree.
The chances p on lines are the least of code/calc/moulin/lines_rates.py, rounded down.
"""
import importlib
import sys
from itertools import combinations
from math import ceil, comb, log2, prod
from pathlib import Path

from _cores import replace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "moulin"))
E, HASH, NONCE, P, Q, TAG, coin, deposit, folds, four_rounds, key_entry, mac_values, per, seal, six_rounds, vp, vq = (
    getattr(importlib.import_module("_majority_model"), x) for x in "E HASH NONCE P Q TAG coin deposit folds four_rounds key_entry mac_values per seal six_rounds vp vq".split())

COINS = 1409      # products and bits of the hidden coins that open, for each attempt
PROFILE = {35: dict(K=240, signs=4007733, lines=675840, products=6314853, p=0.572), 18: dict(K=238, signs=5805993, lines=670400, products=8094079, p=0.580),
           0: dict(K=32, signs=62716 * 32, lines=2816 * 32, products=72329 * 32, p=0.580), 4: dict(K=4, signs=62716 * 4, lines=2816 * 4, products=72329 * 4, p=0.580)}
told = lambda s, g: max(s + 2 - g, 0) / (g - 1)


def plain(f, m, profile, g=2, more=(0, 0), each_key=False, scale=1, lean=None):
    """One unpacked batch. Profiles 0 and 4 are fresh signs. lean: no sealed layer, and one audited rounding in four."""
    B, lines = PROFILE[profile], profile in (18, 35)
    K, signs, lean = B["K"], B["signs"] * scale, lines if lean is None else lean
    audit, (k1, k2), tags = K // 4 if lean else K, folds(B["products"]), TAG * (m - 1)
    work = signs + B["lines"] + 1165 * K + 2 * E * (2 + k1 + k2)
    kp, kq = (K + audit + 1) * 2816 + 498 * K + E + more[0], (K + audit) * 2816 + 2 * E + more[1]
    deal = told(f - 1, g) * (vp(per(work, f + 1)) + vq(per(2 * E, f + 1))) + told(m - f - 2, g) * (vp(per(kp, f + 1)) + vq(per(kq, f + 1)))
    rounding = HASH * (K + audit) + vq(2816 * (K + audit)) + 64 * audit + 256 * lines
    shown = vp(signs) + vp(B["lines"]) + vp(2816 * K) + vp(256 * K) + vp(COINS * K)
    test = coin(E) + vp(E * (2 * k1 - 2)) + vp(E) + vp(2 * E * k2) + vp(E) + 2 * tags + vp(5 * E) + vq(2 * E)
    hashes = HASH * (m - 1) + (g > 2) * (HASH * comb(m - 1, min(g, m - f) - 1) if each_key else 64)      # one digest, or a hash for each run key
    other = NONCE + hashes + tags + vp(40) + vq(40) + sum(key_entry(f, m)) + (0 if lean else seal(m, 17))
    return dict(all=deal + rounding + shown + test + other, deal=deal, values=work + kp + kq, modq=kq, K=K, p=B["p"])


def majority(T, f, profile, g=2, **kw):
    b, on = plain(f, max(T, 2 * f + 1), profile, g, **kw), six_rounds(f, T, 1)
    return (b["all"] / b["K"] + on[0]) / b["p"] + on[1], b


def helped(T, f, profile, g=2, **kw):
    K = PROFILE[profile]["K"]
    b = plain(f, max(T, 2 * f + 1), profile, g, mac_values(K, T), **kw)
    return max(b["all"] + deposit(K, T), b["all"] + K * four_rounds(T, 1)) / K / b["p"], b


def packed(profile, g=2, covers=True, helped_by=0, scale=1, f=8, kappa=5, m=25, holders=17, test=1):
    """One block a slot, or packed fresh signs. test 0: the batch makes the nonce alone, with no noise, mask, cells or product with the key.
    covers names the keys for masks of full degree (specs/moulin-packed.md, Algorithm 2). True: pair keys, with kappa - 1 listed values a mask.
    A number above 2: keys of that many parties deal the masks with the target zero. Such a mask is a sharing of degree m - 1 - kappa times the
    polynomial that vanishes on the slots, so the wedge lists told(kappa - 1, covers) values. Masks that mix or unpack have chosen slots and keep
    their lists. False: all seeds, which give each mask with no list."""
    B, w, d = PROFILE[profile], m - f, f + kappa - 1
    if profile:
        K, signs = kappa * B["K"], B["signs"] * scale / B["K"] - 764 * (1 - test)
        shown, work, products = (signs + 5 * 2816 + test * (764 + COINS)) / kappa, (signs + 4 * 2816 + test * (764 + 1165)) / kappa, 6.5e6
        zero = work + test * 2 / kappa      # a square for each source, a product for each working mask, and two bits
    else:
        K, u = 32, 11 * per(256, kappa)
        group = test * per(K, kappa) / K
        shown, work, products = (22 * scale + 5) * u + (2 * 764 + COINS) * group, (22 * scale + 4) * u + (764 + 1929) * group, 82 * u * K
        zero = work - u + 2 * group      # the same, less the mixed products
    (k1, k2), more = folds(int(products)), mac_values(K, helped_by) if helped_by else (0, 0)
    kp, kq = 1.25 * 2816 + test * 498 + (test * 2816 + 2 * E * (k1 + k2) + more[0]) / K, 1.25 * 2816 + more[1] / K
    deal = 5.5 * work / w * told(m - d - 2, g) + (5.5 * kp + 2.875 * kq) / w * told(holders - f - 2, g)
    wide = 5.5 * (kappa - 1) * (shown + (0 if profile else 0.25 * 2816 / kappa)) / w * bool(covers)
    if covers > 2:
        wide -= 5.5 * (kappa - 1 - told(kappa - 1, covers)) * zero / w
    fixed = (vp(E * (2 * k1 - 2)) + vp(2 * E * k2) + HASH * (m - 1) + 6 * TAG * holders + test * sum(key_entry(f, holders)) + (0 if profile else seal(m, 12 + 4 * test) + test * seal(holders, 2))) / K
    attempt = 5.5 * shown + deal + wide + 1.25 * (HASH + 2.875 * 2816) + 16 + test * 5.5 * 256 + fixed
    if helped_by:
        return (attempt + max(deposit(K, helped_by) / K, four_rounds(helped_by, 1))) / B["p"]
    return (attempt + six_rounds(f, holders, 1)[0]) / B["p"] + six_rounds(f, holders, 1)[1]


def controls(scale):
    rows = [(majority(T, f, 35, scale=scale), block, later) for T, f, block, later in ((3, 1, 34.6, 268), (7, 3, 52.4, 397), (17, 8, 62.3, 470), (67, 33, 68.1, 526))]
    return ([(b["all"] / 1e6, block) for (_, b), block, _ in rows] + [(v / 1e3, later) for (v, _), _, later in rows]
            + [(majority(17, 8, 18, scale=scale)[0] / 1e3, 595), (helped(13, 12, 0, scale=scale)[0] / 1e3, 1370), (helped(5, 4, 0, scale=scale)[0] / 1e3, 1184),
               (packed(0, scale=scale) / 1e3, 363), (packed(0, helped_by=9, scale=scale) / 1e3, 379), (packed(35, scale=scale) / 1e3, 177)])


good, missed = (sum(abs(v / printed - 1) < 0.01 for v, printed in controls(scale)) for scale in (1, 2))
print("1. Controls:", [(round(v, 1), printed) for v, printed in controls(1)])
print(f"{'ok  ' if (good, missed) == (14, 0) else 'FAIL'} {good} of 14 printed figures return within 1%, and {missed} with the signs doubled")
print("2. T = f + 1 of 2f + 1 on pair keys, kB for a later signature: 35 directions; 18; fresh signs; fresh signs unsealed on the audit of lines; MB of a block at a helper and a signer")
for T in (2, 3, 4, 5, 7, 9, 11, 13):
    v, b = helped(T, T - 1, 35)
    print(f"   {T} of {2 * T - 1}: {v / 1e3:.0f}; {helped(T, T - 1, 18)[0] / 1e3:.0f}; {helped(T, T - 1, 0)[0] / 1e3:.0f}; {helped(T, T - 1, 0, lean=True)[0] / 1e3:.0f}; {(b['all'] + deposit(240, T)) / 1e6:.1f}, {b['all'] / 1e6:.1f}")
v, b = helped(13, 12, 35)
four = helped(13, 12, 4)[1]
print(f"   13 of 25: {240 * b['p']:.0f} signatures a block, dealing {b['deal'] / (b['all'] + deposit(240, 13)):.2f} of the bytes, batches of four until one signs {(four['all'] + deposit(4, 13)) / (1 - 0.42 ** 4) / 1e6:.1f} MB, "
      f"a block pays from {ceil((b['all'] + deposit(240, 13)) / helped(13, 12, 0)[0])} signatures on; 17 of 25 beside 12: {helped(17, 12, 35)[0] / 1e3:.0f} kB; 9 of 25 beside 8, packed: {packed(35, helped_by=9) / 1e3:.0f}")
lie = log2(240 * (float(P) ** -4 + 2 * float(Q) ** -8))
print(f"   lies in four rounds: 2^{lie:.1f} a block, 2^{lie + 60 - log2(240):.1f} at 2^60 attempts")
p, macs = b["p"], mac_values(240, 13)
kept = 7.3e6, vp(macs[0]) + vq(macs[1]), deposit(240, 13)      # outputs of one block and key share, as the benchmark's row on stored bytes has them on lines at 17 of 25; MAC values; terms
print(f"   rounds after the message: {4 / p:.1f}, or {4 + 4 * (1 - p) + (1 - p) ** 2 * (5 / p + 1):.1f} if six rounds follow two failed attempts; "
      f"a signer keeps {' + '.join(f'{x / 1e6:.2f}' for x in kept)} = {sum(kept) / 1e6:.2f} MB of outputs, MAC values and terms")
print("3. Keys of g parties at 13 of 25: keys a party; kB on lines with one digest, with 192 bytes for each run key; fresh signs; MB of stream and core-seconds (2 ns a product) a signature")
n = b["values"] / 240 / b["p"]
for g in (2, 3, 5, 7, 13):
    stream = g * comb(24, g - 1) / (13 * comb(11, g - 2))
    products = stream + (24 * replace(23, g - 2, 11) + replace(24, g - 1, 11) + (g - 1) * comb(24, g - 1) + replace(24, g - 2, 11)) / (13 * comb(11, g - 2)) * (g < 13)
    print(f"   {g}: {comb(24, g - 1):,}; {helped(13, 12, 35, g)[0] / 1e3:.0f}, {helped(13, 12, 35, g, each_key=True)[0] / 1e3:.0f}; {helped(13, 12, 0, g)[0] / 1e3:.0f}; {n * stream * 6 / 1e6:.3g}, {n * products * 2e-9:.2g}")
print(f"   {n:.0f} random values a signature; all seeds at 3 of 5 to 11 of 21:", [round(helped(T, T - 1, 35, T)[0] / 1e3) for T in (3, 4, 5, 7, 9, 11)],
      "| keys of 5 at 29 to 45 parties:", [(N, round(helped(N // 2 + 1, N // 2, 35, 5)[0] / 1e3)) for N in (29, 33, 37, 41, 45)])
print("4. 8 corrupt. Seventeen prepare, lines, g = 2, 3, 5 and all seeds:", [round(majority(17, 8, 35, g)[0] / 1e3) for g in (2, 3, 5, 9)])
for profile, name in ((35, "packed lines, batches of 1,200"), (0, "packed fresh signs, batches of 32")):
    for T in (0, 9):
        print(f"   {name}, {'nine sign' if T else '17 sign'}: pair keys, g = 3 and g = 5 with masks on pair keys, all seeds:",
              [round(packed(profile, g, covers, T) / 1e3) for g, covers in ((2, True), (3, True), (5, True), (99, False))],
              "| zero masks on the keys of three, of five, and on further keys of six beside those of five:", [round(packed(profile, g, covers, T) / 1e3) for g, covers in ((3, 3), (5, 5), (5, 6))])
zero = (PROFILE[35]["signs"] / 240 + 4 * 2816 + 764 + 1165 + 2) / 5 / PROFILE[35]["p"]
print("   MB of stream that a party reads for the zero masks of a signature on lines, on pair keys and on keys of three and five:", [round(zero * g * comb(24, g - 1) / (17 * comb(4, g - 2)) * 6 / 1e6, 1) for g in (2, 3, 5)])
print("   a hash of 192 bytes for each key of a run, on keys of three and five, adds kB on lines and on fresh signs:", [[round(HASH * comb(24, g - 1) / K / PROFILE[x]["p"] / 1e3, 1) for g in (3, 5)] for x, K in ((35, 1200), (0, 32))])

print("5. Masks of full degree")
hm, W = importlib.import_module("_majority_model"), {"__file__": __file__}
exec((Path(__file__).resolve().parent / "wedge_dealing.py").read_text().split("\nbad = []")[0], W)
ring = W["Ring"](Q, 1, [0, 1])


def zero_masks(m, kappa, f, g, more=0):
    """One deal among m parties: values listed for a mask, whether each mask is zero on the slots, and whether it is uniform among such words beside the list
    and the values of any f receivers. more moves the degree of the sharings."""
    e, at = m - 1 - kappa + more, ring.points(m + kappa)
    d, parties, zero = W["deal"](ring, m - 1, e, g - 1, kappa + 1), at[kappa:], True      # the place after the slots is the dealer's
    for n, J in enumerate(d["polys"]):
        points = [d["slots"][n * (kappa + 1) + kappa]] + [d["point"][p][J] for p in range(m - 1)]
        for slot in at[:kappa]:
            c = [w[0] * prod(x[0] - s[0] for s in at[:kappa]) for w, x in zip(W["weights"](ring, parties, slot), parties)]
            zero &= not any(sum(a * row[i][0] for a, row in zip(c, points)) % Q for i in range(len(d["sets"])))
    rows = lambda C: d["D"] + [d["point"][p][J] for p in [p for p in range(m - 1) if p not in C][:m - kappa - f] for J in d["polys"]]
    return len(d["D"]) / len(d["polys"]), zero, all(W["rank"](ring, W["unread"](d, rows(C), C)) == len(rows(C)) for C in combinations(range(m - 1), f))


def saved(m, kappa, f, g):
    """Bytes that packed() takes off fresh signs, and the same from the listed values of a deal and the zero masks in the sizes of _majority_model.py."""
    _, groups, _, _, signs, masks, _ = hm.packed_sizes(kappa, 32)
    return (packed(0, 2, True, f=f, kappa=kappa, m=m, holders=2 * f + 1) - packed(0, 2, g, f=f, kappa=kappa, m=m, holders=2 * f + 1),
            5.5 * (kappa - 1 - zero_masks(m, kappa, f, g)[0]) * (signs + masks + 2 * groups) / (m - f) / 32 / PROFILE[0]["p"])


shapes = [(m, kappa, f, g) for m, kappa, f in ((9, 3, 2), (11, 4, 2)) for g in range(2, kappa + 2)]
whole, rounds = packed(0) - packed(0, 2, False), dict(hm.packed_batch(8, 5, 25, 17, 32, "rounder"))["wide masks"] / 32 / PROFILE[0]["p"]
left, tied = packed(35, 2, 6) - packed(35, 2, False), 5.5 * 4 * (2816 + 242) / 5 / 17 / PROFILE[35]["p"]      # coordinates of a nonce and tied values of both coins (code/moulin/lines/src/packed/layout.rs)
tests = [("among 9 on three slots and 11 on four, with keys of 2 to one more than the slots, a deal lists told(kappa - 1, g) values a mask, and its masks are zero on the slots and uniform beside any two receivers",
          all(zero_masks(*x) == (told(x[1] - 1, x[3]), True, True) for x in shapes)),
         ("control: on sharings of one degree more the masks are not zero on the slots, and on one degree less they are not uniform",
          not any(zero_masks(*x, more=1)[1] for x in shapes if x[3] <= x[1]) and not any(zero_masks(*x, more=-1)[2] for x in shapes)),
         (f"on pair keys the lists for fresh signs take {whole / 1e3:.1f} kB, the {rounds / 1e3:.1f} in the rounds of _majority_model.py within 1%", abs(whole / rounds - 1) < 0.01),
         ("what wider keys take off these lists is the count of those deals times the zero masks of that model", all(abs(a - b) < 1e-6 for a, b in (saved(*x) for x in shapes if x[3] > 2))),
         (f"on lines keys of six leave {left / 1e3:.2f} kB, the {tied / 1e3:.2f} of the masks that unpack", abs(left - tied) < 1e-6)]
for name, holds in tests:
    print("ok  " if holds else "FAIL", name)
sys.exit(0 if (good, missed) == (14, 0) and all(holds for _, holds in tests) else 1)
