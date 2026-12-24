"""Bytes and rounds of helped Gyre, from the counts of proofs/gyre-helped.md (sections 1, 2, 6 and 7).

Run: python3 helped.py
A value of F_q takes 23 bits. M helpers, at most h of them corrupt, run groups of k attempts for T signers. Bytes are those
that one party sends. The bytes of a batch on short masks and of key generation are checked against runs of code/gyre-helped.
Rounds take enough attempts as ready that no signature waits for a batch. Reuse, band opening, new signer sets, a second level
and one key for all have no code, and follow the text alone.
"""
import random
import sys
from math import ceil, comb

Q, BETA, GAMMA2 = 8380417, 196, 261888
L, K, V = 1280, 1536, 23 / 8
MAC, KEM = 32, 1568
HINTS = 0.996  # about the share of attempts with at most 55 hints (circuit.out has it for Gyre's window)


def check(name, ok, control):
    print("pass" if ok else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    if not ok or control:
        sys.exit(1)


def low_passes(centre, lo, hi):
    """The chance of tests T1 to T3, for a window [lo, hi] on v and a uniform offset o."""
    size = sum(min(o + Q - 16 * BETA, 16 * (centre + hi + 1) - w) - max(o + 16 * BETA, 16 * (centre + lo) - w)
               for o in range(-511, 513) for w in range(16))
    return (size / (1024 * 16 * Q)) ** K * HINTS


HIGH = (1 - 16 * BETA / Q) ** L
LOW = {"short": low_passes(GAMMA2, -261683, 261682), "band": low_passes(GAMMA2 - 8, -261691, 261691)}
live = lambda fresh: (1 - 1 / Q) ** fresh  # no opened value of a slot is zero


def picks(n, k):
    """The mean number of candidates that k slots pick for one coefficient, when each takes its first n that pass."""
    fail = 1 - Q / 2**23
    return sum(1 - (1 - comb(j + x, x) * fail**x * (1 - fail) ** (j + 1)) ** k for j in range(n) for x in range(13)) / n


def program(form, k, reuse=False, new=True):
    """Fresh values, opened shows, kept shows and the pairs of the check for one group. With reuse the nonce and its low bits
    are kept by one show each, at one slot too (rule 5), and a group on old nonces draws no candidates for them."""
    sums = k > 1  # a sum by public weights needs a show of its own on packed values
    slots = (L + 12) * new + K + 14
    bits, trits = {"short": (6 * L + K, 2 * (L + K)), "band": (15 * L + 12 * K, 0)}[form]
    fresh = 24 * slots + bits + trits + 4 * K + 6 * K
    opened = fresh + K  # squares, cubes, products of tests, and D
    kept = 2 * slots + trits + 6 * K
    pairs = opened - K + kept
    if sums:  # the forms of the range tests; R, three forms and E; y0 - m, or y and the two masked values
        x, r = picks(L, k), picks(K, k)
        kept += 2 * slots + 5 * K + L + (L + K) * (form == "band")
        pairs += 33 * slots + K * (43.5 * r + 12) + 20 * L * x * (not reuse)
        pairs += 10 * L + 9 * K if form == "short" else 15 * L + 16 * K
        pairs += (26 * x if new else 2 * k) * L if reuse else 23 * x * L
    kept += 2 * L if reuse else L * sums
    return fresh, opened, kept, pairs


def engine(m, h, k, fresh, opened, kept, pairs, covers=True):
    """Bytes of one batch at one helper, up to its last echo. The code gives each routed reply 36 bytes for each helper."""
    deal = lambda sharings, zeros: ceil(sharings / (m - h)) * (m - h - k - 1) + ceil(zeros / (m - h)) * (k - 1) * covers
    folds, pairs = 0, ceil(pairs)
    while pairs > 16:
        folds, pairs = folds + 1, ceil(pairs / 16)
    shown, coins = 16 * (30 * folds + 2 * pairs), (folds + 2) * ceil(16 / k)
    values = deal(fresh + kept, opened + kept) + opened + kept + deal(shown + coins + 48, shown) + shown + coins + 64
    return values * V + (folds + 6) * (36 * m + 5) + 64


def batch(form, m, h, k, t, groups, share=None, covers=True):
    """A batch with its hand-off, and the chance that a slot is live. With reuse, a share of the groups has new nonces."""
    new = program(form, k, share is not None)
    old, s = (new, 1) if share is None else (program(form, k, True, False), share)
    fresh, opened, kept, pairs = (groups * (s * a + (1 - s) * b) for a, b in zip(new, old))
    handed = L + K + 308 + 11 * t + (L // 2 if form == "short" else 7 * (L + K) + 18 + 24 * t)
    fresh += groups * (18 + 12 * t) * (form == "band")
    sent = engine(m, h, k, fresh, opened, kept, pairs, covers) + groups * (handed * V + 4) + MAC * t + 64
    sent += (64 + groups * k * (1 + 2 * K)) / m  # a helper's piece of rid and of the public part
    return sent, s * live(new[0]) + (1 - s) * live(old[0])


# A nonce ends when its response opens or its slot is void, in a group on new or on old nonces.
END = [1 - (1 - LOW["short"]) * live(program("short", 1, True, new)[0]) for new in (True, False)]
SPENT = END[1] / (1 - END[0] + END[1])


def signature(form, m, h, k, t, share=None, at_once=1):
    """A helper's bytes, a signer's bytes and the rounds after the message, in batches of 32 attempts, rounded up to whole groups."""
    low, groups = LOW[form], ceil(32 / k)
    sets = 1 / (1 - (1 - HIGH * low) ** at_once)
    tries = sets * at_once
    sent, alive = batch(form, m, h, k, t, groups, share)
    helper = sent / (groups * k * alive) * tries
    if form == "band":  # about 65 masks open under the first lock; stops at the cap on the band are left out
        return helper, (tries * (308 + L + K + 65 + 11 * t) + 12 + L + 12 * t) * V, 3 * sets + 2
    last = (L // 2 + 11 * t) * V
    if share:  # the low part opens first, and each closed attempt takes one MAC for each helper
        return helper, tries * ((308 + K + low * L) * V + (1 - low) * MAC * m) + last, (2 + low) * sets + 1
    return helper, tries * (308 + L + K) * V + last, 2 * sets + 1


def fresh_share(k, batches, ahead=0, runs=200):
    """The share of groups on new nonces over the first batches, with some batches made ahead of their use. A group takes old
    nonces only if each slot has one free."""
    rng, groups, new = random.Random(1), ceil(32 / k), 0
    for _ in range(runs):
        free, waiting = [0] * k, []
        for _ in range(batches):
            more = max(0, groups - min(free))
            new, free = new + more, [c - groups + more for c in free]
            ends = [END[0]] * more + [END[1]] * (groups - more)
            waiting.append([sum(rng.random() > e for e in ends) for _ in range(k)])
            if len(waiting) > ahead:
                free = [c + back for c, back in zip(free, waiting.pop(0))]
    return new / (runs * batches * groups)


def keygen(n, t, m, h, levels, keyless=False):
    parties = n + m if keyless else n
    links = (parties - 1) * (2 * KEM + MAC) + KEM
    dealt = (3124 * (not keyless) + 16) * (m - h - 1) * (1 + levels) * V
    key = engine(m, h, 1, 5632 + 256 + 16, 5632 + 256, 5632, 11520)
    opened = (16 + 16 * (1 + levels) + 256 + K) * V + 4 * (m - 1) * MAC
    products = engine(m, h, 1, 0, 0, 2816 * n, 11 * 2816 * n)
    handed = (n - t + 1) * (L + 2816 * n) * V + n * MAC if keyless else 0
    return links + dealt + key + opened + products + handed, links, handed


store = lambda n, levels: (L + 2816 * n + 3124 + 3124 * n * levels) * V + MAC * n  # secret values alone
slots = lambda m, h: min((m - 1) // 2 + 1 - h, h + 1)
levels = lambda m, h, k: m - 2 * h - 2 * k + 2  # how many levels the bounds allow
near = lambda a, b, e: abs(a / b - 1) < e
kb = lambda x: f"{x / 1e3:,.0f}"

check("136,408 and 120,484 shows on 98,416 fresh values",
      [sum(program("short", k)[1:3]) for k in (2, 1)] == [136408, 120484] and program("short", 2)[0] == 98416,
      sum(program("short", 2, True)[1:3]) == 136408)
# (M, h, k, T, groups): bytes before the message for one batch, in benchmarks/rows/gyre-helped.jsonl (offline bytes of all signatures, over the batches)
RAN = {(5, 2, 1, 3, 32): 15114120, (13, 6, 1, 7, 32): 19281198, (25, 8, 5, 9, 7): 5254156, (25, 12, 1, 13, 32): 20732712,
       (25, 8, 5, 17, 7): 5256118, (100, 33, 17, 34, 2): 1619225}
check("six batches of the code within 0.1%", all(near(batch("short", *c)[0], b, 0.001) for c, b in RAN.items()),
      all(near(batch("short", *c, covers=False)[0], b, 0.001) for c, b in RAN.items()))
KEYS = {(5, 3, 5, 2): 172457, (13, 7, 13, 6): 420507, (25, 9, 25, 8): 857812, (25, 13, 25, 12): 776654, (100, 34, 100, 33): 3282360}
check("six key generations of the code, at one level, within 1%",
      all(near(keygen(*c, 1)[0], b, 0.01) for c, b in KEYS.items()) and near(keygen(25, 17, 25, 8, 1, True)[0], 2509844, 0.01),
      near(keygen(25, 9, 25, 8, 2)[0], 857812, 0.01))
check("on one slot the share of new nonces meets its limit", near(fresh_share(1, 400, runs=20), SPENT, 0.02), near(fresh_share(22, 20), SPENT, 0.02))
print(f"passes: low part {LOW['short']:.3f}, attempt {HIGH * LOW['short']:.3f}; band {LOW['band']:.3f}, {HIGH * LOW['band']:.3f};"
      f" void {1 - live(98416):.4f}; new nonces under reuse {SPENT:.3f}")

CELLS = [(7, 13), (13, 25), (9, 25), (34, 100), (43, 128)]
print("\nkB for a signature, helper and signer in one party, f = T - 1:", "; ".join(f"{t} of {n}" for t, n in CELLS))
print("slots:", "; ".join(str(slots(n, t - 1)) for t, n in CELLS))
for name, form, kw in (("short masks", "short", {}), ("with reuse", "short", {"share": SPENT}), ("band opening", "band", {}),
                       ("short masks, three at once", "short", {"at_once": 3})):
    rows = [signature(form, n, t - 1, slots(n, t - 1), t, **kw) for t, n in CELLS]
    print(f"{name}:", "; ".join(kb(a + b) for a, b, _ in rows), "| from the signer:", "; ".join(kb(b) for _, b, _ in rows), f"| rounds {rows[0][2]:.1f}")
for batches, ahead in ((20, 0), (20, 1), (100, 1)):
    over = []
    for t, n in CELLS:
        k = slots(n, t - 1)
        limit, early = (sum(signature("short", n, t - 1, k, t, s)[:2]) for s in (SPENT, fresh_share(k, batches, ahead)))
        over.append(f"{100 * (early / limit - 1):.1f}%")
    print(f"reuse over the first {batches} batches, {ahead} made ahead, above the limit:", "; ".join(over))
print("short masks at 2 of 3 and 3 of 5:", "; ".join(kb(sum(signature("short", n, t - 1, 1, t)[:2])) for t, n in ((2, 3), (3, 5))))
alone = []
for t, n in CELLS[2:]:
    k = slots(n, t - 1)
    groups = ceil(32 / k)
    sent, alive = batch("short", n, t - 1, k, t, groups)
    group = (sent + (groups - 1) * (MAC * t + 64)) / groups  # each group has a hand-off of its own
    alone.append(kb(group / (1 - (1 - HIGH * LOW["short"] * alive) ** k) + signature("short", n, t - 1, k, t)[1]))
print("a new signer set for each signature, last three cells:", "; ".join(alone))

print("\nKey-less helpers for 17 of 25, kB: helper, signer")
for m, h in ((13, 4), (25, 8), (49, 16), (100, 33)):
    a, b, _ = signature("short", m, h, slots(m, h), 17)
    print(f"{m} helpers, {h} corrupt, {slots(m, h)} slots: {kb(a)}, {kb(b)}")

both = [(7, 10, 3), (17, 25, 8), (67, 100, 33), (86, 128, 42)]
print("each party a helper and a holder, under two keys:",
      "; ".join(f"{t} of {n} beside {h} corrupt {kb(sum(signature('short', n, h, slots(n, h), t)[:2]))}" for t, n, h in both))

print("\nKeys, kB")
for t, n in ((9, 25), (43, 128)):
    for count in range(1, levels(n, t - 1, slots(n, t - 1)) + 1):
        all_, links, _ = keygen(n, t, n, t - 1, count)
        print(f"{t} of {n}, levels {count}: secret values stored {kb(store(n, count))}, key generation {kb(all_)}, of which links {kb(links)}")
print("one key for all signers, one level: shares and level stored", kb((L + 2816 + 2 * 3124) * V))
for t, n, m, h in ((17, 25, 25, 8), (86, 128, 128, 42)):
    all_, _, handed = keygen(n, t, m, h, 1, True)
    print(f"key-less helpers, {t} of {n}: handing the shares on {kb(handed)}, all of key generation {kb(all_)}")
