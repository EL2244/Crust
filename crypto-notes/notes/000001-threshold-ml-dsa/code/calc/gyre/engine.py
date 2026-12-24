"""Bytes and rounds of Gyre's engine with no fault, from the message sizes of specs/gyre.md, part B.

Run: python3 engine.py
A value of F_q takes 23 bits. Bytes are those that one member sends to the coordinator. As in the code, the ciphertext of a link
is sent in each batch. Key generation and resharing start with three rounds that make a record: bytes for its label, identity
keys and signed link keys. Where N > T + f, a resharing after key generation gives the other parties their shares.
A batch for signing holds 16 attempts. As in the benchmark, a message that outlasts its batch finds a spare batch ready, which
adds an echo and no wait. The last lines give the chance that a signature outlasts the spare batch too, where messages leave
time to prepare one.
"""
from math import ceil, comb, log2

Q = 8380417
V = 23 / 8            # bytes of one value
E = 16                # degree of the field K
EK = CT = 1568        # ML-KEM-1024
SIG = 4627            # ML-DSA-87 identity signature
TAG = 32
RECORD = 32 + (2592 + 33) + (EK + SIG)    # bytes for the label; identity key, label and point; signed link key
SETTINGS = {          # name: (values and products an attempt, plain openings, acceptance, online openings always, on a pass)
    "short masks": (137077, 1536, 0.1853, [308, 2816], 640),
    "band": (155759, 1536, 0.1928, [308, 2816, 85], 1280),
}


def folds(claims):
    levels = 0
    while claims > 1:
        claims = ceil(claims / 16)
        levels += 1
    return levels


def batch(m, f, values, claims, product_rounds, opened, row=None):
    """Bytes and rounds of one batch up to the lock, for m members and row values from each row of dealings."""
    levels = folds(claims) if claims else 0
    check = (30 * levels + 2) if claims else 0            # values of K opened through the coordinator
    fresh = values + (2944 if claims else 0)                                   # the check's masks
    rows = ceil(fresh / (row or m - f)) + E
    sent = 64 + EK + SIG                                    # hello: nonce and spare key
    sent += (m - 1) * (CT + 32 + 64 + 64) + (m - f - 2) * rows * V + (f + 1) * E * V + SIG
    sent += (opened + E * check) * V * (2 * f + 1) / m      # parts, with rotating groups
    sent += (m - 1) * TAG                                   # echo of the transcript
    if claims:
        sent += 3 * E * V + (m - 1) * TAG                   # the three ends
    rounds = 2 + product_rounds + (levels + 1 if claims else 0) + 1 + (1 if claims else 0)
    return sent, rounds, rows


def opening(m, n):
    return n * V + (m - 1) * TAG


B = 16
print("T of N, f: members; soundness of a hash query")
for t, n, f in [(3, 4, 1), (3, 5, 1), (7, 10, 3), (17, 25, 8), (67, 100, 33), (86, 128, 42)]:
    m = min(n, t + f)
    rows = batch(m, f, B * 137077, B * 138613, 10, B * 138613, t - f)[2] - E    # the most rows: a list of T members
    eps = log2(comb(t + f, f + 2) * rows + 16**6) - E * log2(Q)
    print(f"{t} of {n}, f = {f}: {m} members; 2^{eps:.1f}")
    for name, (vals, plain, p, always, last) in SETTINGS.items():
        sent, rounds, _ = batch(m, f, B * vals, B * (vals + plain), 10, B * (vals + plain))
        for w in (1, 4):
            sets = 1 / (1 - (1 - p) ** w)
            echoes = 1 + (sets - 1) * w / B     # a message that outlasts its batch is echoed again
            off = sent / B * w * sets
            on = echoes * (m - 1) * TAG + sets * sum(opening(m, w * x) for x in always) + last * V
            print(f"  {name}, {w} at once: {sent / B / 1e6:.2f} MB an attempt; a signature {(off + on) / 1e6:.2f} MB, "
                  f"{on / 1e3:.0f} kB online; rounds {rounds} offline, {echoes + len(always) * sets + 1:.1f} online")
    key, turns, _ = batch(m, f, 11544, 11544, 2, 11544, t - f)
    key += (m - 1) * TAG + opening(m, 16) + opening(m, 1536) + SIG + RECORD
    sent, rounds, _ = batch(m, f, f * 1280, 0, 0, 0, t - f)
    sent += (m - 1) * TAG + n * (CT + 64 + 1280 * V) + 2 * SIG + RECORD     # gifts; record and acknowledgement as a newcomer
    more = f"; with the resharing to all {n}: {(key + sent) / 1e3:.0f} kB, {turns + 7 + rounds + 6} rounds" if m < n else ""
    print(f"  key generation: {key / 1e3:.0f} kB, {turns + 7} rounds{more}")
    print(f"  resharing to the same size: {sent / 1e3:.0f} kB, {rounds + 6} rounds")

print("With f members left out, short masks, one at once")
vals, plain, p, always, last = SETTINGS["short masks"]
for m, f in [(3, 1), (17, 8)]:
    sent = batch(m, f, B * vals, B * (vals + plain), 10, B * (vals + plain))[0] / B
    on = (1 + (1 / p - 1) / B) * (m - 1) * TAG + sum(opening(m, x) for x in always) / p + last * V
    print(f"  {m} members, f = {f}: {sent / 1e3:.0f} kB an attempt; a signature {(sent / p + on) / 1e6:.2f} MB")

print("Chance that a signature outlasts the open batch; also a spare one")
for name, (vals, plain, p, always, last) in SETTINGS.items():
    for w in (1, 4):
        miss = (1 - p) ** w
        first = sum(miss ** left for left in range(1, B // w + 1)) / (B // w)    # the sets that are left are uniform
        print(f"  {name}, {w} at once: {first:.2%}; {first * (1 - p) ** B:.3%}")
