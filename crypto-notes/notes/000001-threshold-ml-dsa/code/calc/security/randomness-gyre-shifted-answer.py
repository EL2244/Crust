"""Gyre on a log under copies: an answer that is read for another twin's ask shows a dealer's hidden key.

Run: python3 randomness-gyre-shifted-answer.py
The parser follows A4, A5 and A12 of specs/gyre-async-bytes.md less the count before each leaf. The control sends the same answers with the counts and tests them.
Signatures, digests and slices are random bytes of the right form. The set Z is the attacker's choice, which marks allow (D3 of specs/gyre-async.md).
Both asks begin with one common member. The twin forwards that member's valid leaf exactly if it takes the answer, which is the bit that the attacker sees.
Each byte of the key value takes a copy of the dealer, and each answer a process of its own at the asker. The play ends at the key's value at 0.
"""
from collections import Counter
from itertools import product
from math import ceil, gcd

import numpy as np

Q, SIG = 8380417, 4627
STEPS = (86088, 11295, 2830, 15360, 9216, 3072, 3072, 3072, 1536, 1536)
lg = lambda x: (x - 1).bit_length()
size = lambda count: (23 * count + 7) // 8
rng = np.random.default_rng(7)


def width(t, f, m, e, attempts):
    """Values in the slice of a full item in dealing 1 of a signing session (A7)."""
    need = lambda k: 137077 * k + sum(f * e + m * (2 * lg(x * k) + 4) * e for x in STEPS)
    rows = max(ceil(need(attempts) / (m - f)), ceil(need(1) / (t - f)))
    return e + ceil((rows + 30 * e) / (f + 1)) + ceil(4864 / (f + 1))


def pack(values):
    return sum(int(v) << (23 * i) for i, v in enumerate(values)).to_bytes(size(len(values)), "little")


def packed(body, at, count):
    bits = np.unpackbits(np.frombuffer(bytes(body[at:at + size(count)]), dtype=np.uint8), bitorder="little")
    return len(bits) == 8 * size(count) and not bits[23 * count:].any() and (
        count == 0 or (bits[:23 * count].reshape(count, 23) @ (1 << np.arange(23))).max() < Q)


def refused(body, kinds, counts=False):
    """None if the answer parses for an ask with these slice widths, and else the item and the test that refuse it."""
    at = 0
    for item, w in enumerate(kinds, 1):
        flag = body[at] if at < len(body) else 9
        at += 1
        if flag == 1:
            if counts and int.from_bytes(body[at:at + 4], "little") != w:
                return item, "count"
            at += 4 * counts
            for count, skip in ((E, 0), (w, 64 * (G + 1)), ((F + 1) * E * (w > 0), 64 * G * (w > 0))):
                if not packed(body, at, count):
                    return item, "vector"
                at += size(count) + skip
        elif flag == 0 and at + 100 <= len(body):
            if not (1 <= body[at + 64] <= 3 and 1 <= body[at + 65] <= N and 1 <= body[at + 98] + 256 * body[at + 99] <= 4 * N):
                return item, "range"
            at += 100
            for _ in range(M):
                if at >= len(body) or body[at] > 1 or body[at] == 1 and (at + 65 >= len(body) or body[at + 65] > 2):
                    return item, "option"
                at += 1 + 65 * body[at]
            at += SIG
        else:
            return item, "flag"
    return None if at == len(body) else (len(kinds), "length")


reads = lambda body, kinds: refused(body, kinds) is None
counted = lambda leaf, w: leaf[:1] + w.to_bytes(4, "little") + leaf[1:]


N, T, F, E = 100, 67, 33, 16
M = next(m for m in range(N, T, -1) if width(T, F, m, E, 30) % 8 in (1, 2) and gcd(size(width(T, F, m, E, 30)) + 46 + 512 + 1564 + 448 - 100 - m - SIG, 13) == 1)
G, W = lg(M), width(T, F, M, E, 30)
KEY, FILL = size(E), W % 8
EMPTY, FULL, BARE = 1 + KEY + 64 * (G + 1), 1 + KEY + size(W) + 64 * (G + 1) + size((F + 1) * E) + 64 * G, 101 + M + SIG
SID, HEADER = rng.bytes(64), rng.bytes(64)
print("%d of %d, f = %d, %d members listed: a full slice has %d values and %d fill bits; an ask names up to %d members" % (T, N, F, M, W, FILL, M - T))


DEALER = 50
others = [p for p in range(1, M + 1) if p != DEALER]
LEAD, TARGET = others[0], others[48]
firsts, below, above = others[1:10:3], others[10:23], others[49:83:2]  # corrupt members; the first three lie in Z
corrupt = firsts + below + above
Z = set(firsts + [TARGET] + [p for p in others[4::3] if p not in firsts and p != TARGET][:F - 4])
SHORT = next(p for p in others[DEALER - 1:] + others if p not in Z)
life = {p: rng.bytes(32) for p in corrupt}
assert len(corrupt) == len(Z) == F and LEAD not in Z and LEAD != SHORT


def signature():
    """Bytes in the form of an ML-DSA-87 signature."""
    v = (1 << 19) - rng.integers(-(1 << 19) + 121, (1 << 19) - 120, 7 * 256)
    z = np.packbits((v[:, None] >> np.arange(20) & 1).astype(np.uint8).reshape(-1), bitorder="little").tobytes()
    hints, counts = [], []
    for k in rng.multinomial(int(rng.integers(45, 70)), [1 / 8] * 8):
        hints += sorted(rng.choice(256, k, replace=False).tolist())
        counts.append(len(hints))
    return rng.bytes(64) + z + bytes(hints + [0] * (75 - len(hints)) + counts)


def statement(position, named, skip):
    """A corrupt member's statement with its flag: a good at the dealer's place, and zero digests at named - 1 places from skip on."""
    pick = [x for x in range(skip, M) if x != DEALER - 1][:named - 1]
    lines = b"".join(b"\x01" + HEADER + b"\x01" if x == DEALER - 1 else b"\x01" + bytes(65) if x in pick else b"\x00" for x in range(M))
    return bytearray(b"\x00" + SID + bytes([1, position]) + life[position] + b"\x01\x00" + lines + bytes(SIG))


def intact(body, positions):
    """Each statement keeps its sid, number, position, life, count and good."""
    at, rest = 0, list(positions)
    while at < len(body):
        if body[at] == 1:
            at += EMPTY
            continue
        p = rest.pop(0)
        if body[at + 1:at + 101] != SID + bytes([1, p]) + life[p] + b"\x01\x00":
            return False
        at += 101
        for x in range(M):
            if x == DEALER - 1 and body[at:at + 66] != b"\x01" + HEADER + b"\x01":
                return False
            at += 1 + 65 * body[at]
        at += SIG
    return True


def fits(kinds, h):
    """Whether rising positions after the common member have these kinds under Z, the last of any kind."""
    p = LEAD
    for n, w in enumerate(kinds):
        p = next((x for x in others if x > p and x != h and (n == len(kinds) - 1 or (x not in Z and x != SHORT if w else x in Z))), None)
        if p is None:
            return False
    return True


def spread(count, slots, cap):
    """count empty leaves over these slots, at most cap in each."""
    out = [min(cap, max(0, count - cap * k)) for k in range(slots)]
    return out if sum(out) == count else None


def build(j):
    """The answer for the true ask after its lead, and the widths of the twin's ask. 13 full leaves and a false statement are read across
    14 statements and two empty leaves, and the slice of full leaf number u ends on byte j of the key value in the second of these."""
    blank = b"\x01" + bytes(EMPTY - 1)
    for cap, low, u, before, after in product(range(1, 5), range(180, 2000, 65), range(2, 14), range(5), range(5)):
        steps = (spread(before, u - 1, cap) or [99]) + (spread(after, 14 - u, cap) or [99])
        at, named = -EMPTY, []
        for t in range(1, min(14, len(steps) + 1)):
            gap = at + KEY + size(W) - 1 - j - BARE
            named.append((gap // 65 if gap % 65 == 0 else -1) if t == u else (at + FULL - BARE - low) // 65)
            at += FULL - BARE - 65 * named[-1] - EMPTY * (t == u) + steps[t - 1] * EMPTY
        if len(steps) != 13 or at % 65 or not 130 <= at <= 65 * 65 or not all(2 <= n <= M for n in named):
            continue
        positions, kinds = below[:u] + above[:14 - u], [w for k in steps for w in [W] + [0] * k] + [0]
        for skip, more, last in product(range(3), (1, 0), range(3)):
            parts = [bytearray(blank)] + [statement(p, n, skip if n + skip < M else 0) for p, n in zip(positions, named)]
            parts.insert(u + 1, bytearray(blank))
            parts.append(statement(positions[-1], at // 65 + more, last))
            whole, x, fields = bytearray().join(parts), 0, []
            for w in kinds[:-1]:
                whole[x] = 1
                fields += [(x + 1, E)] + ([(x + 1 + KEY, w), (x + 1 + KEY + size(W) + 64 * (G + 1), (F + 1) * E)] if w else [])
                x += FULL if w else EMPTY
            for k in (65, 66, 99):
                whole[x + k] = 1
            yield whole, kinds, [len(p) for p in parts], sum(len(p) for p in parts[:u + 1]) + 1, fields, positions


def prepare(j):
    """Once for each byte, the attacker redraws its own signatures until the answer would parse with zeros in the two leaves."""
    for whole, kinds, lengths, key_at, fields, positions in build(j):
        own = [0] * len(lengths)
        if reads(whole, own) and reads(whole, kinds) and intact(whole, positions):
            for a in (int(b) - SIG for b, n in zip(np.cumsum(lengths), lengths) if n > SIG):
                near = [(x, c) for x, c in fields if x < a + SIG and a < x + size(c)]
                while True:
                    whole[a:a + SIG] = signature()
                    if all(packed(whole, x, c) for x, c in near):
                        break
            if reads(whole, kinds):
                return whole, kinds, own, key_at
    return None


plans = {j: p for j in range(KEY) if (p := prepare(j))}
askers = [p for p in others if p not in corrupt and p not in (LEAD, TARGET)]
print("bytes of the key value on which a slice can end: %d of %d; largest ask: %d members; asks that fit one Z: %d of %d"
      % (len(plans), KEY, 1 + max(len(p[1]) for p in plans.values()), sum(fits(p[1], h) for p in plans.values() for h in askers), len(plans) * len(askers)))
secret, known = rng.integers(0, Q, E), {c: rng.integers(0, Q, E) for c in corrupt}
draw = lambda count: pack(rng.integers(0, Q, count))
hashes = {p: rng.bytes(64) for p in [LEAD, TARGET] + firsts}  # one key hash for each member (D2)
path = lambda p: rng.bytes(64 * G) + hashes[p]
left = [np.arange(Q, dtype=np.int64) for _ in range(E)]
answers = faults = 0
under_rule = {"own": Counter(), "twin": Counter()}
for place, h in enumerate(askers, 1):
    coef = lambda a: int(np.prod([(h - b) * pow(a - b, -1, Q) % Q for b in [0] + corrupt if b != a], dtype=object) % Q)
    lam, off = coef(0), [sum(coef(c) * int(known[c][k]) for c in corrupt) % Q for k in range(E)]
    lead = b"\x01" + draw(E) + draw(W) + path(LEAD) + draw((F + 1) * E) + rng.bytes(64 * G)
    starts = [b"\x01" + draw(E) + path(p) for p in firsts]
    target = b"\x01" + pack([(lam * int(secret[k]) + off[k]) % Q for k in range(E)]) + path(TARGET)
    for j, (whole, kinds, own, key_at) in plans.items():
        whole = bytearray(whole)
        whole[key_at + KEY + 64 * G:key_at + EMPTY - 1] = hashes[TARGET]  # the key hash, which each leaf of the target ends in
        start = next((x for x in starts if reads(x + whole[EMPTY:], kinds)), None)  # leaves of corrupt members, which the attacker knows
        if start is None or not fits(kinds, h):
            continue
        whole[:EMPTY], whole[key_at - 1:key_at + EMPTY - 1] = start, target
        answers, faults = answers + 1, faults + (not reads(lead + whole, [W] + own))
        body = counted(lead, W) + counted(start, 0) + whole[EMPTY:key_at - 1] + counted(target, 0) + whole[key_at + EMPTY - 1:]
        under_rule["own"][refused(body, [W] + own, True)] += 1
        under_rule["twin"][refused(body, [W] + kinds, True)] += 1
        if reads(lead + whole, [W] + kinds):  # the answer was taken, so the top bits of byte j are 0
            for bit in range(8 * j + 8 - FILL, 8 * j + 8):
                k = bit // 23
                left[k] = left[k][((lam * left[k] + off[k]) % Q >> (bit % 23)) & 1 == 0]
    done = all(len(x) == 1 for x in left)
    if place % 10 == 0 or done:
        print("  after %d askers and %d answers: %.0f bits of the key's value at 0 are left" % (place, answers, sum(np.log2(len(x)) for x in left)))
    if done:
        break
print("the true value is among those left:", all(s in x for x, s in zip(left, secret)), "; it is the only one:", done)
print("each answer read for its own ask: refused in %d of %d with no counts, and in %d with counts" % (faults, answers, answers - under_rule["own"][None]))
print("control, the same answers with counts, read for the twin's ask: taken in %d of %d; refused on the count of item 2, which is public, in %d"
      % (under_rule["twin"][None], answers, under_rule["twin"][2, "count"]))
assert done and not faults and under_rule["own"][None] == under_rule["twin"][2, "count"] == answers
