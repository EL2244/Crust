"""Pass rates, bytes and rounds of one signature of Nunatak (proofs/nunatak-rate.md), and the degrees of the check and the
blocks under one-time MACs of a batch (proofs/nunatak.md, sections 2.2 and 2.6).

The lengths of messages are those of specs/nunatak.md, sections 4 to 6, from _nunatak_bytes.py. The schedule in three messages
takes the fields of proofs/nunatak.md, section 1.2 and Table B, in the same frames.

Run: python3 nunatak_costs.py
"""
import random
from math import comb, log2

from _nunatak_bytes import FRAME, ITEM, L65, START, bodies, plan, signing, values

Q, G, GAMMA2, BETA = 8380417, 523776, 261888, 196
LOW, NONCE = 512 + 16 * BETA, 128 + 8 * BETA        # margins of (T1) and (T3): 3648 and 1696


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text)


# Rates on a uniform view.

def p_window(spread):
    """All 1536 intervals [lo, lo + spread] lie in the window. One top value in q names a single point."""
    return ((1 - 1 / Q) * (Q - 2 * LOW - spread) / Q + (Q - 2 * LOW) / Q ** 2) ** 1536


def hint_share(e, w1, spread):
    """Share of lo in the window for which Window counts a hint, by the two inequalities of section 6."""
    first, last = LOW, Q - LOW - spread - 1
    up = 16 * (GAMMA2 - e + 1) - (spread + w1 - 8 * G + 432)        # least lo with the first inequality
    down = 429 - 16 * (e + GAMMA2) - w1 + 8 * G                     # greatest lo with the second
    return (max(0, last - max(up, first) + 1) + max(0, min(down, last) - first + 1)) / (last - first + 1)


def counted(lo, e, w1, spread):
    return (lo + spread + w1 - 8 * G + 432) // 16 + e > GAMMA2 or -((429 - (lo + w1 - 8 * G)) // 16) + e <= -GAMMA2


def at_most_55(shares):
    row = [1.0] + [0.0] * 55
    for s in shares:
        for k in range(55, 0, -1):
            row[k] = row[k] * (1 - s) + row[k - 1] * s
        row[0] *= 1 - s
    return sum(row)


def hints(keys, each, rng):
    """Chance of at most 55 hints inside the window, exact for each draw of (t0, c, w1), for spreads 127 and 0.
    Gives the mean, its standard error over keys, and the least and greatest mean of one key."""
    out = {127: [], 0: []}
    for _ in range(keys):
        t0 = [[(rng.randrange(Q) + 4095) % 8192 - 4095 for _ in range(256)] for _ in range(6)]
        sums = {127: 0.0, 0: 0.0}
        for _ in range(each):
            places = [(k, rng.choice((1, -1))) for k in rng.sample(range(256), 49)]
            e = []
            for t in t0:
                ext = [-x for x in t] + t
                e += [sum(s * ext[256 + i - k] for k, s in places) for i in range(256)]
            w1 = [rng.randrange(16) for _ in e]
            for spread in sums:
                sums[spread] += at_most_55([hint_share(a, b, spread) for a, b in zip(e, w1)]) / each
        for spread in out:
            out[spread].append(sums[spread])
    return {s: (sum(v) / keys, (sum((x - sum(v) / keys) ** 2 for x in v) / keys ** 2) ** 0.5, min(v), max(v)) for s, v in out.items()}


# A batch, sections 4 and 5.

def batch(fresh, attempts):
    """Bytes that D, E1 (own messages), E2 send, the part that E1 relays, and round trips; one attempt on each nonce."""
    sent = plan(L65, fresh, attempts - fresh, attempts)
    return tuple(sent[k] for k in ("dealer", "first", "second", "relayed", "rounds"))


def lanes(fresh, attempts):
    """Slots of one lane in the dealer's proof and in a signer's."""
    return plan(L65, fresh, 0, attempts)["slots"]


def exchange(fresh, attempts):
    """The number of bodies of E1 and of E2, and their bytes."""
    sent = plan(L65, fresh, 0, attempts)
    return sent["bodies"], sent["exchange"]


def ahead(size, spent):
    """Mean bytes for one attempt over many batches, where each attempt spends its nonce with chance spent."""
    mean = [0.0] * 4
    for fresh in range(size + 1):
        weight = comb(size, fresh) * spent ** fresh * (1 - spent) ** (size - fresh)
        mean = [m + weight * x / size for m, x in zip(mean, batch(fresh, size))]
    return mean


# Signing, section 6: the bytes of each item with its head.

ITEMS = {k: (START if k == "start" else ITEM) + v for k, v in signing(L65).items()}


def five(w, p1, p2, size, reuse=True):
    sets = 1 / (1 - (1 - p1 * p2) ** w)
    attempts, rounds = w * sets, sets * (2 - (1 - p1) ** w)
    opened = attempts * p1
    skipped = sets * sum(p1 * (1 - (1 - p1 * p2) ** i) for i in range(w))
    e1 = FRAME * rounds + attempts * ITEMS["start"] + opened * ITEMS["open"] + (attempts - opened) * ITEMS["close"]
    e2 = FRAME * rounds + attempts * ITEMS["answer"] + ITEMS["release"] + (opened - 1 - skipped) * ITEMS["reject"] + skipped * ITEMS["skip"]
    return attempts, opened if reuse else attempts, rounds, e1, e2, ahead(size, p1 if reuse else 1.0)


def three(w, p, size):
    sets = 1 / (1 - (1 - p) ** w)
    attempts = w * sets
    before = sum(i * p * (1 - p) ** i for i in range(w)) / (1 - (1 - p) ** w)      # rejects ahead of the release
    e1 = FRAME * (sets + 1) + attempts * ITEMS["start"] + ((sets - 1) * w + before) * ITEMS["reject"] + ITEMS["release3"]
    e2 = FRAME * sets + attempts * ITEMS["answer3"]
    return attempts, attempts, sets + 0.5, e1, e2, ahead(size, 1.0)


def row(name, r):
    attempts, nonces, rounds, e1, e2, (d, a1, a2, relay) = r
    sent = (attempts * d, attempts * a1 + e1, attempts * a2 + e2)
    print("%-30s %5.2f %5.2f %5.2f | %6.1f %6.1f %6.1f | %6.1f %6.1f | %6.1f | %5.1f %5.1f" % (
        name, attempts, nonces, rounds, *[x / 1e3 for x in sent], sum(sent) / 1e3, max(sent) / 1e3,
        (sent[1] + attempts * relay) / 1e3, e1 / 1e3, e2 / 1e3))
    return sent


rng = random.Random(1)
check("hint_share agrees with the two inequalities at their ends", all(
    abs(hint_share(e, w1, s) * (Q - 2 * LOW - s) - sum(counted(lo, e, w1, s) for lo in list(range(LOW, LOW + 90000)) + list(range(Q - LOW - s - 90000, Q - LOW - s)))) < 1e-6
    for e, w1, s in ((5000, 3, 127), (-5000, 15, 127), (150, 0, 0), (-4321, 7, 0), (0, 9, 127))))
check("Table C2 comes back: 217 and 245 values", (sum(values(444416)), sum(values(751616))) == (217, 245))
check("bodies: 22 and 21 with a nonce side, 14 and 13 without; 23 round trips", (bodies(31), bodies(15), batch(16, 16)[4]) == ([22, 21], [14, 13], 23))
share = hints(60, 10, rng)
p1, whole, p2 = p_window(127) * share[127][0], p_window(0) * share[0][0], (1 - 2 * NONCE / Q) ** 1280
print("window on 16 bits %.4f, on all bits %.4f; at most 55 hints %.4f, %.4f (standard error %.4f); (T3) %.4f" % (
    p_window(127), p_window(0), share[127][0], share[0][0], share[127][1], p2))
print("means of single keys, on 10 challenges each, lie between %.4f and %.4f" % share[127][2:])
print("an attempt opens with %.4f and signs with %.4f; in three messages it signs with %.4f" % (p1, p1 * p2, whole * p2))
print("\n%-30s attempts, nonces, rounds | kB from D, E1, E2 | all, busiest | E1 with the relay | after the message E1, E2" % "schedule")
for size in (32, 16):
    print("batches of %d" % size)
    for w in (1, 4, 6, 12):
        row("  five steps, %d at once" % w, five(w, p1, p2, size))
    row("  no nonce named again, 1", five(1, p1, p2, size, reuse=False))
    row("  three messages, 6 at once", three(6, whole * p2, size))
mean = 32 * p1
chords = [[((b - mean) * batch(a, 32)[k] + (mean - a) * batch(b, 32)[k]) / (b - a) / 32 for a in range(int(mean) + 1) for b in range(int(mean) + 1, 33)] for k in range(3)]
print("over all distributions of new nonces with this mean, a party's bytes at six at once vary by at most %.2f kB" % max(
    five(6, p1, p2, 32)[0] * (max(c) - min(c)) / 1e3 for c in chords))


def bench(runs, rng, size=16, stock=28, count=150):
    """The policy of code/nunatak/benches/rows.rs, one attempt at a time, on coins: bytes ahead and attempts for a signature."""
    total, used, table = [0] * 4, 0, [batch(f, size) for f in range(size + 1)]
    for _ in range(runs):
        ready = free = 0
        for i in range(count):
            need, signed = stock if i else 1, False
            while not signed:
                while ready < need:
                    old = min(free, size)
                    total = [t + x for t, x in zip(total, table[size - old])]
                    ready, free = ready + size, free - old
                need, ready, used = 1, ready - 1, used + 1
                if rng.random() < p1:
                    signed = rng.random() < p2
                else:
                    free += 1
    return [t / used for t in total]


d, a1, a2, relay = bench(400, rng)
one = five(1, p1, p2, 16)
model = [6.50 * x / 1e3 for x in (d, a1 + one[3] / one[0], a2 + one[4] / one[0], relay)]
print("\nruns of 150 signatures on batches of 16 and a stock of 28, at 6.50 attempts: D %.1f, E1 %.1f, E2 %.1f, relayed %.1f kB" % tuple(model))
check("within 1% of the rows from the runs (61.3, 47.1, 59.1, 57.6 kB)", all(abs(m / x - 1) < 0.01 for m, x in zip(model, (61.3, 47.1, 59.1, 57.6))))
d, a1, a2, relay, _ = batch(16, 16)
print("a first batch of 16 new nonces: D %.1f, E1 %.1f (%.1f with the relay), E2 %.1f kB; it signs with %.3f" % (
    d / 1e3, a1 / 1e3, (a1 + relay) / 1e3, a2 / 1e3, 1 - (1 - p1 * p2) ** 16))


# The check and one-time MACs, for batches of up to 'most' new nonces and attempts.

def degrees(most):
    """Over all batches: the largest sum of the degrees of a signer's proof and of the dealer's, and the dealer's largest degree."""
    levels = [[[30] + values(s)[1:] for s in lanes(f, a)] for a in range(1, most + 1) for f in range(a + 1)]
    return max(sum(s) for _, s in levels), max(sum(d) for d, _ in levels), max(max(d) for d, _ in levels)


def blocks(most, bits):
    """Blocks under the one-time MACs of Table C in proofs/nunatak.md, for the largest honest batch, at the bytes of fields of 256
    bits, which bound those of smaller fields. A closing MAC reads its body again, at most a coin and the last level. Each MAC takes
    two more blocks, for the last part of its string and for the length. A refusal ends the batch, so a signer tests one false
    string, a part of the dealer or a body that holds at most all halves of the batch, and this sum bounds the two together."""
    sent, size = exchange(most, most)
    closing = 2 * (5 + 64 + 32 * values(lanes(most, most)[1])[-1])
    return (batch(most, most)[0] + sum(size) + closing) * 8 // bits + 2 * (2 + sum(sent) + 2)


def term(most, bits, mac):
    """log2 of epsilon of Lemma 6, 8 / 2^bits and the forgeries of one-time MACs. Theorem 2 also charges a batch the generator's
    advantage and (l + 1) epsilon_r for the dealer's proof, which are left out here."""
    return log2(1 + degrees(most)[0] + 8 + mac * blocks(most, bits)) - bits


print("\nover all batches of up to 64 new nonces and 64 attempts, the degrees of a signer's proof sum to at most %d, those of the dealer's to at most %d, and each of these is at most %d" % degrees(64))
sizes = batch(64, 64)[0], sum(exchange(64, 64)[1])
print("the largest batch: the dealer's message has %d bytes and the bodies of the signers %d, or 2^%.2f and 2^%.2f blocks of 256 bits" % (*sizes, *[log2(x / 32) for x in sizes]))
for bits in (256, 192):
    print("one-time MACs at %d bits: at most 2^%.2f blocks, so the term of a batch, apart from the generator's and from epsilon_r, grows from 2^%.2f to 2^%.2f" % (bits, log2(blocks(64, bits)), term(64, bits, 0), term(64, bits, 1)))
check("these terms lie under 2^(8 - bits) and 2^(16 - bits), and a degree plus one under 2^6", all(
    term(64, b, 0) < 8 - b and term(64, b, 1) < 16 - b for b in (256, 192)) and degrees(64)[2] + 1 < 64)
check("control: batches of 128 miss all three bounds", term(128, 256, 0) > -248 and term(128, 256, 1) > -240 and degrees(128)[2] + 1 >= 64)
