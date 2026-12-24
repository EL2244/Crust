"""Numbers for proofs/atlas-estimates.md, on testing pieces first: two forms among three parties with one corrupt, counted message by message.

Run: python3 mixed-three.py   (about a minute)

A dealer D and signers E1, E2 round w on Nunatak's adder. Its batch, check, tags, MACs and frames have the lengths of specs/nunatak.md
(variants/_nunatak_bytes.py), in batches of 32 attempts on direct links, with a first digit of two or three places (proofs/nunatak.md, section 2.3).
The hash is programmed. The rates of the filter and of the local tests on z come from mixed-keys.out. Each piece of w takes noise of deviation 1,183.

The window form. Three pieces lie on pair seeds, s2 is uniform in each, and the masks on w1 come from seeds of 48 bytes. D tags each seed, the low
part of each piece and the rotations of s2. (1) E1 sends its seed. (2) If the challenge passes the filter and both its tests pass, E2 sends its seed
and the top 16 bits of its low part, and else a refusal. (3) If its third test passes and the window holds for all missing bits, E1 sends its low part,
and else a close. (4) E2 sends its response in 20 bits and the seed of its noise. The window gives up 16 x 196 and one step of the adder at each end.

The coarse form has no written protocol, and these are the messages that we price. All three are online. One stock part of the key lies at D and
one at both signers. The two indices add on b places under the top four, with the cut centred. D deals all bits of its index and commits to the seed of
the mask. The signers send D the masked w1, half each with a digest of the other half, and D sends both its seed. If the local tests pass, each side
names the coefficients of its part of w - c s2 that lie within a margin of a step. A name holds the place and the low b bits of the step's index, 12
bits in all. Where one side names, the other shows the low b bits of its index of w - c s2. The signers check D's bits against its dealt bits, and D
takes theirs from both. Where both sides name one place, the signers open only the parities that the two neighbouring indices share. The attempt
passes if no named step decides a carry, and the signers send D their response, half each with a digest. No message may show on which side of a
named step w lay, since such sides give s2 (proofs/leaks-to-keys.md, section 2). The margin 196 holds for each key. The margin 155 needs a check on
the counts of s2 (mixed-keys.py), and a holder that refuses a shift across a step from outside the margin, as the lower count takes it for 143.

Pass rates take the image of a nonce as uniform. A play on uniform pieces checks them, decides each attempt of the coarse form from names and shown
bits, and counts false lifts: places where the rounding of w - c s2 differs from w1. It signs nothing, and does not test what the messages show.
"""
import importlib
import re
import sys
from functools import lru_cache
from math import exp, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "variants"), str(HERE.parent / "rime")]
NB, ST, F, TABLE = (importlib.import_module(x) for x in ("_nunatak_bytes", "_steer", "_mldsa", "_table"))
PS, Q = F.SETS[65], F.Q
G, WIDE = 2 * PS.gamma2, PS.n2
KEYS = (HERE / "mixed-keys.out").read_text()
FILTER = float(re.search(r"pass the filter: ([.\d]+)", KEYS).group(1))
DEVIATION, M3 = (float(x) for x in re.search(r"deviation (\d+), M ([.\d]+)", KEYS).groups())
TOTAL2, LN_M2 = (float(x) for x in re.search(r"two parts: .*deviation of z (\d+), .*ln M ([.\d]+)", KEYS).groups())
NOISE, MARGIN, BATCH, SEED, TOP, DIGEST = 1183, 155, 32, 48, 16, 64
MAC, TAG, POLY, FRAME, START, ITEM = NB.MAC, NB.TAG, NB.ELEMENT, NB.FRAME, NB.START, NB.ITEM      # a vector tag, a tag on a seed, heads of frames and items
RESPONSE = PS.n1 * 20 // 8
density, cell = lambda x: np.exp(-x * x / 2) / sqrt(2 * pi), lambda b: -(-Q >> b)
results = []


def check(name, holds):
    results.append(bool(holds))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


three_places = NB.side      # for one coordinate: dealt bits, openings, and products in the dealer's proof and in a signer's


def two_places(b, top):
    """One product in place of four, one more step, and three terms for the first carry."""
    carries, steps = b + top - 1, b - 2
    return carries + 1 + steps, steps + top, 2 * (carries + 1 + steps), 3 + 2 * (steps - 1) + 3 * top


def own_index(b, top):
    """D holds its index alone. It deals all its bits, which need no proof, and the products."""
    steps = b - 2
    return b + top + 1 + steps, steps + top, 2 * (1 + steps), 3 + 2 * (steps - 1) + 3 * top


def batch(side, b, **tags):
    """Bytes an attempt from D, E1 and E2 ahead of the message, and the bits of the adder alone."""
    NB.side = side
    sent = NB.batch([(WIDE * BATCH, b, 4)], BATCH, 0, **tags)
    NB.side = three_places
    return [sent[x] / BATCH for x in ("dealer", "first", "second")], side(b, 4)[0] + 2 * side(b, 4)[1]


def challenge(rng):
    c = np.zeros(256, np.int64)
    c[rng.permutation(256)[:PS.tau]] = rng.choice([-1, 1], PS.tau)
    return c


DRAW = np.random.default_rng(1)
CT0 = np.array([F.times(challenge(DRAW), F.power2round(DRAW.integers(0, Q, WIDE))[1]) for _ in range(4000)])      # c t0, a new key each time


def fit(chance):
    share = np.array([ST.at_most(row, PS.omega) for row in chance])
    return share.mean(), share.std() / sqrt(len(share)), chance.sum(axis=1).mean()


def lost(b):
    return 2 * (cell(b) + 16 * PS.beta) + 2 ** (23 - TOP) - 1


@lru_cache(None)
def hints_window(b):
    """The low part is uniform on the window, and the verifier reads it moved by c t0 and the three noises."""
    half, s = (Q - lost(b)) / 32, NOISE * sqrt(3)
    part = lambda x: density(x) - x * ndtr(-x)
    over = lambda u: s / (2 * half) * (part((G / 2 - u - half) / s) - part((G / 2 - u + half) / s))
    return fit(over(CT0) + over(-CT0))


def deciding(margin):
    return 4 * margin / G      # either side is near a step, and the step is the one in 2^b that decides the carry


@lru_cache(None)
def hints_coarse(b, margin=MARGIN):
    """The cut of w1 is uniform on one step. A pass removes the places at a deciding step, where a hint has chance one half."""
    a, s = Q / 2 ** (b + 5), NOISE * sqrt(2)
    part = lambda x: (x * x + 1) / 2 * (2 * ndtr(x) - 1) + x * density(x)
    chance = s * s / (2 * a) * (part((CT0 + a) / s) - part((CT0 - a) / s)) / G
    return fit((chance - deciding(margin) / 2) / (1 - deciding(margin)))


def waves(chance, signs, at_once):
    sets = 1 / ((1 - (1 - chance) ** at_once) * signs)
    return sets, at_once * sets, 1 / signs      # sets of attempts, attempts and releases for one signature


def window(b, side, at_once=1):
    ahead, bits = batch(side, b, attempt_tags=POLY + TAG)
    answered = FILTER / M3 ** 2
    sets, tries, releases = waves(answered / M3 * (1 - lost(b) / Q) ** WIDE, ST.z_rate(PS, DEVIATION * sqrt(3)) * hints_window(b)[0], at_once)
    top, low = WIDE * TOP // 8, WIDE * 23 // 8
    first = tries * (START + SEED + POLY + MAC) + (tries * answered - releases) * (ITEM + MAC) + releases * (ITEM + low + TAG + MAC)
    second = tries * (ITEM + MAC + answered * (SEED + POLY + top) + 1 - answered) + releases * (ITEM + 1 + RESPONSE + SEED + TAG + MAC)
    sent = [tries * ahead[0], tries * ahead[1] + first + FRAME * (sets + releases), tries * ahead[2] + second + FRAME * (sets + releases)]
    rest = sum(sent) - tries * (bits * WIDE / 8 + answered * top) - releases * (low + RESPONSE)
    return dict(tries=tries, sent=sent, rounds=sets + releases, gates=tries * WIDE * (b + 3), rest=rest / tries / 3, fails=1 - 1 / releases)


def coarse(b, at_once=1, margin=MARGIN):
    ahead, _ = batch(own_index, b, key_tags=0, attempt_tags=32)      # a commitment to the seed for each signer
    tested, flags, head = FILTER * exp(-2 * LN_M2), WIDE * 2 * margin * 2 ** (b + 4) / Q, FRAME + ITEM + MAC
    sets, tries, releases = waves(tested * (1 - deciding(margin)) ** WIDE, ST.z_rate(PS, TOTAL2) * hints_coarse(b, margin)[0], at_once)
    names, shown = flags * 12 / 8, flags * b / 8
    dealer = tries * (ahead[0] + 2 * (SEED + head) + tested * 2 * (names + shown + head))
    signer = tries * (WIDE * 4 / 8 / 2 + DIGEST + head + tested * (names + 2 * shown + 2 * head)) + releases * (RESPONSE / 2 + DIGEST + head)
    return dict(tries=tries, sent=[dealer, tries * ahead[1] + signer, tries * ahead[2] + signer], gates=tries * WIDE * (b + 3), flags=flags)


def show(name, x):
    print("   %s: %.2f attempts; kB: all three %.1f, mean %.1f, busiest %.1f (D %.1f, E1 %.1f, E2 %.1f); %s%.0f thousand AND gates"
          % (name, x["tries"], sum(x["sent"]) / 1e3, sum(x["sent"]) / 3e3, max(x["sent"]) / 1e3, *(v / 1e3 for v in x["sent"]),
             "%.1f rounds after the message; " % x["rounds"] if "rounds" in x else "", x["gates"] / 1e3))
    return x


def play(form, b, margin, keys, each, seed, refuse=True):
    """Attempts on uniform pieces: (attempts, passes of the low part, passes whose hints fit, hints, false lifts)."""
    rng, count = np.random.default_rng(seed), np.zeros(5, np.int64)
    for _ in range(keys):
        t0 = F.power2round(rng.integers(0, Q, WIDE))[1]
        parts = rng.integers(-4, 5, (2, WIDE))
        for _ in range(each):
            c = challenge(rng)
            count[0] += 1
            if form == "window":
                w, u, shift = rng.integers(0, Q, (3, WIDE)), rng.integers(0, 16, (3, WIDE)), F.times(c, parts[0])
                x = 16 * w + u
                x[2] = (x[2] + 8 * G) % (16 * Q)
                w1 = (((x << b) // Q).sum(0) + 1 >> b) % 16
                hidden = rng.integers(0, Q, WIDE)                      # c times E2's uniform piece of s2
                late = (x[1] - 16 * hidden) % Q
                seen = (x[0] + x[2] - 16 * (shift - hidden) + (late >> 23 - TOP << 23 - TOP)) % Q
                edge = cell(b) + 16 * margin
                if seen.min() < edge or seen.max() + 2 ** (23 - TOP) - 1 >= Q - edge:
                    continue
                moved = (w.sum(0) - shift) % Q
                false = (16 * moved + u.sum(0) + 8 * G) % (16 * Q) // Q != w1
            else:
                index, top = lambda v: (v % Q << b + 4) // Q, lambda i, j: (i + j + 1 >> b) % 16
                w, centre = rng.integers(0, Q, (2, WIDE)), G // 2 - (Q >> b + 5)
                w[1] += centre
                w1, after = top(index(w[0]), index(w[1])), w - [F.times(c, p) for p in parts]
                least, most = index(after - margin), index(after + margin)
                if refuse and ((index(w) != least) & (index(w) != most)).any():
                    continue
                named, told = least != most, most % 2 ** b           # the low bits of a named step, or of the index where a side names none
                decides = (told.sum(0) + 1) % 2 ** b < named.sum(0)
                assert (decides == (top(*least) != top(*most))).all()
                if decides.any():
                    continue
                moved = (after.sum(0) - centre) % Q
                false = top(index(after[0]), index(after[1])) != w1
            noise = np.rint(rng.normal(0, NOISE * sqrt(len(w)), WIDE)).astype(np.int64)
            hints = int((F.decompose(PS, (moved - noise + F.times(c, t0)) % Q)[0] != w1).sum())
            count[1:] += (1, hints <= PS.omega, hints, int(false.sum()))
    return count


def against(name, count, low, hints):
    tries, passes, fits, total, false = (int(x) for x in count)
    e1, e2 = sqrt(low * (1 - low) / tries), sqrt(hints[0] * (1 - hints[0]) / passes)
    print("   %s: %d of %d pass (%.4f, error %.4f; formula %.4f), the hints of %d fit (%.4f, error %.4f; formula %.4f), %.1f hints (formula %.1f), %d false lifts"
          % (name, passes, tries, passes / tries, e1, low, fits, fits / passes, e2, hints[0], total / passes, hints[2], false))
    return abs(passes / tries - low) < 3 * e1 and abs(fits / passes - hints[0]) < 4 * e2 and abs(total / passes - hints[2]) < 0.5 and false == 0


print("1. The window form: M %.3f for each of three tests, filter %.4f" % (M3, FILTER))
rows = {(b, name): show("%d places, first digit of %s" % (b, name), window(b, side)) for b in (14, 15, 16) for name, side in (("two", two_places), ("three", three_places))}
show("15 places, first digit of two, four attempts at once", window(15, two_places, 4))
print("   at 15 places: releases that fail on the norm or on hints %.1f%%; hints fit with chance %.4f (error %.5f, 4,000 keys and challenges)" % (100 * rows[15, "two"]["fails"], *hints_window(15)[:2]))
print("   beside the adder's bits, the low part and the response, an attempt takes %.2f kB from a party in the mean" % (rows[15, "two"]["rest"] / 1e3))
check("both first digits take 4b + 6 bits a coefficient from all three", all(batch(side, b)[1] == 4 * b + 6 for b in (14, 15, 16) for side in (two_places, three_places)))

print("2. The coarse form: ln M %.4f for each of two tests, margin %d" % (LN_M2, MARGIN))
forms = {b: show("%d places, %.1f names a side, hints fit with chance %.3f" % (b, coarse(b)["flags"], hints_coarse(b)[0]), coarse(b)) for b in (3, 4, 5)}
show("4 places, four attempts at once", coarse(4, 4))
forms.update({(b, PS.beta): show("at the margin 196, %d places" % b, coarse(b, margin=PS.beta)) for b in (4, 5)})

print("3. Rime at 2 of 3 with accept bits first (rime/_table.py)")
rime = {}
for size in (6, 3):
    row = TABLE.row("STOCK_65", 2, 3)
    row.more = [size]
    _, fail, rime[size], rounds = row.session("flags")
    print("   sessions of %d: %.1f attempts, %.1f kB, %.1f rounds, or %.1f with spare commitments" % (size, size / (1 - fail), rime[size] / 1e3, rounds, rounds - fail / (1 - fail)))
check("Rime in sessions of 3 sends less than the mean of each form above", rime[3] < min(sum(x["sent"]) / 3 for x in [*rows.values(), *forms.values()]))

print("4. The rates in a play on uniform pieces, 40 keys")
check("the window form meets its formulas, with no false lift", against("window, 15 places", play("window", 15, PS.beta, 40, 500, 1), (1 - lost(15) / Q) ** WIDE, hints_window(15)))
check("the coarse form meets its formulas, with no false lift", against("coarse, 4 places", play("coarse", 4, MARGIN, 40, 750, 2), (1 - deciding(MARGIN)) ** WIDE, hints_coarse(4)))
bare = [play(form, b, 0, 10, 400, 3, False) for form, b in (("window", 15), ("coarse", 4))]
check("control: with no margin and no refusal lifts are false, %d in %d passes of the window and %d in %d of the coarse form" % (bare[0][4], bare[0][1], bare[1][4], bare[1][1]), min(x[4] for x in bare) > 0)
print("%d of %d checks hold" % (sum(results), len(results)))
sys.exit(0 if all(results) else 1)
