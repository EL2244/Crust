#!/usr/bin/env python3
"""What unaided Moulin would send with another nonce, or with a nonce that costs nothing (ideas/walls/opened-squares.md,
proofs/lower-bounds/squares.md, section 6, ideas/across/open.md and
ideas/test-hidden/obstacles.md#preprocessing-between-mpc-and-fhe).

Run: python3 third_engine.py   (about half a minute)

Figures are one party's MB sent for a later signature. Rows, test, checks and fields are those of specs/moulin-unaided.md,
specs/moulin-unaided-engine.md and specs/moulin-unaided-three-rounds.md, and only the gadgets of the nonce change. What stays
when they all go is the frame. These are prices of this engine at its widths, and they bound no other engine.
Placed: each value lies in a ciphertext by the rule of section 5.3, with three copies for each six stacks as in
specs/moulin-block.md, in the cheapest batch of 4, 8, ... attempts that keeps the caps L1. By values: the same count with no
empty slot, no copy and no fixed part of a batch, which no batch reaches. By carries: round 3 as in section 4.4.
Ideal: each nonce takes the specified widths and attempts. Layers of signs under public orthogonal maps have no proof. Their
rows keep the specified noise, mask and cells, pay for no test of the nonce's norm and take any length of batch. At 17 signers
two layers open 3.5 squares for a coordinate of a signature, under the 3.7 that bounds/squares.py asks at the ratio 160.
Rough: work is read off measured sessions of the specified nonce and of blocks.
"""
import json
import re
import sys
from functools import cache
from importlib import import_module
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(CALC / "moulin"), str(CALC / "variants")]
M, B, C, L, R, S, K = (import_module(x) for x in ("_moulin", "block", "costs", "engine_layouts", "three_rounds", "counts", "_carries_count"))
N, CO, KEPT = 16384, 2816, 1 - M.VOID
CELL, SHOW = 114, 44                                  # bits of a slot of a ciphertext and of an opened value (Table 8)
pair = lambda t: 40 + (15 * t).bit_length()           # bits of a slot of a pair
SIZES = {3: 5, 17: 25, 67: 100}
THREE = (CALC / "moulin" / "three_rounds.out").read_text()
in_three = lambda t, field: float(re.search(r"^three rounds\n(?:.*\n)*? +%d signers.*?%s ([\d.]+)" % (t, field), THREE, re.M)[1])
# A form: attempts for a signature, void ones counted, and whether it signs in three rounds.
FORMS = {"standard key": (lambda t: M.ATTEMPTS["small" if t <= 40 else "large", t], False),
         "lopsided key": (lambda t: M.ATTEMPTS["wide 32" if t <= 32 else "wide 128", t], False),
         "standard key, three rounds": (lambda t: 1 / in_three(t, "p"), True)}

# A nonce, for each coordinate: signs on free sources, twins of Product, twins of BySign (section 5.2).
SPEC, FOUR, TWO, FREE = (21, 1, 1), (1, 0, 3), (1, 0, 1), (0, 0, 0)
LINES = ((B.POINTS + 2 * B.LINES) / (CO * B.BLOCK), B.LINES / (CO * B.BLOCK), 1)
NONCES = {"as specified": SPEC, "signs on lines, one block": LINES, "four layers of signs": FOUR,
          "two layers (a sign on each output of one map)": TWO, "a free nonce": FREE}


def gadgets(nonce):
    """Slots of ciphertexts, slots of pairs, of these opened, and later openings, for an attempt."""
    free, plain, signed = nonce
    return tuple(CO * x for x in (free + 2 * plain + 2 * signed, free + plain + 2 * signed, free + signed, 2 * plain + signed))


def frame(t, short):
    """The same four counts by part (sections 5.3 and 5.4). A place of a row has three keys and three masks, a cover row one mask."""
    row = lambda places, ties: (6 * places, 9 * places, 0, ties)
    coin = lambda masks: (764 + masks, 764 + masks, 764, masks + 2)
    parts = {"test row": row(1067, 3 * 1066 + 128 + CO + 256 + (1 if short else KEPT)), "product with the key": (0, CO, 0, 0)}
    if short:
        return parts | {"lock rows": C.add(row(6 * (2 * t + 2), 30 * (2 * t + 2)), (3, 0, 0, 0)), "noise and mask": coin(959)}
    return parts | {"digit rows": row(256, 0), "cover rows": (4 * 429, 3 * 429, 0, 426),
                    "noise, mask and cells": C.add(coin(1165), row(40, 3 * 39 + 120 * KEPT))}


attempt = lambda t, nonce, short: C.add(gadgets(nonce), *frame(t, short).values())
load = lambda short: 2688 + 64 if short else 5.5 * 768 * KEPT
online = lambda t, short: R.online(t, True)[0] + R.gate(t, True) if short else C.online(1)[0]


def by_values(t, part, carries):
    cells, pairs, opened, ties = part
    return (CELL * cells + (K.word(t) / 11 * pairs + SHOW * opened if carries else pair(t) * pairs) + SHOW * ties) / 8


@cache
def placed(nonce, k, t=None):
    """Ciphertexts, pairs, the largest row sum of B^2 and ties of copies, in four rounds or in three among t signers."""
    if t:
        return *R.layout(k, t, None, nonce, 6), placed(nonce, k)[3]
    count, pairs, copies = B.layout(k, 6, round(nonce[1] * CO * k), round(nonce[0] * CO * k), nonce[2])
    return count, len(pairs), B.norm(count, pairs)[0], copies


def batch(t, nonce, k, carries, short=False):
    count, pairs, _, copies = placed(nonce, k, t if short else None)
    each = attempt(t, nonce, short)
    opened, ties = round(each[2] * k), 8835 + 3 * 2946 + copies + each[3] * k
    sent = B.session(t, count, pairs, opened, ties, 0, 68 if nonce == LINES else 67)[0] + load(short) * k
    return sent - (K.saved(t, pairs, opened)[0] if carries else 0)


def cheapest(t, nonce, carries, short=False):
    """The size of the batch and its bytes for an attempt."""
    sizes, k = [], 4
    while nonce != LINES and (x := placed(nonce, k, t if short else None))[0] <= 190 and x[1] <= 210:
        sizes, k = sizes + [k] * R.fits(x), k + 4
    k = min(sizes or [B.BLOCK], key=lambda k: batch(t, nonce, k, carries, short) / k)
    return k, batch(t, nonce, k, carries, short) / k


OWN_BLOCK = B.conditions(**B.LONG)[1]
again = lambda t, nonce: (1 - OWN_BLOCK) ** -t if nonce == LINES else 1 / (1 - L.own_checks(t))
tries = lambda t, form, nonce: B.tries("lines").get(t) if (form, nonce) == ("standard key", LINES) else None      # lines have a count of their own at 17 and 67 signers
later = lambda t, form, nonce, each: (tries(t, form, nonce) or FORMS[form][0](t)) * (each * again(t, nonce) + online(t, FORMS[form][1]) * KEPT) / 1e6

ROWS = {}
for name in ("moulin-unaided", "block-sessions-ring"):
    for line in (CALC.parents[1] / "benchmarks" / "rows" / (name + ".jsonl")).read_text().splitlines():
        ROWS[json.loads(line)["id"].split("#")[1]] = json.loads(line)
measured = lambda what, setting, field="value": ROWS[what + "-t17-n25-f16-" + setting][field]
setting = lambda k, carries: "batch%d-key-standard" % k + "-products-carries" * carries

# Controls on the placed count.
assert all(placed(SPEC, k)[:3] == L.EXPECTED[k] for k in C.SIZES) and not R.fits(placed(SPEC, 36))
assert all(placed(x, k)[:3] == R.layout(k, None, None, x, 6) for x in (FOUR, TWO, FREE) for k in range(4, 149, 12))
meets = lambda nonce: all(abs(batch(t, nonce, k, False) - C.batch_run(t, k, C.HASHED)[0]) < 1 and
                          abs(batch(t, nonce, k, False, True) - R.batch_bytes(k, t, True) * R.passes(t)) < 1 for t in SIZES for k in (4, 32))
runs = lambda nonce: [batch(17, nonce, k, carries) / measured("bytes-batch", setting(k, carries)) - 1 for k in (4, 32) for carries in (False, True)]
assert meets(SPEC) and max(map(abs, runs(SPEC))) < 2e-4
assert not meets((22, 1, 1)) and min(runs((22, 1, 1))[2:]) > 0.01, "plant: one more sign a coordinate"
stored = float(re.search(r"17 signers: .*later signature ([\d.]+)", (CALC / "moulin" / "block.out").read_text())[1])
assert abs(later(17, "standard key", LINES, batch(17, LINES, B.BLOCK, False) / B.BLOCK) - stored) < 6e-4
assert all(abs(later(t, "standard key, three rounds", SPEC, cheapest(t, SPEC, False, True)[1]) - in_three(t, "later")) < 0.01 for t in SIZES)
print("control: two programs place alike; the count gives Table 5 of the engine, the batches of moulin/costs.py and three_rounds.py to the byte,")
print("         the block of block.py, and measured batches of 4 and 32 at 17 of 25 within 0.02%; one more sign a coordinate misses those of 32")


# Controls on the count by values. Where stacks fill up, an attempt adds its values, its share of three copies for 72 attempts,
# and the slots of the pairs with copies that no product reads.
def grows(nonce, t, planted=(0, 0)):
    a, b = (R.layout(k, t, None, nonce, 6) for k in (72, 288))
    want = C.add(attempt(t, nonce, t)[:2], (3 * N / 72, 3 * N / 12 - CO), planted)
    return all(abs((y - x) * N / 216 / w - 1) < 0.015 for x, y, w in zip(a, b, want))


assert all(grows(x, t) for x in (SPEC, FOUR, TWO, FREE) for t in (None, 67))
assert not (grows(FREE, None, (-429, 0)) or grows(FREE, 67, (0, -816)) or grows(TWO, None, (0, -CO))), "plants: fewer slots"
assert attempt(17, SPEC, False)[1:3] == (S.SIGNS + S.FIELD_PRODUCTS + S.BIT_PRODUCTS + S.MAC_PRODUCTS, S.SIGNS)
print("control: the count by values gives the products of moulin/counts.py, and the growth of long placed batches within 1.5%; three plants miss it")

print("nonce: attempts in the batch (ciphertexts, pairs); placed, by values; by carries placed, by values")
for t in SIZES:
    for form, (attempts, short) in FORMS.items():
        print(f"{t} of {SIZES[t]}, {form}, {attempts(t):.2f} attempts a signature")
        for name, nonce in NONCES.items():
            if nonce == LINES and form != "standard key":
                continue
            cells = []
            for carries in (False, True):
                k, each = cheapest(t, nonce, carries, short)
                cells += [k, later(t, form, nonce, each), later(t, form, nonce, by_values(t, attempt(t, nonce, short), carries) + load(short))]
            print(f"  {name}: {cells[0]} {placed(nonce, cells[0], t if short else None)[:2]}; {cells[1]:.2f}, {cells[2]:.2f}; {cells[4]:.2f}, {cells[5]:.2f}"
                  + f" (batches of {cells[3]})" * (cells[3] != cells[0]))

print("bits of the nonce for each coordinate at 17 signers:", ", ".join(f"{name} {by_values(17, gadgets(x), False) * 8 / CO:.0f}" for name, x in NONCES.items()))
print("the frame at 17 of 25, standard key, by its parts")
cost = lambda each: later(17, "standard key", FREE, each) - later(17, "standard key", FREE, 0)
for carries in (False, True):
    k, each = cheapest(17, FREE, carries)
    parts = {name: cost(by_values(17, part, carries)) for name, part in frame(17, False).items()} | {"loading": cost(load(False))}
    parts |= {"fixed part of the batch, copies and empty slots": cost(each) - sum(parts.values()), "after the message": later(17, "standard key", FREE, 0)}
    print(f"  {'by carries' if carries else 'plain'}, {each / 1e6:.3f} MB an attempt ahead: " + ", ".join(f"{name} {x:.3f}" for name, x in parts.items()))
print("  in batches of 32: %.2f, by carries %.2f" % tuple(later(17, "standard key", FREE, batch(17, FREE, 32, c) / 32) for c in (False, True)))

# Work of the busiest party at 17 of 25, from benchmarks/rows. A line through the batches of 4 and 32, in ciphertexts plus pairs, is tried on the block.
took = lambda k, carries=False: measured("cpu-party-batch", setting(k, carries)) / 1e3
rate = lambda k, carries=False: took(k, carries) / batch(17, SPEC, k, carries) * 1e6
block = measured("cpu-party-offline", "batch238") / measured("bytes-offline", "batch238") * 1e3
print("core-seconds for each MB sent ahead, measured (runs): " + ", ".join(
    [f"batch of {k}{' by carries' * c} {rate(k, c):.2f} ({measured('cpu-party-batch', setting(k, c), 'runs')})" for c in (False, True) for k in (4, 32)]
    + [f"block {block:.2f} ({measured('bytes-first', 'batch238', 'runs')})"]))
slots = lambda nonce, k: sum(placed(nonce, k)[:2])
seconds = lambda nonce, k: took(4) + (took(32) - took(4)) * (slots(nonce, k) - slots(SPEC, 4)) / (slots(SPEC, 32) - slots(SPEC, 4))
print(f"the line gives the block {100 * (seconds(LINES, B.BLOCK) / (block * batch(17, LINES, B.BLOCK, False) / 1e6) - 1):+.0f}% of its measured time")
after = measured("cpu-party-online", setting(32, False)) * measured("accept", setting(32, False)) / 1e3
print("core-seconds a signature at 17 of 25, standard key, plain products: by the line; by bytes at the least and the largest rate")
for name, nonce in NONCES.items():
    k, each = cheapest(17, nonce, False)
    ahead = seconds(nonce, k) / k, min(rate(4), rate(32), block) * each / 1e6, max(rate(4), rate(32), block) * each / 1e6
    print(f"  {name}: " + "; ".join(f"{FORMS['standard key'][0](17) * (x * again(17, nonce) + after):.2f}" for x in ahead))
