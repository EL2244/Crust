"""Bytes and rounds of majority Moulin, its packed form, helped Moulin, the form for changing committees and the three-round
online phase, from the message formats (_majority_model.py). The last part holds the count against the exact bytes that the
meter of the Rust core printed (_majority_meter.txt), with a control.

The chance p counts a void attempt (0.4% of all) as a loss, although no online phase runs on one. So the online bytes
and rounds for a signature, which take 1/p phases, are 0.4% high. They take a batch as ready, with no wait for the next.
A key generation or resharing is one run, with no repeat after a refused key, and stored bytes hold no batch.

Run: python3 majority-costs.py
"""
import math
import sys
from pathlib import Path

import _majority_model as model
from _majority_model import (LOPSIDED, P, Q, STANDARD, Run, failed_sets, first, folds, four_rounds, key_generation, later,
                       packed_received, plain_received, resharing, six_rounds, six_rounds_received, three_rounds, total)

KEYS = (("standard", STANDARD), ("lopsided", LOPSIDED))
CELLS = [(3, 5), (7, 10), (17, 25), (67, 100), (86, 128)]
kb, mb = (lambda x: f"{x / 1e3:,.0f} kB"), (lambda x, d=2: f"{x / 1e6:,.{d}f} MB")


def half(t):
    return (t - 1) // 2


def signature(t, n, p, pack, allowed=None, **more):
    f = half(t)
    runs = [Run(t, n, f, allowed or n, k, pack=pack, **more) for k in (32, 4)]
    return (later(runs[0].sent[0], six_rounds(f, t, 1), p), first(runs[1].sent[0], six_rounds(f, t, 4), p), runs)


print("1. One attempt")
print(f"bits of noise and masks 764; signs {22 * 2816 + 764}; products {model.PRODUCTS}; log2 P^4 = {4 * math.log2(P):.1f}, log2 P^8 = {8 * math.log2(P):.1f}")
k1, k2 = folds(32 * model.PRODUCTS)
print(f"batch of 32: {32 * model.PRODUCTS:,} products, folds {k1:,} and {k2:,}, degree {2 * k1 - 2:,}")
print(f"a zero source in a batch of 32: 2^{math.log2(32 * model.SIGNS / P):.1f}")
print(f"an attempt with no good mask: {100 * (1 - P / 2**44)**2:.2f}%")
print(f"elements for a sign at 17 of 25: unpacked 1 + 7/9 = {1 + 7 / 9:.2f}; packed (1 + 11/17 + 4/17)/5 = {(1 + 15 / 17) / 5:.2f}"
      f" = {1 + 15 / 17:.1f}/kappa; lower bound (1 + (17 - 2 * 5)/17)/kappa = {1 + 7 / 17:.1f}/kappa")

print("\n2. Online rounds for a signature")
for name, p in KEYS:
    at = lambda rounds, last, k: rounds / (1 - (1 - p)**k) + last
    print(f"{name} key, p = {p}: six rounds {at(5, 1, 1):.1f}, four attempts at a time {at(5, 1, 4):.1f}; four rounds {at(4, 0, 1):.1f};"
          f" three rounds {at(3, 0, 1):.1f}, two at a time {at(3, 0, 2):.1f}, three at a time {at(3, 0, 3):.1f};"
          f" signatures a batch of 32: {32 * p:.1f}")
print(f"attempts, standard over lopsided: {LOPSIDED / STANDARD:.2f}")

print("\n3. Majority Moulin: sent by the busiest party")
for t, n in CELLS:
    f = half(t)
    one, old = six_rounds(f, t, 1), resharing(f, t, f, n)[0]
    line = f"{t} of {n}: batch of 4 {mb(Run(t, n, f, t, 4, pack=False).sent[0])}, of 32 {mb(Run(t, n, f, t, 32, pack=False).sent[0])};"
    line += f" an attempt that signs {sum(one) / 1e3:.1f} kB; key generation {mb(key_generation(f, n))}"
    line += f" (lopsided {mb(key_generation(f, n, False))}); resharing {mb(old, 3)}, new party {mb(resharing(f, t, f, n)[1], 3)}"
    print(line)
    for name, p in KEYS:
        x = signature(t, n, p, False)
        print(f"    {name}: later {kb(x[0])}, of which online {later(0, one, p) / 1e3:.1f} kB; first {kb(x[1])}")
run, p = Run(17, 25, 8, 17, 32, pack=False), STANDARD
whole, parts = later(run.sent[0], six_rounds(8, 17, 1), p), {}
for kind, size in run.rounds(1):
    parts[kind] = parts.get(kind, 0) + size / (32 * p)
rounding_masks = 7 * (model.vp(model.per(5632 * 32, 9)) + model.vq(model.per(5632 * 32, 9))) / (32 * p)
shares = {"opened squares": parts["squares"], "dealing for signs": parts["deal for signs"], "check": parts["check"],
          "rounding with its masks": parts["rounding"] + rounding_masks,
          "other products and masks": parts["products"] + parts["deal, rest"] - rounding_masks}
shares["online phase, tags and the rest"] = whole - sum(shares.values())
print("shares of a later signature at 17 of 25, standard key: " + ", ".join(f"{k} {100 * v / whole:.0f}%" for k, v in shares.items()))
into = lambda run, f, t, p: later(sum(run.sent), [t * x for x in six_rounds(f, t, 1)], p)
print(f"the coordinator takes in, for a later signature at 17 of 25: {mb(into(run, 8, 17, STANDARD), 1)} (lopsided {mb(into(run, 8, 17, LOPSIDED), 1)})")
for name, sigma in (("standard", math.sqrt(20 / 3)), ("lopsided", math.sqrt(77.5))):
    mean = math.sqrt(2 / math.pi) * math.sqrt(1280 / 12) * sigma  # mean size of a coefficient of A s1, over q
    print(f"key generation fails the range test, {name} key: {100 * (1 - math.exp(-1536 * mean / 2**20)):.0f}%")
print(f"hashes of run keys and seeds, for disclosure and replay, in a batch of 4 at 17 of 25: "
      f"{100 * (192 * (16 + 8)) / Run(17, 25, 8, 17, 4, pack=False).sent[0]:.2f}% of its bytes")

print("\n4. Packed Moulin")
for t, n in CELLS[1:]:
    x = {name: signature(t, n, p, True) for name, p in KEYS}
    big, small = x["standard"][2]
    print(f"{t} of {n}: kappa {big.kappa}, m {big.m}; batch of 4 {mb(small.sent[0])} (helper {mb(small.sent[-1])}), of 32 {mb(big.sent[0])}"
          f" (helper {mb(big.sent[-1])}); later {kb(x['standard'][0])} (lopsided {kb(x['lopsided'][0])}); first {kb(x['standard'][1])}"
          f" (lopsided {kb(x['lopsided'][1])}); coordinator in, later {mb(into(big, half(t), t, STANDARD), 1)}"
          f" (unpacked {mb(into(Run(t, n, half(t), t, 32, pack=False), half(t), t, STANDARD), 1)})")
for name, p in KEYS:
    print(f"17 of 25, {name} key, on 25, 23, 21, 19, 18 parties: " + ", ".join(kb(signature(17, 25, p, True, m)[0]) for m in (25, 23, 21, 19, 18)))
print("late parties, or cheaters, that end packing: " + "; ".join(f"{t} of {n}: {n - 2 * half(t) - 2} or {-(-(n - 2 * half(t) - 2) // 2)}" for t, n in CELLS[1:]))
down = lambda batch: batch / (32 * STANDARD) + six_rounds_received(8, 17, 1) / STANDARD
plain = down(plain_received(8, 17, 32))
print(f"received for a later signature at 17 of 25, standard key: unpacked {kb(plain)}, packed {kb(down(packed_received(8, 5, 25, 17, 32, True)))},"
      f" packed with every opened value read {100 * down(packed_received(8, 5, 25, 17, 32, True, True)) / plain:.0f}% of unpacked")
for f in (1, 2, 3):
    base = 2 * f + 1
    unpacked = sum(total(model.plain_batch(f, base, 32)) + plain_received(f, base, 32) for _ in range(base))
    row = []
    for kappa in (2, 3, 4):
        m = 2 * (f + kappa) - 1
        size = sum(total(model.packed_batch(f, kappa, m, base, 32, "rounder" if i < base else "helper")) +
                   packed_received(f, kappa, m, base, 32, i < base) for i in range(m))
        row.append(f"kappa {kappa}: {size / unpacked:.2f}")
    print(f"traffic through the coordinator, packed over unpacked, f = {f}: " + ", ".join(row))
print(f"keys of pseudorandom secret sharing among 17 dealers with f = 8: {math.comb(17, 8):,}")
for t, n in ((7, 10), (17, 25), (25, 37), (43, 64), (67, 100)):
    run = Run(t, n, half(t), n, 32)
    half_of = lambda *kinds: sum(size for kind, size in run.rounds(1) if kind in kinds) / 2 - 64 * math.comb(run.m - 1, 2)
    share = lambda x: 100 * x / (32 * STANDARD) / signature(t, n, STANDARD, True)[0]
    print(f"keys shared by three parties at {t} of {n}: halving the corrections of shares saves {share(half_of('deal')):.0f}%,"
          f" and of full-degree masks too {share(half_of('deal', 'wide masks')):.0f}%")
small, keys = Run(67, 100, 33, 100, 4), 64 * math.comb(run.m - 1, 2)
got = packed_received(33, run.kappa, run.m, 67, 32, True) / (32 * STANDARD) + six_rounds_received(33, 67, 1) / STANDARD
start = lambda *kinds: first(small.sent[0] + keys - sum(size for kind, size in small.rounds(1) if kind in kinds) / 2, six_rounds(33, 67, 4), STANDARD)
last = 64 * (67 - 1) * (run.m - 2)  # the signers are the first parties by index, and the party of rank r receives (r - 1)(m - 2) keys
print(f"at 67 of 100 these keys add to the bytes that a signer receives {100 * keys / (32 * STANDARD) / got:.0f}% at the mean count of keys over all"
      f" {run.m} parties and {100 * last / (32 * STANDARD) / got:.0f}% at the signer of highest index, and to a first signature"
      f" {100 * (start('deal') / signature(67, 100, STANDARD, True)[1] - 1):.0f}%, or {100 * (start('deal', 'wide masks') / signature(67, 100, STANDARD, True)[1] - 1):.0f}%")
before = signature(17, 25, STANDARD, True)[0]
model.BITS = 41
print(f"a 41-bit prime at the same chance saves {100 * (1 - signature(17, 25, STANDARD, True)[0] / before):.1f}% at 17 of 25")
model.BITS = 44

print("\n5. Helped Moulin")
print(f"deposit for one attempt: {model.deposit(32, 9) / 32e3:.1f} kB at T = 9; MACs in a stored share: "
      f"{(model.vp(8 * (2 + 369)) + model.vq(16 * (2 + 81))) / 1e3:.0f} kB")
UNAIDED = {(2, 3): 3002, (3, 5): 3022, (5, 9): 3036, (9, 25): 3068, (13, 25): 3101, (17, 25): 3131, (34, 100): 3594, (43, 128): 3620}
for t, n, f in ((2, 3, 1), (3, 5, 2), (5, 9, 4), (9, 25, 8), (13, 25, 12), (17, 25, 12), (34, 100, 33), (43, 128, 42)):
    big, small = Run(t, n, f, n, 32, helped=True), Run(t, n, f, n, 4, helped=True)
    cell = lambda run, p: (run.sent[0] / (32 * p) + four_rounds(t, 1) / p, max(run.sent) / (32 * p))
    start = lambda p: max(small.sent[0] + four_rounds(t, 4), max(small.sent)) / (1 - (1 - p)**4)
    (signer, helper), (signer_l, helper_l) = cell(big, STANDARD), cell(big, LOPSIDED)
    print(f"{t} of {n}, f = {f}: kappa {big.kappa}; an attempt {four_rounds(t, 1) / 1e3:.1f} kB, online {four_rounds(t, 1) / STANDARD / 1e3:.1f} kB;"
          f" later, signer {kb(signer)}, helper {kb(helper)} (lopsided {kb(signer_l)}, {kb(helper_l)}); first {kb(start(STANDARD))};"
          f" signer over unaided Moulin (lopsided, {UNAIDED[t, n]:,} kB) {signer_l / UNAIDED[t, n] / 1e3:.2f}")
print("key generation; resharing from T parties, old and new party: " + "; ".join(
    f"{t} of {n}, f = {f}: {kb(key_generation(f, n, helped=True))}; " + ", ".join(kb(x) for x in model.helped_resharing(f, t, f, n))
    for t, n, f in ((2, 3, 1), (3, 5, 2), (5, 9, 4), (9, 25, 8), (13, 25, 12), (17, 25, 12), (34, 100, 33))))
big = Run(13, 25, 12, 25, 32, helped=True)
print(f"all traffic sent at 13 of 25 over unaided Moulin's: {(sum(big.sent) / 32 + 13 * four_rounds(13, 1)) / LOPSIDED / (13 * 3101e3):.2f}")
for name, pack in (("packed where possible", True), ("unpacked", False)):
    print(f"N = 25, T = f + 1, standard key, busiest party, {name}: " + ", ".join(
        f"f = {f}: {max(Run(f + 1, 25, f, 25, 32, pack=pack, helped=True).sent) / (32 * STANDARD) / 1e3:,.0f}" for f in range(1, 13)) + " kB")

print("\n6. Changing committees")
for t, n in ((17, 25), (67, 100)):
    f = half(t)
    x = {name: signature(t, n, p, True, fresh=True) for name, p in KEYS}
    print(f"{t} of {n}: later {kb(x['standard'][0])} (lopsided {kb(x['lopsided'][0])}); key generation {mb(key_generation(f, n, True, fresh=True))}"
          f" (lopsided {mb(key_generation(f, n, False, fresh=True))}); resharing, old party {mb(model.row_resharing(f, n, f, n))};"
          f" stored {mb(model.stored_row(f, n))}; repair receives {mb(model.repair_received(f, n))}")
    old, new = model.row_resharing(f, n, f, n), model.row_resharing_new(n, f, n)
    print(f"    first {mb(x['standard'][1])}; resharing, new party {mb(new)}; an epoch with one signature and both parts {mb(x['standard'][1] + old + new)}")
print(f"a batch of four gives a signature: {1 - (1 - STANDARD)**4:.0%}")
for fresh, sets in ((False, failed_sets(17, 25, 8, 8)), (True, 9)):
    worst = []
    for m in (17, 25):
        run, four = Run(17, 25, 8, m, 4, pack=False, wide=True, fresh=fresh), six_rounds(8, m, 4)
        worst.append(sets * (run.sent[0] + four[0]) + first(run.sent[0], four, STANDARD))
    print(f"worst first signature beside eight cheaters, {'fresh' if fresh else 'stored'} keys, {sets} failed sets: {mb(worst[0], 0)} to {mb(worst[1], 0)}")
print(f"a signed encapsulation key for each run: {(1568 + 3309) / 1e3:.1f} kB")


print("\nThe sealed layer, which all rows for the standard key hold but those of section 6")
for t, n, pack in ((17, 25, False), (17, 25, True), (67, 100, True), (86, 128, False)):
    row = []
    for k in (32, 4):
        on = Run(t, n, half(t), n if pack else t, k, pack=pack).sent[0]
        model.SEALED = False
        off = Run(t, n, half(t), n if pack else t, k, pack=pack).sent[0]
        model.SEALED = True
        row.append(f"batch of {k}: {(on - off) / 1e3:.0f} kB, {100 * (on - off) / off:.2f}%")
    print(f"{t} of {n}, {'packed' if pack else 'unpacked'}: " + "; ".join(row))
model.SEALED = False
in_three = lambda t, n, pack: (Run(t, n, half(t), n, 32, pack=pack, three=True).sent[0] / 32 + three_rounds(t, 1)) / STANDARD
print("a later signature with no layer, in six rounds; in three: " + ", ".join(
    f"{t} of {n}{' packed' * pack} {kb(signature(t, n, STANDARD, pack)[0])}; {kb(in_three(t, n, pack))}"
    for t, n, pack in ((3, 5, False), (7, 10, True), (17, 25, True), (17, 25, False), (67, 100, True), (86, 128, True))))
print("the same at a helper: " + ", ".join(
    f"{t} of {n} {kb(max(Run(t, n, t - 1, n, 32, helped=True).sent) / 32 / STANDARD)}"
    for t, n in ((2, 3), (3, 5), (5, 9), (9, 25), (13, 25), (34, 100), (43, 128))))
model.SEALED = True

print("\n7. The count against the meter of the Rust core")
apart = 0
for line in Path(__file__).with_name("_majority_meter.txt").read_text().splitlines():
    if line.startswith("# zero bytes"):
        model.ZEROS = int(line.split()[-1])
        print(f"metered with {model.ZEROS} zero bytes before a sealed message")
    if line.startswith("# hash bytes"):
        model.HASHED = int(line.split()[-1])
        print(f"metered with {model.HASHED} bytes for the hash of an expected tag")
    if line and not line.startswith("#"):
        what, t, n, size, got = line.split()
        t, n, size, got = int(t), int(n), int(size), int(got)
        f = half(t)
        due = {"keygen": lambda: key_generation(f, n), "reshare": lambda: resharing(f, t, f, n)[0],
               "plain": lambda: Run(t, n, f, t, size, pack=False).sent[0], "packed": lambda: Run(t, n, f, n, size).sent[0],
               "signs": lambda: sum(six_rounds(f, t, size)),
               "helped-keygen": lambda: key_generation(t - 1, n, helped=True),
               "helped-packed": lambda: max(Run(t, n, t - 1, n, size, helped=True).sent),
               "helped-signer": lambda: Run(t, n, t - 1, n, size, helped=True).sent[0],
               "helped-helper": lambda: Run(t, n, t - 1, n, size, helped=True).sent[-1],
               "helped-signs": lambda: four_rounds(t, size),
               "helped-reshare-old": lambda: model.helped_resharing(t - 1, t, t - 1, n)[0],
               "helped-reshare-new": lambda: model.helped_resharing(t - 1, t, t - 1, n)[1]}[what]()
        apart += abs(due - got) > 1
        print(f"{what} {t} of {n}, size {size}: counted {due:,}, metered {got:,}: {'equal' if due == got else 'one byte of padding apart' if abs(due - got) == 1 else 'DIFFERENT'}")
right = Run(3, 5, 1, 3, 4, pack=False).sent[0]
model.OPENED[1] += 1
apart += Run(3, 5, 1, 3, 4, pack=False).sent[0] == right
print(f"control, one more opened value an attempt: the batch of 4 at 3 of 5 moves from {right:,} to {Run(3, 5, 1, 3, 4, pack=False).sent[0]:,}")
sys.exit(1 if apart else 0)
