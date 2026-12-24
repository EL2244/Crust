"""Outside signers on the engine on seeds (proofs/outside-joined.md): bytes, rounds and work per signature.

Run:  python3 seed_outside_costs.py

A helper's bytes are the mean over helpers, whose roles turn. The searches and counts are those of the cost scripts for outside helpers
on cores and for Serac, with the engine's batch in place of the sketched one.
"""
import contextlib
import copy
import io
import sys
from math import ceil, exp, log2, sqrt
from pathlib import Path

from scipy.special import ndtr

import _cores as CO
from _local_cores import hints

HERE, Q, bad = Path(__file__).resolve().parent, CO.Q, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def part(name, mark, swap=("", "")):
    space, src = {"__file__": str(HERE / name), "__name__": name}, (HERE / name).read_text().split(mark)[0]
    assert not swap[0] or src.count(swap[0]) == 1, swap[0]
    with contextlib.redirect_stdout(io.StringIO()):
        exec(src.replace(*swap), space)
    return space


SC, SV = part("moulin_cores_costs.py", 'print("1. Controls")'), part("stored_value_cores_costs.py", 'print("1. Controls")', ('fx["sent"] + fold, fx["down"] + fold, fx["stream"] + 8 * fold * (e.elt if e.g else e.keys)',
                                                                      '(fx[k] + x for k, x in zip(("sent", "down", "stream"), FOLD(e, rows, (fold, fold, 8 * fold * (e.elt if e.g else e.keys)))))'))
PK = SC["PK"]
SE, DE, Slots, old_element = PK["SE"], PK["DE"], PK["Slots"], SV["element"]
for x in ((4, 1, 2), (10, 3, 4)):
    PK["FAM"][x] = PK["family"](*x)
SV["element"] = lambda e: tuple((23 * e.show, x[1], x[2] + 23 * e.cover) for x in old_element(e)) if isinstance(e, Slots) else old_element(e)


def residues(e, rows, old):
    """What the check of residues adds to a batch on this engine: bytes sent, bytes received, and bits of stream with the products counted as stream."""
    if not isinstance(e, SE["Cores"]):
        return old
    x, y = (SE["batch"](e.M, e.f, 2 ** 21, 1, residues=n, **e.opt) for n in (int(rows), 0))
    return x["sent"] - y["sent"], x["down"] - y["down"], x["stream"] - y["stream"] + (x["secs"] - y["secs"]) * CO.AES


SV["FOLD"] = residues
seeds = lambda M, h: SE["variant"](SE["Cores"], M, h, h + 1, flat=M > 3 * h)
ENGINES = [("3; 1, seeds", seeds(3, 1)), ("4; 1, two slots", Slots(4, 1, 2, 2)), ("5; 2, seeds", seeds(5, 2)), ("7; 2, three slots", Slots(7, 2, 3, 3)), ("7; 3, seeds", seeds(7, 3)),
           ("10; 3, four slots", Slots(10, 3, 4, 4)), ("13; 4, seeds", seeds(13, 4)), ("13; 4, five slots", Slots(13, 4, 5, 5)), ("13; 6, seeds", seeds(13, 6)), ("17; 8, seeds", seeds(17, 8)),
           ("25; 8, nine slots", Slots(25, 8, 9, 9))]

print("1. Cores with the hash left alone, two stages: helper sent/received, core-seconds; signer at T = 3 and 17, rounds | the same in three blocks")
old = [SV["search"](CO.Engine(*a), 17, 2, 1) for a in ((5, 2, 3), (13, 4, 5), (25, 8, 9, 5))]
check("the printed rows return: %s are 151, 152 and 383 kB from a helper" % [round(x[0]) for x in old], [round(x[0]) for x in old] == [151, 152, 383])
for name, e in ENGINES + [("25; 8, keys of five", DE["Dealt"](25, 8, 9, 5)), ("25; 12, keys of five", DE["Dealt"](25, 12, 13, 5))]:
    out = []
    for blocks in (1, 3):
        x, y = SV["search"](e, 3, 2, blocks), SV["search"](e, 17, 2, blocks)
        out.append("%.0f/%.0f, %.2g s; %.1f, %.1f, %.0f" % (y[0], y[4], y[5], x[1], y[1], y[3]))
    print("  ", name, "|", " | ".join(out), flush=True)


def serac(e, T, stages, blocks, size=128, nonces=36, kits=128, late=True, fixed=False, fill=False, only=None):
    """Serac's first kind among helpers, with h + 1 of them as makers of noise, under the layer for outside signers. late: the response follows from the stored value.
    only: the profile of a row, which a key keeps for its fills."""
    h, M, key, out = e.f, e.M, SC["STOCK"], []
    one, two, seed = (1, 1, 32 * (h + 1)) if fixed else ((h + 1) / M, (2 * h + 1) / M, 32 * (h + 1))
    for b in (17, 18, 19):
        m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, "binary"), 1, 1536)])[0] * (1 + CO.cut(m["weight"], b) * 1536 / Q))
        for r, r2 in ((11, 9), (11, 10), (10, 10), (10, 9)):
            for pre, low, masks in e.digits(r2):
                core, att = e.core(b, m, "binary", pre), e.attempt(r, r2, "binary", low, masks)
                spread, lost = sqrt((h + 1) * 1200 ** 2 + CO.noise(h + 1, r, r2) ** 2), core["cut"] + 16
                window, hint = (1 - (32 * 196 + lost) / Q) ** 1536, hints(round(spread, -2), round(196 + lost / 32, -1))[0]
                bits, miss, wrong = SV["coarse"](T, round(1 - window ** (1 / 1536), 6), *SV["PLAN"][T, stages])
                alive, ran = 1.0, 0.0
                for _ in range(blocks):
                    ran, alive = ran + alive, alive * (1 - miss) ** (1536 / blocks)
                for k in key["scales"]:
                    if only and (b, r, r2, pre, low, k) != only:
                        continue
                    step = k * Q / 2 ** 17
                    sigma, B, circle = sqrt(step ** 2 * (9 + (h + 1) * SC["SD2"]) + (h + 1) * 32 * 1183 ** 2), key["nu"] / (3 * step), 2 ** 17 / (9 * step)
                    test, fit = exp(-SC["LEVEL"] * B) * (1 - exp(-circle / 64)) * 64 / circle, (1 - 2 * ndtr(-(2 ** 19 - 196) / sigma)) ** 1280 * hint
                    a = 1 / (0.985 * window * (1 - wrong) ** 1536 * test * fit)
                    goes, calls, tries = a * 0.985 * alive, 1 / (test * fit), a / (1 - (h + 1) * 1536 / Q)
                    cores, per, no = a * 0.985 * ran / blocks + tries - a, tries / size, SC["nonce"](e, 17)
                    used, nb, kb = goes * 8 / 7, nonces, kits      # an eighth of a pool is left over
                    if fill:      # nonces and kits fill whole rows of slots, and nonces a whole number of batches
                        tries, cores, calls, per, used = size, size, SC["whole"](e, size), 1, SC["whole"](e, kits)
                        nb, kb = calls / ceil(calls / nonces), used
                    fx = e.batch(1536 * (core["rows"] * cores + att["rows"] * tries) / per, 1536 * core["leaves"] * cores / per)
                    stock, pool = SC["batch"](e, 1280 * no["rows"] * nb, 17, 1280 * (6 * nb + 1)), SC["batch"](e, SC["KIT"]["gates"] * kb, 41, 41 * kb)
                    kit, f = (SC["KIT"]["gates"] + SC["KIT"]["lifts"]) / 8, copy.copy(e)
                    f.T = M
                    up, down, secs = f.total([(core, cores, 1536), (dict(att, signer=r * one), tries, 1536), (no, calls, 1280)], 0, fx, per)
                    up += (calls / nb * stock["sent"] + used * (kit * e.show * e.win / M + pool["sent"] / kb)) / 1e3
                    down += (calls / nb * stock["down"] + used * (kit + pool["down"] / kb)) / 1e3
                    secs += (used * (SC["KIT"]["gates"] + SC["KIT"]["drawn"] + 560 * (T + 1)) * e.keys + calls / nb * stock["stream"] + used / kb * pool["stream"]) / CO.AES
                    hand = one * (cores * 4416 + tries * (768 + 3680) + calls * 1568 + used * (7 + 70 * (T + 1) + 784 / kb)) \
                        + two * (tries * T * SV["PAIR"] + calls * 256 * 37 + used * (64 * 33 + 37 + 70 * T + 130 * 37 / kb)) + per * (64 + 32 * T) * 3
                    sent = tries * (seed + (64 + 32 * M) * 2 / size) + a * 0.985 * ran / blocks * 192 * bits + goes * (192 * (23 - bits) + 7) + calls * (70 + T * (70 + SV["PAIR"]) + seed + (not late) * 3680)
                    got = tries * (105 + 768 + 64) + a * 0.985 * ran / blocks * 192 * (stages - 1) + calls * (4416 + 1920 + 200)
                    out.append((up + hand / 1e3, sent / 1e3, a * (1 + 0.985 * ran * stages) + goes + 2 * calls, down, secs, got / 1e3, hand / 1e3, a, cores, calls, goes, (b, r, r2, pre, low, k)))
    return min(out, key=lambda x: x[0] + 2 * x[1])


print("2. Serac beside outside helpers (estimate): helper sent/received, of it the hand-off, core-seconds; signer sent at T = 3 and 17, received, rounds; attempts, cores, nonces, kits; b, r, r2, groups, k")
SV["PLAN"].update({(3, 1): ((23,), 0), (17, 1): ((23,), 0)})
FOUR = [(*ENGINES[i], n) for i, n in ((0, 36), (1, 36), (7, 35), (10, 36))]
for name, e, n in FOUR:
    for stages, blocks in ((1, 1), (2, 1), (2, 2)):
        x, y = serac(e, 3, stages, blocks, nonces=n), serac(e, 17, stages, blocks, nonces=n)
        print("  ", name, "|", stages, "stages,", blocks, "blocks | %.0f/%.0f, %.0f, %.2g s; %.1f, %.1f, %.0f, %.1f; %.2f, %.2f, %.2f, %.2f" % (y[0], y[3], y[6], y[4], x[1], y[1], y[5], y[2], *y[7:11]), y[11], flush=True)
two = lambda **k: [serac(e, 17, 2, 1, **dict(dict(nonces=n), **k)) for _, e, n in FOUR]
base = two()
fill = [serac(e, 17, 2, 1, nonces=n, fill=True, only=x[11]) for (_, e, n), x in zip(FOUR, base)]
check("each fill keeps the profile of its row", [x[11] for x in fill] == [x[11] for x in base])
check("control: a fill that searches again leaves it, and sends %s kB less" % [round(x[0] - y[0]) for x, y in zip(fill, two(fill=True))], [x[11] for x in two(fill=True)] != [x[11] for x in base])
print("   two stages: batches of 32", [round(x[0]) for x in two(size=32, nonces=10, kits=32)], "; one fixed R and panel", [round(x[0]) for x in two(fixed=True)], "; the response from the signers", ["%.1f" % x[1] for x in two(late=False)],
      "; fill, MB sent", ["%.2f" % (x[0] / 1e3) for x in fill])

print("3. Rivals for 17 signers, in the same four columns (estimates)")
Seeds = SE["Cores"]
rows = [min((x for x in SC["rows"](e, False, nonces=n, tops=("binary",)) if x["rounds"] <= 8.2), key=lambda x: x["all"]) for e, n in ((Seeds(3, 1, 3), 32), (Slots(4, 1, 3, 2), 32), (Slots(13, 4, 9, 5), 35), (Slots(25, 8, 17, 9), 36))]
print("   servers that hold the key and run Serac on approvals, mean over servers:", ["%.0f at %.1f" % (1e3 * x["all"] / M, x["rounds"]) for x, M in zip(rows, (3, 4, 13, 25))], flush=True)
PC, LD, NU = part("seed_plain_costs.py", 'print("1. f + 1'), part("seed_leaders_costs.py", 'print("1. Controls'), SC["NU"]
PL = PC["PL"]
PC["PK"]["FAM"][4, 1, 2] = PK["FAM"][4, 1, 2]
rows = [PL.best(PC["PK"]["Slots"](M, f, f + 1, k) if k > 1 else PC["SE"]["variant"](PC["SE"]["Cores"], M, f, f + 1), 1, 65.6, among=M) for M, f, k in ((3, 1, 1), (4, 1, 2), (13, 4, 5), (25, 8, 9))]
print("   servers on cores with the hash left alone, in turns, one stage:", ["%.0f at %.1f" % (x[0], x[3]) for x in rows], flush=True)
PC["PK"]["FAM"].update(PK["FAM"])


def added(M, f, k, fold):
    """kB sent, kB received and seconds by which a batch differs from one with the reader's fold of residues, here and in seed_plain_costs.py."""
    e, p = (Slots(M, f, f + 1, k), PC["PK"]["Slots"](M, f, f + 1, k)) if k > 1 else (seeds(M, f), PC["SE"]["variant"](PC["SE"]["Cores"], M, f, f + 1, flat=M > 3 * f))
    par, x = (19, 17, 15, SV["groups"](e, 15)[0], e.matrices()[0], 180, 2, 18, 3), []
    for SV["FOLD"] in (fold, lambda e, rows, old: old, residues):
        x.append(SV["batch"](e, *par, 32, 32, 32, M)[0])
    y, z = PC["price"](p, *par, 3), PC["old_price"](p, *par, 3)
    return all(abs(a - b - (c - d) * 32 / (y[4] + 1)) < 1e-6 * max(1, a) for a, b, c, d in zip(x[0], x[1], y, z))


CELLS, bytes_alone = ((13, 4, 1), (13, 4, 5), (13, 6, 1), (17, 8, 1), (25, 8, 9)), lambda e, rows, old: (lambda s: (s, s, 8 * s * e.keys))(residues(e, rows, old)[0])
check("the check of residues adds to a batch what seed_plain_costs.py adds, in bytes sent and received and in seconds", all(added(*c, residues) for c in CELLS))
check("control: priced from the bytes sent alone it does not, in any of these settings", not any(added(*c, bytes_alone) for c in CELLS))


SV["SIZE"] = 128
print("   section 1 in batches of 128:", [round(SV["search"](e, 17, 2, 1)[0]) for _, e, _ in FOUR], flush=True)
SV["SIZE"] = 32
print("   section 1, the first batch of 32, MB sent/received, core-minutes:", ["%.2f/%.1f, %.0f" % (x[0] / 1e3, x[4] / 1e3, x[5] / 60) for x in (SV["search"](e, 17, 2, 1, more=dict(first=True)) for _, e, _ in FOUR)], flush=True)

sys.exit(1 if bad else 0)
