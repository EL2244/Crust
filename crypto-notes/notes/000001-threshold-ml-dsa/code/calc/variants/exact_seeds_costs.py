"""Costs of the exact signer on seeds (proofs/yedoma.md): bytes, rounds, work and storage per signature.

Run:  python3 exact_seeds_costs.py              (under a minute)
Gates come from _exact_gates.py and the price of a batch from seed_engine_costs.py, with the ring modulo p and its ties added.
Bytes are for the busiest party, with dealers in turns. Work is an estimate in the units of the engine's script. Rows on dealt values are estimates.
"""
import sys
from collections import Counter
from itertools import combinations
from math import ceil, comb, log2, prod
from pathlib import Path

import numpy as np

import _cores as CO
from _exact_gates import CODES, KEEP_Q, columns, key_counts, part_counts, place_counts

HERE, Q, G, bad = Path(__file__).resolve().parent, 8380417, 523776, []
EB, EP, EQ, TP = 32, 32.5, 32, 0.5e-6            # bytes of an element of GF(2^256), F_(p^26), F_(q^11); seconds for a product in F_(p^26) (estimate)
MAIN, LIKE = (26, 17, 15, 77), {(4, 1): (3, 1), (7, 2): (5, 2), (13, 4): (9, 4)}      # slots and level of caps; settings that use the code of a smaller group
COVERS = {2: 3, 3: 11, 5: 102, 9: 6380}          # most keys for covers at a party (seed_packed_costs.py; four parties hold three sets of three)
low, zed = (16 * 523383 / Q) ** 1536, (1048183 / 2 ** 20) ** 1280


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    exec((HERE / name).read_text().split(mark)[0], space)
    return space


SE, DE = part("seed_engine_costs.py", 'print("1. Controls")'), part("seed_dealt_costs.py", 'print("1. Table 1')
blocks, values = SE["blocks"], SE["values"]

# ---- hints: the share of passes with over 55, and the share at which the band opens
rng = np.random.default_rng(1); E0 = np.zeros((600, 1536))
for i in range(600):
    t0 = rng.integers(-4095, 4097, (6, 256)); ext = np.concatenate([-t0, t0], 1)
    E0[i] = np.abs(sum(s * ext[:, 256 - p:512 - p] for p, s in zip(rng.choice(256, 49, replace=False), rng.choice([-1, 1], 49)))).ravel()


def over(pr):
    d = np.zeros((len(pr), 56)); d[:, 0] = 1
    for j in range(1536):
        x = pr[:, j:j + 1]; d[:, 1:] = d[:, 1:] * (1 - x) + d[:, :-1] * x; d[:, 0] *= 1 - pr[:, j]
    return 1 - d.sum(1).mean()


def band(parts, W=1024):
    R, live, m = parts * (W - 1), np.maximum(E0 - 197, 0), np.ones(1)
    for _ in range(parts): m = np.convolve(m, np.ones(W) / W)
    grid = np.arange(0, 2 * R + 2, 64); part_ = np.array([np.dot(m, np.maximum(g - np.arange(R + 1), 0)) for g in grid])
    sure, may = np.where(live > R, live - R / 2, np.interp(live, grid, part_)) / 523383, (live + R / 2 * (live > 0)) / 523383
    return over(may) - over(sure), (may - sure).sum(1).mean() + 3


MISS = over(np.maximum(E0 - 197, 0) / 523383)
BAND = {f: band(f + 1) for f in (1, 2, 4, 6, 8, 12)}


def wave(k):
    """k attempts at once. Per signature: attempts, tests of z, and waves that end at the low test, at z and at the count."""
    ok, none, noz = 1 - (1 - low * zed * (1 - MISS)) ** k, (1 - low) ** k, (1 - low * zed) ** k
    return k / ok, k * low / ok, none / ok, (noz - none) / ok, (1 - noz) / ok


def parts_of(J, reuse): return [(1536, J[0])] + ([(768, J[1]), (512, J[2])] if reuse else [(1280, J[1])])


def load(code, J, reuse, a, y):
    """Places per signature, by kind. 'numbers' counts what dealers enter, modulo q and modulo p."""
    pc, t = place_counts(*code), Counter()
    def add(x, n):
        for k in ("kept", "open1", "open2", "prod_p", "open_q", "in_q", "in_p", "products"): t[k] += n * x.get(k, 0)
    add(pc["rounding"], 1536 * a)
    for n, j in parts_of(J, reuse):
        u, x = y if n == 768 else a, part_counts(*code, n, j, J[-1])
        if n != 1536: add(pc["nonce"], n * u); t["lines"] += n * u / KEEP_Q
        add(x["fetch"], u); add(x["masks"], u); t["kept"] += u * x["sort"]["kept"]; t["products"] += u * x["sort"]["rows"]; t["joined"] += u * x["sort"]["products"]
    return t


def batch(M, f, products, leaves, prod_p, flat, k=1, more=True, rows_q=None):
    """The engine's batch. more: the ring modulo p with its folds, Open and Verdict, and 20 sums modulo p in each list.
    rows_q: there are rows modulo q, which holds for codes with no leaders and for key generation."""
    x = SE["batch"](M, f, int(products), leaves + more * 31 * 20 * M, flat=flat)
    keys, b = comb(M - 1, f), [] if flat or not more else blocks(int(prod_p), x["levels"])
    up = more * (128 + EP * (values(b) * (2 * f + 1) / M + (not flat) * (f + 1) / M + M - 1))
    down = more * (128 * (M - 1) + EP * (values(b) + (not flat) + 1))
    # Each target has a blind in each slot for the rows of each ring, for the ties modulo p and modulo q, and for Open. A byte of residues takes 1.6 bytes of stream.
    blinds = k * ((2 - flat) * EB + 1.6 * ((3 - flat) * EP + (1 + (not led(M, f) if rows_q is None else rows_q)) * EQ)) - ((2 - flat) * EB + EQ)      # less those that the engine's script counts
    st = more * 8 * (128 * ((M - 1) * comb(M - 2, f) + keys) + (1.6 * EP * values(b) + M * blinds) * keys)
    return dict(up=x["sent"] + up, down=x["down"] + down, secs=(x["stream"] + st) / CO.AES + x["secs"] + more * prod_p * TP * (0.2 if flat else 2.5), rounds=2 + (1 if flat else x["levels"] + 2))


def after(T, N, f, J, reuse, k=1, flat=False, slots=1, approve=False, packed=False):
    """Bytes sent and received, rounds and core-seconds after the message. N holders fix the number of seeds. packed: Low and Release too."""
    a, y, e1, e2, e3 = wave(k)
    share, mean = BAND[f]
    rows = [(j, n >> (6 if n in (1536, 1280) else 5), 64 if n in (1536, 1280) else 32) for n, j in parts_of(J, reuse)]      # slots, values left, length of the first factor
    fetch = lambda ps, s: sum(ceil(j / s) * h for j, h, _ in ps) * 10 / 8
    jw, jy, half = rows[0][0], sum(j for j, _, _ in rows[1:]), (f + 1) / T
    up = a * ((768 / slots if slots > 1 else 768 * half) if approve else 768) + (a * jw + y * jy) * 11 / 8 + 32 * (T - 1) * approve
    down, drawn = a * 768 + (a * jw + y * jy) * 11 / 8 + 32 * approve, 0.0
    def send(times, size, sent, mask=True):
        nonlocal up, down, drawn
        up += times * sent; down += times * size; drawn += times * size * mask
    cut = EB - EB / 1.6      # drawn counts 1.6 bytes of stream for a byte of residues, and an element in bits takes its bytes flat
    def verdict(times, size, bits=True):
        nonlocal up, down, drawn
        up += times * size * (T - 1); down += times * size; drawn += times * (size - bits * cut) * T * slots
    pp, pb = sum(j * h + b for j, h, b in rows), 3 * (jw + jy)
    if flat:
        pan = lambda ps: fetch(ps, slots)
        send(y, fetch(rows[:1], 1), pan(rows[:1]))
        if k == 1: verdict(y, EP + EB); send(e3, fetch(rows[1:], 1), pan(rows[1:])); verdict(e3, EP + EB + EQ)
        else: send(y, fetch(rows[1:], 1), pan(rows[1:])); verdict(e3, EP + EB); verdict(e3, EQ, False)      # check 1 follows the choice and covers all rows
        r, labels, work, early = (3, 5, 8 + (k > 1)), 2 * y + 2 * e3, 0.2, 0.2 * (jw * rows[0][1] + rows[0][2])      # early: products of check 1 that run beside the last Mark
    else:
        bp, bb = blocks(pp, 4), blocks(pb, 3)
        send(a, fetch(rows[:1], 1), fetch(rows[:1], slots)); send(y, fetch(rows[1:], 1), fetch(rows[1:], slots))
        for times, size in ((e3, values(bp) * EP + values(bb) * EB), ((y - e3) * (k == 1), (2 * bp[0] - 2) * EP)): send(times, size, size)
        send(e3, EP + EB, EP + EB); verdict(e3, EP + EB); drawn += e3 * ((EP + EB) * T - cut * (values(bb) + 1 + T)); verdict(e3, EQ, False)
        r, labels, work, early = (4, 7, 15 + (k > 1)), a + 2 * e3, 2.5, 1.5 * pp * (1 - 1 / bp[0])      # the first level, before its coin
    send(e3, 4416, 4416 * (1 / slots if packed else half), False); send(e3 * share, mean * 23 / 8, mean * 23 / 8 * half, False); verdict(e3 * share, EQ, False)
    up += 3680 * (1 / slots if packed else half)
    keys = comb(N - 1, f)
    secs = 8 * 1.6 * drawn * keys / CO.AES + (labels + share) * keys * SE["LABEL"] + e3 * (pp * TP * work + 1536 * 121e-9) + (k == 1) * (y - e3) * early * TP
    return dict(up=up, down=down, secs=secs, rounds=e1 * r[0] + e2 * r[1] + e3 * (r[2] + 2 * share) - (e3 - 1) + approve, pp=pp, pb=pb)


def led(M, f): return bool(CODES.get(LIKE.get((M, f), (M, f)), {}).get("set"))


def ahead(M, f, t, gates, slots, everywhere=False):
    """Bytes sent and received and core-seconds for places with the counts t. With slots, inputs and residues are added up in slot 1 and in one more.
    everywhere: y and the gate are held in all slots."""
    two, one = ((2 * f + 1) / M, (f + 1) / M) if slots == 1 else (1 / slots, 1 / slots)
    ins, keys = t["in_q"] + t["in_p"], comb(M - 1, f)
    known = ((M - 1) * comb(M - 2, f) + keys) / M      # seeds under a value that one party knows, in the mean: its owner reads all that it holds
    up = two * (t["kept"] + t["open2"] + 10 * t["prod_p"] + 23 * t["prod_q"]) + one * (t["open1"] + 23 * t["open_q"]) + ins / M + gates * 1536 * 23 * (f + 1) / M
    down = t["kept"] + t["open2"] + t["open1"] + 10 * t["prod_p"] + 23 * (t["open_q"] + t["prod_q"]) + ins * (M - 1) / M + gates * 1536 * 23
    # The families of leaders are disjoint, so each seed gives one piece for a line or a bit of a gate. With leaders the rounding has no source.
    drawn = (40 * t["lines"] + 1.6 * t["in_p"] / f) * keys if led(M, f) else (t["in_q"] * 40 / 23 + t["in_p"] * 1.6) * known
    st = (t["kept"] + 16 * t["prod_p"] + 80 * t["prod_q"]) * (keys + COVERS.get(slots, 0) / slots) + (ins * known + drawn) * (1.5 if slots > 1 else 1) + gates * 1536 * (40 * keys + 10 * keys)
    if everywhere: st += (slots - 1) * 40 * (t["lines"] * (keys if led(M, f) else t["in_q"] / 23 / (t["lines"] + 1536 * wave(1)[0]) * known) + gates * 1536 * keys)
    return up / 8, down / 8, st / CO.AES + (t["products"] + t["joined"]) / CO.GF + t["joined"] * 0.2 * SE["T256"]


def row(M, f, T=None, slots=1, K=32, J=MAIN, reuse=True, k=1, approve=False, packed=False, parts=False):
    T, code = T or M, LIKE.get((M, f), (M, f))
    a, y, _, _, e3 = wave(k)
    K = ceil(K / slots) * slots
    t, s = load(code, J, reuse, a, y), K / a                     # s: signatures that a batch serves
    u, d, w = ahead(M, f, t, e3, slots, packed)
    b = batch(M, f, t["products"] * s, (t["in_q"] + t["in_p"] + e3 * 1536 * 10 * f) * s, t["prod_p"] * s, M > 3 * f, slots)
    p = after(T, M, f, J, reuse, k, T > 3 * f, slots if T == M else 1, approve, packed)
    pc = place_counts(*code); last = pc["rounding"]["open_q"] + pc["rounding"]["flag"] + part_counts(*code, 1536, J[0], J[-1])["rounds"]
    # with parts made ahead, flags of new parts follow their opened tops by four rounds
    out = dict(up=(u + b["up"] / s + p["up"]) / 1e3, down=(d + b["down"] / s + p["down"]) / 1e3, post=p["up"] / 1e3, postdown=p["down"] / 1e3, rounds=p["rounds"], secs=w + b["secs"] / s + p["secs"],
               ahead=b["rounds"] + pc["nonce"]["top"] + last, split=b["rounds"] + max(last, pc["nonce"]["top"] + 4 + part_counts(*code, *parts_of(J, reuse)[1], J[-1])["rounds"]), batch=b["up"] / s / 1e3, gate=e3 * 4.416 * (f + 1) / M, pp=p["pp"], pb=p["pb"], t=t)
    return out


def first(M, f, slots, K, gates=2):
    """A batch of K attempts with all parts new and this number of gates, and one signature."""
    code, K = LIKE.get((M, f), (M, f)), ceil(K / slots) * slots
    t = load(code, MAIN, True, K, K); u = ahead(M, f, t, gates, slots)[0]
    b = batch(M, f, t["products"], t["in_q"] + t["in_p"] + gates * 15360 * f, t["prod_p"], M > 3 * f, slots)
    return (u + b["up"] + after(M, M, f, MAIN, True, 1, M > 3 * f, slots, slots > 1)["up"]) / 1e3, 1 - (1 - 1 / wave(1)[0]) ** K


def pool_gates(K): return ceil(K / 4) + K // 12      # gates for a pool of K attempts, by the rule of the build in these settings (code/yedoma/src/coordinator.rs)


def filling(M, f, slots, gates=None):
    """The batch of 32 that fills the pool, with the gates of the build and no signature."""
    K = ceil(32 / slots) * slots
    return first(M, f, slots, K, gates or pool_gates(K))[0] - after(M, M, f, MAIN, True, 1, M > 3 * f, slots, slots > 1)["up"] / 1e3


def keygen(M, f, slots):
    t = Counter({k: 2816 * v for k, v in key_counts(*LIKE.get((M, f), (M, f))).items()}); t["open_q"] += 1536; t["open1"] += 256; t["lines"] = t["in_q"] / 23 / f
    u, _, w = ahead(M, f, t, 0, 1)                                # unpacked, and each lasting wire kept once more in each slot
    b = batch(M, f, t["products"], t["in_q"] + t["in_p"], 1, M > 3 * f, rows_q=True)
    return (u + b["up"] + (slots > 1) * 2816 * 33 / 8 + (M <= 3 * f) * 70 * EQ) / 1e3, w + b["secs"]


def dealt(M, f, g, k=1, K=32):
    """An estimate on keys of g parties, with k wires to a polynomial. Dealers own their bits, residues come from exact sums, masks are dealt."""
    a, y, _, _, e3 = wave(1)
    out, D = M - f, f + k - 1
    tg, tq = (M - D - g) / (g - 1), (M - f - g) / (g - 1)
    own = (5 * tg + 2 * k) / (3 * k)
    gate, res = (1 if k == 1 else 5 / (3 * k) * (1 + (k - 1) / (g - 1) / out * ((M, f) != (25, 8)))) + own / out, (2 * f + 1) / M + tq / out
    t, m = load((M, f), MAIN, True, a, y), CODES[M, f]
    send = sum(1 for c in columns(m) if c[0]) / M                 # dealers of a line, as a share of all parties
    linesp = t["in_p"] / 10 / (len(columns(m)) / m["k"])
    bits = gate * t["kept"] + t["open1"] * ((f + 1) / M if k == 1 else 1 / 3) + 10 * res * t["prod_p"] + (t["in_q"] + t["in_p"]) * own / M + 23 * 1536 * a / M
    bits += 23 * send * (1536 * a + t["lines"]) + 23 * tq / out * t["lines"] + 10 * (send + tq / out) * linesp + e3 * 1536 * (10 * (f + 1) * tg / k / M + 23 * ((f + 1) / M + tq / out))
    s = K / a; leaves = (t["in_q"] + t["in_p"] + e3 * 15360 * (f + 1)) * s
    if k == 1: fixed = sum(DE["batch"](M, f, g, 2 * t["products"] * s / 3, 0, leaves, 8, 23, 0)[0].values())
    else:
        d = ceil(log2(leaves / M + 600)); lv = values(blocks(int(2 * t["products"] * s / 15)))
        fixed = 96 + 160 * (M - 1) + 32.5 * (lv * (1 + tq / out) + 30) + (d * (d + 1) * 32.5 + 100) * (1 + tg / k) + 3000
    fixed += EP * (values(blocks(int(t["prod_p"] * s))) + 4) * res + 128 * (1 + tq)
    p = after(M, M, f, MAIN, True, 1, False)
    masks = (a * 780 + y * 810 + e3 * 2600) * tq / out + e3 * (2 + BAND[f][0]) * (64 * (M - 1) + 300) - e3 * (EP + EB + EQ * (1 + BAND[f][0])) * (M - 1)      # lists and echoes in place of blinds
    return (bits / 8 + fixed / s + p["up"] + masks) / 1e3


if __name__ == "__main__":
    a, y, e1, e2, e3 = wave(1)
    print("Controls")
    x = batch(17, 8, 6.0e6, 32 * 1536 * 23 * 6.33, 0, False, more=False)
    check("with no ring modulo p the batch is the engine's: %.1f kB sent and %.0f received among 17 (printed 17.0 and 201)" % (x["up"] / 1e3, x["down"] / 1e3), round(x["up"] / 1e3, 1) == 17.0 and round(x["down"] / 1e3) == 201)
    check("%.2f attempts, %.2f tests of z, %.2f%% of passes over 55 hints" % (a, y, 100 * MISS), abs(a - 5.14) < 0.01 and abs(y - 1.62) < 0.01 and abs(MISS - 0.0038) < 0.0005)
    t = load((17, 8), MAIN, True, 1, 0.316); u = ahead(17, 8, t, 0, 1)[0] * 8 / 1e3
    check("one attempt among 17 takes %.1f kbit (406.5 in the script for the gates)" % u, abs(u - 406.5) < 0.2)
    e = CO.Engine(25, 8, 25); c = e.core(18, next(m for m in e.matrices() if m["k"] == 6), "ring", 5)
    z = Counter(kept=1536 * c["show"], in_q=1536 * c["deal"]); u, v = (ahead(25, 8, z, 0, s)[0] / 1e3 for s in (9, 5))
    check("a core of the file on cores, priced here on nine slots, takes %.1f kB (printed 3.1), and not on five (%.1f)" % (u, v), round(u, 1) == 3.1 != round(v, 1))
    u, v = ahead(9, 4, Counter(in_q=23), 0, 1)[2] * CO.AES / 63, sum(j not in U and o not in U for U in combinations(range(9), 4) for j in range(9) for o in range(9)) / 81
    check("a value that one of nine parties knows lies on %.1f seeds of a party in the mean, as a list of the sets gives (%.1f), and not on the 35 of the other parties" % (u, v), abs(u - v) < 1e-9 < abs(v - 35))
    got, two, runs = *[[filling(M, f, 1, g) for M, f in ((3, 1), (5, 2), (9, 4), (17, 8))] for g in (None, 2)], (983, 1319, 1730, 2041)
    check("the batch that fills the pool among 3, 5, 9 and 17 takes %s kB, within 1%% of the stored runs (983, 1319, 1730 and 2041), and with two gates %s, which are not" % ([round(x) for x in got], [round(x) for x in two]),
          all(abs(x / y - 1) < 0.01 for x, y in zip(got, runs)) and not any(abs(x / y - 1) < 0.01 for x, y in zip(two, runs)))
    print("share of passes at which the band opens, and its mean size then:", {f: "%.3f, %.0f" % v for f, v in BAND.items()})
    r = row(17, 8); print("products in check 1: %d modulo p, %d in bits; parts among 17 in kB:" % (r["pp"], r["pb"]), "batch %.1f, gate %.1f, after the message %.1f" % (r["batch"], r["gate"], r["post"]))

    line = lambda r: "%.0f; %.0f | %.1f; %.1f | %.1f | %d, %d | %.2g" % (r["up"], r["down"], r["post"], r["postdown"], r["rounds"], r["ahead"], r["split"], r["secs"])
    head = "kB sent; received | of it after the message | rounds after it | rounds of a batch, with nonces a batch ahead | core-seconds"
    print("\nTable 3. All seeds, 2f + 1 online:", head)
    FULL, SPARE = ((3, 1), (5, 2), (9, 4), (13, 6), (17, 8), (25, 12)), ((4, 1, 2), (7, 2, 3), (13, 4, 5), (25, 8, 9))
    for M, f in FULL:
        print((M, f), line(row(M, f)), "| batches of 128 %.0f | no reuse %.0f | 4 at once %.0f in %.1f, 8 at once %.0f in %.1f | slots for 2^-83 %.0f, for 2^-129 %.0f" % (
            row(M, f, K=128)["up"], row(M, f, J=(26, 20, 77), reuse=False)["up"], *[row(M, f, k=k)[x] for k in (4, 8) for x in ("up", "rounds")], row(M, f, J=(30, 19, 17, 89))["up"], row(M, f, J=(40, 27, 25, 136))["up"]))
    print("\nTable 4. Slots on all seeds, all online, with a round of approval:", head)
    for M, f, s in SPARE:
        o = dict(slots=s, approve=True)
        print((M, f, s), line(row(M, f, **o)), "| batches of 128 %.0f | no reuse %.0f | 4 at once %.0f in %.1f, 8 at once %.0f in %.1f | slots for 2^-83 %.0f, for 2^-129 %.0f | no approval %.0f in %.1f | Low and Release packed %.0f, %.2g s" % (
            row(M, f, K=128, **o)["up"], row(M, f, J=(26, 20, 77), reuse=False, **o)["up"], *[row(M, f, k=k, **o)[x] for k in (4, 8) for x in ("up", "rounds")], row(M, f, J=(30, 19, 17, 89), **o)["up"], row(M, f, J=(40, 27, 25, 136), **o)["up"],
            *[row(M, f, slots=s)[x] for x in ("up", "rounds")], *[row(M, f, packed=True, **o)[x] for x in ("up", "secs")]))
    print("25 prepare on nine slots and 17 are online:", line(row(25, 8, 17, 9)), "| 8 at once %.0f in %.1f" % tuple(row(25, 8, 17, 9, k=8)[x] for x in ("up", "rounds")))
    print("parts among 25 on nine slots: batch %.1f, gate %.1f, after the message %.1f" % tuple(row(25, 8, slots=9, approve=True)[x] for x in ("batch", "gate", "post")))

    print("\nOnce: seeds at a party, kB that they take, kB sent in their set-up | key generation apart from the set-up, kB and core-seconds | a first signature from 8 attempts, its chance | a first batch of 32 | kB of memory for one ready attempt; for the shares of the key")
    for M, f, s in [x + (1,) for x in FULL] + list(SPARE):
        w = 8 if s + M > 32 else 5
        mem = (1280 * 23 + 6144 * w + 10 * (26 * (24 + 64 + 1) + 17 * (24 + 32 + 1) + 15 * (16 + 32 + 1)) + 58 * 67 * w + led(M, f) * (f + 1) * 768 * 23) / 8e3
        print((M, f, s), comb(M - 1, f), "%.1f, %.1f | %.0f, %.2g | %.0f, %.2f | %.0f | %.0f; key %.1f" % (comb(M - 1, f) * 0.032, (comb(M, f) * (M - f - 2) * 32 / M + 64 + 32 * (M - 1)) / 1e3, *keygen(M, f, s), *first(M, f, s, 8), filling(M, f, s), mem, 2816 * (23 + 10 * s) / 8e3))

    print("\nTable 5. Estimates on keys of 7, 5, 3 and 2 parties, kB sent")
    print("25, f = 12:", ["%.0f" % dealt(25, 12, g) for g in (7, 5, 3, 2)], "; 17, f = 8, keys of 5, 3, 2:", ["%.0f" % dealt(17, 8, g) for g in (5, 3, 2)])
    print("25, f = 8, five wires to a polynomial, keys of 5, 3, 2:", ["%.0f" % dealt(25, 8, g, 5, 30) for g in (5, 3, 2)])

    print("\nVariants among 17, kB beside the main row (estimates)")
    built = a * (26 + 15) + y * 17
    print("keys contracted once ahead for the low part: +%.0f, %.1f rounds less" % (a * 26 * (2560 - 240) / 8e3, a))
    print("three digits for a place of the low part: %.1f, %.1f rounds more" % (a * 26 * (627 + 550 - 1058 - 250) / 8e3, a))
    for lam in (128, 192):
        rot, mac, tab, hint, sign = built * 5400 / 8e3, (a + y) * 257 * lam / 8e3, 58 * 73 * lam / 8e3, 1536 * lam / 8e3, a * 0.81 + 4.4 + 3.7 + 1.5
        print("helpers asleep, keys of %d bits: +%.0f, in all %.0f; a signer sends %.0f after the message; three servers %.0f" % (lam, rot + mac + tab + hint + sign - r["post"], r["up"] + rot + mac + tab + hint + sign - r["post"], sign, row(3, 1)["up"] - row(3, 1)["post"] + rot + mac + tab + hint))
    print("garbled labels for two rounds: +%.1f MB" % ((a * 58 * 9 * 62 * 200 + built * 5400) / 8e6))
    sys.exit(1 if bad else 0)
