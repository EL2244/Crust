"""Costs of names and robust signing for the standard's tests on seeds: bytes, rounds, work and storage.

Run:  python3 names_costs.py              (about a minute)
Counts of gates come from exact_seeds_costs.py. N = 3f + 1 holders keep all seeds, M of them prepare on M - 2f slots, and T of these are online.
Bytes are for the busiest party, with dealers and panels in turns. Work is an estimate in the units of the engine's script.
"""
import subprocess
import sys
import tempfile
from itertools import combinations
from math import ceil, comb, log, log2
from pathlib import Path

import _cores as CO
import _exact_gates as GA
import exact_seeds_costs as EX

HERE, bad = Path(__file__).resolve().parent, []
SE, blocks, values, EB, EP, EQ, TP = EX.SE, EX.blocks, EX.values, EX.EB, EX.EP, EX.EQ, EX.TP
LABEL, T256, AES = SE["LABEL"], SE["T256"], CO.AES
SIG, MP, MQ = 4627, 0.15e-9, 0.5e-9          # bytes of an ML-DSA-87 signature; seconds for a multiply-add modulo p and modulo q on vector code (estimates)
NEW = {(11, 5): (5, [(1, 1), (1, 1), (7, 1)]), (13, 6, "two"): (2, [(4, 1), (9, 1), (6, 1)]), (23, 8): (13, [(21, -1), (17, -1), (13, 1)])}      # further circulant codes, two numbers for a line
for k, (s, bins) in NEW.items():
    key = k[:2] if len(k) == 2 else (14, 6)                       # the second code for 13 dealers stands under another key
    GA.CODES[key] = GA.CODES_P[key] = GA.circulant(k[0], k[1], s, [], bins)
for f in (3, 5, 7): EX.BAND[f] = EX.band(f + 1)
A, Y, E1, E2, E3 = EX.wave(1)
PARTS = ((26, 24, 64), (17, 24, 32), (15, 16, 32))                # slots of the test, values left by Fetch, length of its first factor


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def codes(M, f):
    """Codes that serve M dealers beside f cheaters."""
    return [k for k, m in GA.CODES.items() if (k[1] == f if m.get("set") else k[1] >= f and m["dealers"] <= M)]


def family(M, f, k):
    """Keys for covers among M preparers, and the most at one party."""
    if k == 1: return comb(M, 2), M - 1
    g = max(g for g in range(1, M + 1) if M - f > g * (k - 1))
    anchors = [c for i in range(g) for c in combinations(range(i, f + g * (k - 1) + 1, g), k)]
    sets = {tuple(sorted(c + (j,))) for c in anchors for j in range(M) if j not in c}
    return len(sets), max(sum(j in B for B in sets) for j in range(M))
FAM = {}
def held(M, f, k):
    if (M, f, k) not in FAM: FAM[M, f, k] = family(M, f, k)
    return FAM[M, f, k]


def dims(N, f, T, k):
    """Mean number of values that a seed gives for one element of a word among T senders on k slots."""
    return sum(comb(T - 1, u) * comb(N - T, f - u) * max(T - k - u, 0) for u in range(f + 1)) / comb(N - 1, f)


def tally(T, e, reply=True):
    """Commit and reveal with a salt: bytes sent and received."""
    return 64 + e + 32, 64 + reply * (T - 1) * (e + 32)


def ahead(N, M, f, t, gates, k, words=False, led=False):
    """Places of a batch, as in exact_seeds_costs.py, on the seeds of N holders. words: covers and pads come from the seeds."""
    u, d, _ = EX.ahead(M, f, t, gates, k)
    keys = comb(N - 1, f); known = ((M - 1) * comb(N - 2, f) + keys) / M      # seeds under a value that one preparer knows, in the mean: its owner reads all that it holds
    st = (t["kept"] + 16 * t["prod_p"] + 80 * t["prod_q"]) * (keys + (held(M, f, k)[1] / k if k > 1 and not words else 0))
    drawn = (40 * t["lines"] + 1.6 * t["in_p"] / f) * keys if led else (t["in_q"] * 40 / 23 + t["in_p"] * 1.6) * known
    st += ((t["in_q"] + t["in_p"]) * known + drawn) * (1.5 if k > 1 else 1) + gates * 1536 * (40 * keys + 10 * keys)
    if words: st += keys * ((t["kept"] + t["open1"] + t["open2"] + 16 * t["prod_p"] + 40 * t["open_q"]) * dims(N, f, M, k) / k + gates * 1536 * 40 * dims(N, f, f + 1, 1) * (f + 1) / M)
    return u, d, st / AES + (t["products"] + t["joined"]) / CO.GF + t["joined"] * 0.2 * T256


def batch(N, M, f, products, leaves, prod_p, k, robust=True, led=False):
    """One batch beside its places. robust: Join (one ring) and the check (three) are tallies, and a lock follows."""
    flat, keys, known = M > 3 * f, comb(N - 1, f), comb(N - 2, f)
    leaves += 31 * 20 * M
    x = SE["batch"](M, f, int(products), leaves, flat=flat)
    bb = [] if flat else blocks(ceil(products / k) + M * x["d"])      # block counts follow the products in one slot
    bp = [] if flat else blocks(ceil(prod_p / k), len(bb))
    link = SE["tree"](x["d"])[0] * EB + 89 * 9 / 8 + 128
    fold, last = (0, 0) if flat else (values(bb) * EB + values(bp) * EP, (EB + EP) * (k if robust else 1))
    up = 64 + link + 64 * (f + 1) / M + fold * (2 * f + 1) / M + last * (f + 1) / M
    down = 64 * (M - 1) + (M - 1) * link + 64 + fold + last
    st = link * ((M - 1) * known + keys) + (64 + fold + last) * keys
    each = EB + EQ + EP
    if robust:
        for e in (32, each): u, d = tally(M, e); up, down, st = up + u, down + d, st + e * dims(N, f, M, 1) * keys
        up, down, st = up + 96, down + 96 * (M - 1), st + (each * k + (not flat) * (EB + EP) * k) * keys
    else:
        up, down = up + (32 + each) * (M - 1), down + 32 + each
        st += (M * k * ((2 - flat) * EB + 1.6 * ((3 - flat) * EP + (2 - bool(led)) * EQ)) + 0.6 * values(bp) * EP) * keys      # blinds and masks modulo p, as in exact_seeds_costs.py
    secs = 8 * st / AES + x["secs"] + (3 + 4 * robust) * keys * LABEL - x["labels"] + prod_p * TP * (0.2 if flat else 2.5)
    return dict(up=up, down=down, secs=secs, rounds=2 + (1 if flat else len(bb) + 2) + 3 * robust, blocks=dict(bits=bb, p=bp), local=x["secs"] - x["labels"] + prod_p * TP * (0.2 if flat else 2.5))


def after(N, M, T, f, verdict=False, many=1):
    """The run of one signature. verdict: the checks go toward each party under pair pads, with tallies only after a failure. many: attempts at once."""
    A, Y, E1, E2, E3 = EX.wave(many)
    marked = A * (1 - EX.low * EX.zed) + E3 - 1                  # attempts that end with a mark or at the count
    flat, kM, k, keys = T > 3 * f, min(M - 2 * f, f + 1), min(T - 2 * f, f + 1), comb(N - 1, f)
    w, (share, mean), half = 8 if N + f + 1 > 32 else 5, EX.BAND[f], (f + 1) / T
    s = dict(up=0.0, down=0.0, bits=0.0, words=0.0, labels=A, audit=0.0)      # words: the streams that read a digest, with a label for each ring and round
    def send(times, size, slots, rate, mask, parts=None, tag=None):      # a place of 'size' bytes on 'slots' slots, under a word
        sent = size / slots if parts is None else parts
        s["up"] += times * sent; s["down"] += times * size
        s["bits"] += times * 8 * rate * (sent * dims(N, f, T, slots) + mask * size); s["words"] += times * 8 * rate * sent * dims(N, f, T, slots)
        if tag: s[tag] += times * sent
    def test(times, e, wires, audit=False, rings=2):
        u, d = tally(T, e, not audit) if audit or not verdict else (e * (T - 1), e)
        s["up"] += times * u; s["down"] += times * d; s["labels"] += times * (rings if audit or not verdict else 2)
        s["bits"] += times * 8 * 1.3 * e * (wires + dims(N, f, T, 1) if audit or not verdict else wires * T)
        s["words"] += times * 8 * 1.3 * e * dims(N, f, T, 1) * (audit or not verdict)
        if audit: s["audit"] += times * u
    fetch = lambda ps, n: sum(ceil(j / n) * h for j, h, _ in ps) * 10 / 8
    for times, ps in ((A, PARTS[:1]), (Y, PARTS[1:])):
        j = sum(p[0] for p in ps)
        send(times, fetch(ps, 1), k, 1.6, 1, fetch(ps, k)); send(times, j * 10 / 8, 1, 1.6, 0); send(times, j / 8, 1, 1, 0, ceil(j / w) * w / 8)
    send(A, 768, k, 1, 0, ceil(6144 / (w * k)) * w / 8)
    pp = lambda n, m: n * (ceil(624 / kM) + 64) + m * (ceil(648 / kM) + 64)      # products in one slot of the engine, for n low parts and m nonces
    pb = lambda n, m: ceil((78 * n + 96 * m) / kM) + 1
    if flat:
        s["labels"] += 3 * (E1 + E2 + E3) + 2 * (E2 + E3)
        early, e = E2 * (not verdict and many == 1), EP + EB      # commit 1 rides beside the last Mark, so attempts that close there have formed their term of check 1
        s["up"] += early * 64; s["down"] += early * 64; s["labels"] += early * 2
        s["bits"] += early * 8 * 1.3 * e * (kM + dims(N, f, T, 1)); s["words"] += early * 8 * 1.3 * e * dims(N, f, T, 1)
        test(E3, EP + EB, kM); test(E3, EB * (many == 1) + EQ, kM, rings=1 + (many == 1)); test(marked, EP + EB, kM, True)
        r, work, beside = (3, 5, 10 - verdict + (many > 1), 3 - verdict), 0.2 * (A * pp(1, 0) + Y * pp(0, 1) + early * pp(1, 1)) * kM, 2 * marked      # beside: rounds of audits, which run beside the next attempts
    else:
        bp, bb = blocks(pp(1, 1), 4), blocks(pb(1, 1), 3)
        s["labels"] += 4 * (E1 + E2 + E3) + 3 * (E2 + E3) + (len(bp) + len(bb) + 2) * E3 + E2 * (many == 1)      # places, levels and Open, and the level that rides beside the last Mark
        send(E3, values(bp) * EP, 1, 1.6, 1); send(E3, values(bb) * EB, 1, 1, 1); send(E2 * (many == 1), (2 * bp[0] - 2) * EP, 1, 1.6, 1)
        send(E3, kM * (EP + EB), 1, 1.3, 1); test(E3, EP + EB, 2 * kM); test(E3, EQ, 1, rings=1)
        n, m = marked / 5, 5 * Y * (1 - EX.zed) / marked                         # one audit for five refusals
        ap = blocks(int(pp(5, m))); ab = blocks(int(pb(5, m)), len(ap))
        send(n, values(ap) * EP, 1, 1.6, 1, tag="audit"); send(n, values(ab) * EB, 1, 1, 1, tag="audit"); send(n, kM * (EP + EB), 1, 1.3, 1, tag="audit"); test(n, EP + EB, 2 * kM, True)
        s["labels"] += n * (len(ap) + len(ab) + 2)
        r, work, beside = (4, 7, 17 - 2 * verdict + (many > 1), 3 - verdict), 2.5 * (A * pp(1, 0) + Y * pp(0, 1)) * kM, n * (len(ap) + 3)      # levels, Open, commit and reveal
        work += 2 * E2 * (many == 1) * pp(1, 1) * kM      # attempts that close at the last Mark have worked the level beside it, about 2 of the 2.5
    s["up"] += E3 * (4416 + share * mean * 23 / 8) * half + 3680 * half; s["down"] += E3 * (4416 + share * mean * 23 / 8)      # bare points
    test(E3 * share, EQ, 1, rings=1)
    blinds = A if flat else E3 + marked / 5                      # a stream of blinds for each attempt with a check or an audit of its own, or for each audit of five
    secs = s["bits"] * keys / AES + (s["labels"] + blinds) * keys * LABEL + work * TP + E3 * 1536 * 121e-9
    return dict(words=(s["words"] / AES + (s["labels"] - A) * LABEL) * keys, up=s["up"], down=s["down"], secs=secs, audit=s["audit"], beside=beside, rounds=E1 * r[0] + E2 * r[1] + E3 * (r[2] + r[3] * share) - (E3 - 1))


def row(N, f, M=None, T=None, K=32, robust=True, words=False, verdict=False, seeds=None, fresh=False, k=None, many=1):
    """A later signature on the cheapest code, with a twentieth of the bytes received as a tie-break. seeds: the number of holders whose seeds are read. fresh: one batch with all parts new."""
    M = M or N; T = T or M; k = k or min(M - 2 * f, f + 1); H = seeds or N
    K, best = ceil(K / k) * k, None
    A, Y, _, _, E3 = EX.wave(many)
    for code in codes(M, f):
        a, y, g = (K, K, max(K / A, 2 * k)) if fresh else (A, Y, E3)      # a first fill makes two gates for each slot
        t = EX.load(code, EX.MAIN, True, a, y); s = 1 if fresh else K / A
        u, d, w = ahead(H, M, f, t, g, k, words, GA.CODES[code].get("set"))
        b = batch(H, M, f, t["products"] * s, (t["in_q"] + t["in_p"] + g * 15360 * f) * s, t["prod_p"] * s, k, robust, GA.CODES[code].get("set"))
        pc = GA.place_counts(*code); n = b["rounds"] + pc["nonce"]["top"] + pc["rounding"]["open_q"] + pc["rounding"]["flag"] + GA.part_counts(*code, 1536, 26, 77)["rounds"]
        if words: w += n * comb(H - 1, f) * LABEL / s
        p = dict(up=0, down=0, secs=0, rounds=0, audit=0) if fresh else after(H, M, T, f, verdict, many) if robust else EX.after(T, M, f, EX.MAIN, True, 1, T > 3 * f, k if T == M else 1, k > 1 and T == M)
        x = dict(up=(u + b["up"] / s + p["up"]) / 1e3, down=(d + b["down"] / s + p["down"]) / 1e3, post=p["up"] / 1e3, postdown=p["down"] / 1e3, audit=p.get("audit", 0) / 1e3, beside=p.get("beside", 0), rounds=p["rounds"], ahead=n,
                 local=(t["products"] + t["joined"]) / CO.GF + t["joined"] * 0.2 * T256 + b["local"] / s, secs=w + b["secs"] / s + p["secs"], postsecs=p["secs"], words=p.get("words", 0), code=code, k=k, t=t, s=s, b=b)
        if best is None or x["up"] + x["down"] / 20 < best["up"] + best["down"] / 20: best = x
    return best


def account(N, M, T, f, kind, auth=SIG):
    """Accounts of all T members of a run. kind: 'marks' (all rows up to check 1, with its tally) or 'linear' (Release). auth: bytes that vouch for a summary toward one holder.
    Gives kB sent by a member (as prover and as holder), kB received, and seconds for a member and for a holder with no points. A prover folds by two, and its masks are drawn wires.
    Release reads no gate and no word, and a member keeps z in place of y, so it rebuilds y from its seeds as a holder with no points does."""
    flat, kM, k, keys, x = T > 3 * f, min(M - 2 * f, f + 1), min(T - 2 * f, f + 1), comb(N - 1, f), row(N, f, M)
    t, others, one, many = x["t"], (T - 1) * comb(N - 2, f) / keys, dims(N, f, T, 1), dims(N, f, T, k)      # others: provers that hold a seed with the holder, in the mean
    if kind == "linear":
        rings, small, whole = [(EQ, 1)], 0, 0
        per = 1 if GA.CODES[x["code"]].get("set") else t["in_q"] / 23 / (t["lines"] + 1536 * A) * ((M - 1) * comb(N - 2, f) / keys + 1) / M      # values of a seed for a line: one with leaders, else those of the dealers that hold it
        q, p, bits, wp, wb = 1280 / GA.KEEP_Q * per, 0, 0, 0, 0
    else:
        n = 1272 + 128 * kM
        rings, small, whole = [(EP, 2 * n + kM if flat else int(2.15 * n) + 2 * kM), (EB, int(174 * 2.15) + 2 * kM)], flat * 1272, flat * kM      # inputs: residues modulo p, whole elements in each ring
        c, lv = EX.load(x["code"], EX.MAIN, True, 1, 1), 0 if flat else 45 + kM      # whole elements at levels and Open, in each ring
        q, p, bits = 0, c["prod_p"] + c["in_p"] / 10 + 1272 + 26 * (2 * kM + lv), 6144 * 8 + 66 * 58 + 256 * (2 * kM + lv)
        wp, wb = 1272 / k * many + (58 + 26 * (1 + lv)) * one, 768 / k * many + (8 + 32 * (1 + lv)) * one
    lev = [ceil(log2(n + 1)) for _, n in rings]; each = sum(e for e, _ in rings)
    masks = sum(e * (2 * l + 1 + whole) for (e, _), l in zip(rings, lev)) * (kind == "marks")      # levels, x and whole inputs
    up = small * 10 / 8 + masks + (SIG if auth == SIG else auth * (N - 1)) + T * each
    down = 1500 * (kind == "marks") + 300 + T * (auth + 128 + sum(e * ((l + 2) * (kind == "marks") + 1) for (e, _), l in zip(rings, lev)))
    near = keys * ((16 * wp + 8 * wb + T * (16 * small + 8 * 1.3 * masks) + 8 * 1.3 * each * f * T / N) / AES + others * (wp * MP + wb / CO.GF) + T * (small + masks * 0.4) * MP + (((7 if flat else 18) + 2 * T) * (kind == "marks") + len(rings) * f * T / N) * LABEL)      # labels: words of places, levels, Open and tally; masks and veils for each prover and ring
    near += T * (1280 * 121e-9 if kind == "linear" else sum(n * (TP if e == EP else T256) * 2.5 for e, n in rings))      # rows modulo q have no product, so nothing folds
    far = near + keys * ((16 * p + 40 * q + bits) / AES + p * MP + q * MQ + 4 * LABEL)      # with the points rebuilt from seeds
    return up / 1e3, down / 1e3, far if kind == "linear" else near, far


def aes_words(N, T, f):
    """log2 of the term for words from AES over 2^64 signatures: squared blocks for each ring and round, on f + 1 seeds with the fewest members among the senders."""
    flat, k, u = T > 3 * f, min(T - 2 * f, f + 1), max(0, f - (N - T))
    sq = lambda *parts: (sum(size * rate * (T - slots - u) for size, rate, slots in parts) / 16) ** 2      # bytes sent, bytes of stream for a byte, slots
    marked, tally_ = A * (1 - EX.low * EX.zed) + E3 - 1, sq((EP, 1.6, 1)) + sq((EB, 1, 1)) + sq((EQ, 1.7, 1))
    stage = lambda n, j: (sq((n * 1.25 / k, 1.6, k), (j * 1.25, 1.6, 1)) if flat else sq((n * 1.25 / k, 1.6, k)) + sq((j * 1.25, 1.6, 1))) + sq((j / 8, 1, 1))
    total = A * (sq((768 / k, 1, k)) + stage(624, 26)) + Y * stage(648, 32) + (2.3 * E3 + E2 * flat + marked / (1 if flat else 5) + 2 * A / 32) * tally_
    if not flat: total += (E3 + marked / 5) * 5 * (sq((14 * EP, 1.6, 1)) + sq((14 * EB, 1, 1))) + E2 * sq((14 * EP, 1.6, 1))      # levels, and the one beside the last Mark
    return log2((f + 1) * total) - 129 + 64


def second(N, f):
    """Accounts after check 2 among all N: rows in bits and modulo q, each with the product of its tally. kB sent and received."""
    k = f + 1; lb = ceil(log2(2 * 96 + k + 1))
    return (SIG + EB * (2 * lb + 1 + k) + 3 * EQ + N * (EB + EQ)) / 1e3, (600 + N * (SIG + 128 + EB * (lb + 3) + 4 * EQ)) / 1e3


def joined(N, M, T, f, n, m):
    """Accounts after an audit with folds on n low parts and m nonces: kB sent, kB received and seconds of a member."""
    kM, k, keys = min(M - 2 * f, f + 1), min(T - 2 * f, f + 1), comb(N - 1, f)
    one, many, others = dims(N, f, T, 1), dims(N, f, T, k), (T - 1) * comb(N - 2, f) / keys
    P, B = n * (624 + 64 * kM) + m * (648 + 64 * kM), 78 * n + 96 * m
    bp = blocks(n * (ceil(624 / kM) + 64) + m * (ceil(648 / kM) + 64)); bb = blocks(ceil(B / kM) + 1, len(bp))
    rings = [(EP, int(2.15 * P) + 2 * kM), (EB, int(2.15 * B) + 2 * kM)]; lev = [ceil(log2(x + 1)) for _, x in rings]
    masks = sum(e * (2 * l + 1) for (e, _), l in zip(rings, lev))
    wp, wb = (624 * n + 648 * m) / k * many + (26 * n + 32 * m + 26 * (1 + values(bp) + kM)) * one, n * 768 / k * many + (4 * n + 4 * m + 32 * (1 + values(bb) + kM)) * one
    near = keys * ((16 * wp + 8 * wb + 8 * 1.3 * T * (masks + 64.5 * f / N)) / AES + others * (wp * MP + wb / CO.GF) + T * masks * 0.4 * MP + (4 * n + 3 * m + len(bp) + len(bb) + 4 + 2 * T + 2 * f * T / N) * LABEL)
    near += T * sum(x * (TP if e == EP else T256) * 2.5 for e, x in rings)
    return (masks + SIG + T * 64.5) / 1e3, (1500 * n + 300 + T * (SIG + 128 + sum(e * (l + 3) for (e, _), l in zip(rings, lev)))) / 1e3, near


def dead(N, M, f, K=32, way=81):
    """A dead batch, by branches. A path ends in pads with a dispute on a key, or in a cut form with accounts. A row of the sorting reads up to 385 wires, and a row modulo p or q under ten."""
    x = row(N, f, M, K=K); k, s, t, flat, w = x["k"], x["s"], x["t"], M > 3 * f, 8 if N + f + 1 > 32 else 5
    cuts = lambda n: ceil(log(n) / log(way) - 1e-9)
    keys, leaves = held(M, f, k)[1], ((t["in_q"] + t["in_p"] + E3 * 15360 * f) * s + 620 * M) / M
    acct, key, out = SIG + M * EB, SIG + 32, {}
    rings = {"bits": (EB, (t["kept"] + t["open1"]) * s, w / 8 if k > 1 else 1 / 8, not flat, w * k * w / 8), "p": (EP, t["prod_p"] * s, 10 / 8, not flat, k * 10 / 8), "q": (EQ, t["open_q"] * s, 23 / 8, False, k * 23 / 8)}
    for r, (e, rows, size, folds, parts) in rings.items():      # bytes of the check ring, rows, bytes of a pad or cover, whether it folds, bytes of the parts of a bundle
        if rows <= 1: continue
        leaf = {"bits": 385 * w, "p": 10 * 10, "q": 10 * 23}[r] / 8      # the points of the wires that one row reads
        head = e * (3 if not folds else 6 * k + 3 + sum(4 * b - 3 for b in x["b"]["blocks"][r])) + cuts(rows) * way * e + leaf + k * e      # a level of b blocks: 2b - 2 masks and 2b - 1 terms
        out[r] = (head + (k > 1) * (parts + leaf) + keys * size + key, 2 + 3 * folds + cuts(rows) + 1 + 2 * (k > 1) + 3)
        if r == "bits": out["link"] = (head + e + cuts(leaves) * way * e + acct, 2 + 3 * folds + cuts(rows) + 1 + cuts(leaves) + 2)
    places = E3 * 1536 * s                                        # step 5: a wire for each sender, weighted pads for each pair, and a cut down to one place
    out["tie"] = (EQ * (3 + 2 * M + f) + cuts(places) * way * EQ + key, 5 + cuts(places) + 2)
    secs = (t["kept"] * s) * T256 * 0.8 + comb(N - 1, f) * (f + 4) * LABEL      # partial sums twice; veils, one wire and one key
    return dict(all=max(v[0] for v in out.values()) / 1e3, most=max(v[1] for v in out.values()), down=(max(M * (SIG + 300), 2 * SIG) + 1000) / 1e3, secs=secs, branches={a: round(v[0] / 1e3, 1) for a, v in out.items()})


if __name__ == "__main__":
    print("Controls")
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(["cc", "-O2", "-o", d + "/codes", str(HERE / "_exact_codes.c")], check=True)
        def rank(M, f, p): return [int(subprocess.run([d + "/codes", str(m), str(M), str(f), "1", "0", *map(str, p)], capture_output=True, text=True).stdout.split()[1]) for m in (8380417, 1021)]
        for k, (s, bins) in NEW.items():
            p = GA.columns(GA.circulant(k[0], k[1], s, [], bins))[k[0]]
            check("code for %d dealers beside %d: rank is full off each set, modulo q and p" % k[:2], rank(k[0], k[1], p) == [0, 0])
        p = list(GA.columns(GA.CODES[11, 5])[11]); p[6] = 0
        check("control: with one term set to zero the code for 11 loses rank off 5 of the 210 sets that are tested", rank(11, 5, p) == [5, 5])
    for (N, f, M), want in (((25, 8, 25), (46, 390, 91)), ((17, 8, 17), (285, 423, 1.6)), ((4, 1, 4), (77, 160, 0.043)), ((7, 2, 7), (73, 244, 0.064)), ((13, 4, 13), (62, 329, 0.11))):
        x = row(N, f, M, robust=False)
        check("with the layer off, %d beside %d: %.0f; %.0f kB and %.2g s (printed %s)" % (M, f, x["up"], x["down"], x["secs"], want), (round(x["up"]), round(x["down"]), float("%.2g" % x["secs"])) == want)
    check("control: with the layer on the figure differs", round(row(25, 8)["up"]) != 46)
    check("keys for covers at 25 beside 8 on nine slots: %d, %d at a party (printed 11,792 and 6,380); values of a word: %.0f and %.0f" % (*held(25, 8, 9), dims(25, 8, 25, 1), dims(25, 8, 25, 9)), held(25, 8, 9) == (11792, 6380) and abs(dims(25, 8, 25, 1) - 16) < 1e-9)

    SET = [(3 * f + 1, f) for f in (1, 2, 3, 4, 5, 6, 8)]
    line = lambda r: "%.0f; %.0f | %.1f; %.1f | %.1f | %.1f | %d | %.2g, %.2g, %.3g | %s" % (r["up"], r["down"], r["post"], r["postdown"], r["audit"], r["rounds"], r["ahead"], r["secs"], r["postsecs"], r["words"], r["code"])
    head = "kB sent; received | of it after the message | audits | rounds after it | rounds of a batch | core-seconds, after the message, for words | code"
    print("\n1. Calm, all N prepare and sign:", head)
    for N, f in SET:
        x = row(N, f); print((N, f), line(x), "| aborting form %.0f; %.0f in %.1f, %.2g s | with the coordinator's traffic %.0f | batches of 128 %.0f | 4 at once %.0f in %.1f, 8 at once %.0f in %.1f" % (*[row(N, f, robust=False)[k] for k in ("up", "down", "rounds", "secs")], (x["up"] + x["down"]) * (N - 1) / N, row(N, f, K=128)["up"], *[row(N, f, many=m)[k] for m in (4, 8) for k in ("up", "rounds")]))
    print("\n2. f left out, 2f + 1 prepare and sign on the seeds of all N:", head)
    for N, f in SET:
        x = row(N, f, 2 * f + 1); print((N, f), line(x), "| seconds on derived seeds %.2g | 8 at once %.0f in %.1f" % (row(N, f, 2 * f + 1, seeds=2 * f + 1)["secs"], *[row(N, f, 2 * f + 1, many=8)[k] for k in ("up", "rounds")]))
    print("\n3. s left out: kB sent; received, rounds, core-seconds (on derived seeds) for new stock | stock made in calm")
    for N, f in SET:
        print((N, f), " ".join("s=%d: %.0f; %.0f, %.0f, %.2g (%.2g) | %.0f; %.0f, %.2g." % (s, *[row(N, f, N - s)[k] for k in ("up", "down", "rounds", "secs")], row(N, f, N - s, seeds=N - s)["secs"], *[row(N, f, N, N - s)[k] for k in ("up", "down", "secs")]) for s in range(1, f + 1)))
    print("stock made in calm, 2f + 1 online: core-seconds after the message, for words:", ["%d: %.2g, %.2g" % (N, *[row(N, f, N, 2 * f + 1)[k] for k in ("postsecs", "words")]) for N, f in SET])
    fetch = lambda ps, k: sum(ceil(j / k) * h for j, h, _ in ps) * 1.25      # the base fetches after the Mark of a part, so Y times for w and E3 times for K and F
    names = lambda x, k: x["audit"] + 0.096 / x["s"] + ((A - Y) * fetch(PARTS[:1], k) + (Y - E3) * fetch(PARTS[1:], k) + E2 * 64) / 1e3
    print("what names cost in calm (audits, the lock, Fetch before each Mark, the early commit), kB; received over the form that aborts:", ["%d: %.1f; %.1f%%" % (N, names(row(N, f), f + 1), 100 * (row(N, f)["down"] / row(N, f, robust=False)["down"] - 1)) for N, f in SET])
    print("messages a signature, with audits, and kB for tags of 32 bytes, in calm and with f out:", ["%d: %s" % (N, ", ".join("%.0f %.1f" % (n, n * 0.032) for n in (x["rounds"] + x["beside"] + x["ahead"] / x["s"] for x in (row(N, f), row(N, f, 2 * f + 1))))) for N, f in SET])
    print("\n4. Once: accounts on marks (sent, received, seconds of a member and of a holder with no points) among N and among 2f + 1 | on Release | after check 2 | with tags, sent and received | certificate, kB")
    for N, f in SET: print((N, f), " | ".join("%.1f, %.0f, %.2g, %.2g" % account(N, M, M, f, kind) for M, kind in ((N, "marks"), (2 * f + 1, "marks"), (N, "linear"))), "| %.1f, %.0f" % second(N, f), "| %.1f, %.0f" % account(N, N, N, f, "marks", 32)[:2], "| %.0f" % (((2 * f + 2) * SIG + (2 * f + 1) * (EP + EB)) / 1e3))
    a, b = joined(25, 17, 17, 8, 1, 1), account(25, 17, 17, 8, "marks")
    check("a joined audit of one attempt costs what its check does: %.1f, %.0f, %.0f against %.1f, %.0f, %.0f" % (*a, *b[:3]), all(abs(u / v - 1) < 0.1 for u, v in zip(a, b)))
    print("accounts after a joined audit of five, refused on the low part and on z, among min(2f + 2, 3f) and 2f + 1:")
    for N, f in SET: print((N, f), " | ".join("%.1f, %.0f, %.2g" % joined(N, T, T, f, 5, m) for T in (min(2 * f + 2, 3 * f), 2 * f + 1) for m in (0, 5)))
    print("\n5. A dead batch of 32: kB sent on the dearest path, received, rounds at most, seconds; among N | the most among 2f + 2 to 3f | in 16 parts: kB, rounds; the same with folds | replay: kB sent, MB at the coordinator, its seconds")
    for N, f in SET:
        x = row(N, f); rep = x["s"] * ((x["secs"] - x["postsecs"] - x["local"]) * N / (N - f) * (1 + (f + 1) / 2) / 1.5 + N * x["local"])      # all streams, added up at f + 1 points, and the products of all parties
        top = lambda way: {k: max([dead(N, M, f, way=way)[k] for M in range(2 * f + 2, N)] or [0]) for k in ("all", "down", "most", "secs")}
        print((N, f), " | ".join("%(all).0f, %(down).0f, %(most)d, %(secs).2g" % d for d in (dead(N, N, f), top(81))), "|", "; ".join("%(all).0f, %(most)d" % d for d in (dead(N, N, f, way=16), top(16))), "| %.2g, %.2g, %.2g" % (comb(N, f) * 0.032 / N + 0.064, comb(N, f) * 32e-6, rep))
    print("branches among 25:", dead(25, 25, 8)["branches"], "among 24:", dead(25, 24, 8)["branches"])
    print("\n6. A batch of 32 with all parts new, kB sent: calm, f left out | until f cheaters are out, MB sent and received by Theorem 4 (e), on batches of 32 and of 8 | by lies in runs only, MB | with the batch that then signs, MB")
    for N, f in SET:
        def event(s, K, k, batch=True):      # an open batch, the refill of parts and gates for the next list, a signature for each attempt that has started (it could have passed), and the dearer dispute
            x, y, lost = row(N, f, N - s, K=K), row(N, f, N - s - 1, K=K), 2 if s == 0 else 8
            reg = lambda r: (r[k] - r["post" + "down" * (k == "down")]) * r["s"]
            runs = account(N, N - s, N - s, f, "marks")[k == "down"]
            return batch * reg(x) + row(N, f, N - s - 1, K=K, fresh=True)[k] - reg(y) + x[k] * lost + (max(runs, dead(N, N - s, f, K)["all" if k == "up" else "down"]) if batch else runs)
        tot = lambda K, k, batch=True: sum(event(s, K, k, batch) for s in range(f)) / 1e3
        last = row(N, f, 2 * f + 1)
        print((N, f), "%.0f, %.0f | %.2g, %.2g; %.2g, %.2g | %.2g | %.2g" % (row(N, f, fresh=True)["up"], row(N, f, 2 * f + 1, fresh=True)["up"], tot(32, "up"), tot(32, "down"), tot(8, "up"), tot(8, "down"), tot(32, "up", False), tot(32, "up") + ((last["up"] - last["post"]) * last["s"] + last["post"]) / 1e3))
    print("set-up kB sent | keys for claims kB | a first signature from 8 attempts, in calm and with f out:", ["%d: %.2g | %.0f | %.0f, %.0f" % (N, comb(N, f) * (N - f - 2) * 0.032 / N + 0.064 + 0.032 * (N - 1), N * 2.592, *[row(N, f, M, K=8, fresh=True)["up"] + row(N, f, M)["post"] for M in (N, 2 * f + 1)]) for N, f in SET])
    print("public terms that a prover and the coordinator keep: %.1f kB for an attempt, %.1f for a gate" % ((6144 + sum(j * (10 * (h + b + 1) + 67) for j, h, b in PARTS) + 3 * 1280) / 8e3, 1536 * 23 / 8e3))
    print("\n7. Stored, with no ready batch: seeds kB | the key in all slots, kB | keys from seeds for each number of slots: at a party, seconds")
    for N, f in SET:
        keys = comb(N - 1, f); kB = (f + 1) * 2816 * 33 / 8e3
        pairs = lambda k: (k > 1) * (2 * f + k - 1)      # places that are not packed take pads from pair keys, beside the keys for covers
        fam = ["%d: %d, %.2g" % (k, held(2 * f + k, f, k)[1] + pairs(k), (held(2 * f + k, f, k)[1] * comb(N - k - 1, f) + pairs(k) * comb(N - 2, f)) * 256 / AES + keys * LABEL) for k in range(1, f + 2)]
        print((N, f), "%.0f | %.0f |" % (keys * 0.032, kB), "; ".join(fam))
    print("\n8. Levers: words from seeds in batches, seconds in calm and with f out | Verdict toward each party in calm: kB sent; received, rounds, seconds")
    for N, f in SET:
        v = row(N, f, verdict=True); print((N, f), "%.2g, %.2g | %.0f; %.0f, %.1f, %.2g" % (row(N, f, words=True)["secs"], row(N, f, 2 * f + 1, words=True)["secs"], v["up"], v["down"], v["rounds"], v["secs"]))
    def lower(e):      # the key keeps its degree, so all send Low and Release, under words
        x, T, h = row(25 - e, 8 - e), 25 - e, 8 - e
        return "%d, %d, %.0f; %.0f, %.2g" % (e, h + 1, x["up"] + 8.1 * (1 - (h + 1) / T), x["down"], x["secs"] + 8100 * 8 * 1.74 * dims(T, h, T, 1) * comb(T - 1, h) / AES)
    print("certificates against e of 25 lower the degree of a batch: e, slots, kB sent; received, seconds:", [lower(e) for e in (1, 2, 4, 6)])
    print("the term for words from AES over 2^64 signatures, 2 to the: all online, 2f + 1 online:", ["%d: %.1f, %.1f" % (N, aes_words(N, N, f), aes_words(N, 2 * f + 1, f)) for N, f in SET])
    RP = EX.part("robust_packed_costs.py", 'print("1. The count')
    print("\n9. Robust packed signing by its own script, kB sent in calm and with f left out; ratio to our rows")
    for N, f in SET:
        c, o = RP["later"](N, f, RP["packing"](N, f)) / 1e3, RP["later"](N - f, f, 1) / 1e3
        print((N, f), "%.0f, %.0f; %.1f, %.1f | f batches of 32, MB %.0f, with the one that signs %.0f" % (c, o, c / row(N, f)["up"], o / row(N, f, 2 * f + 1)["up"], *[sum(RP["busiest"](N - s, f, RP["packing"](N - s, f), 32) for s in range(n)) / 1e6 for n in (f, f + 1)]))
    check("its rows at 25 are the printed ones", (round(c), round(o)) == (392, 1452))
    print("received at 25, from its measured runs at 18.5 signatures a batch: %.0f in calm, %.0f with eight left out" % (402.8 * 20 / 18.5, 1070.7 * 22 / 18.5))
    sys.exit(1 if bad else 0)
