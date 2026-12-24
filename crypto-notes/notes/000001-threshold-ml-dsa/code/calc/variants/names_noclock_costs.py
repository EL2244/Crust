"""Costs of the standard's tests on seeds with no clock (proofs/exact-no-clock.md): bytes, rounds and work per signature.

Run:  python3 names_noclock_costs.py            (under two minutes)
Counts of places come from _exact_gates.py, chances and units from exact_seeds_costs.py. The rank of two more codes is tested here.
Bytes are a party's mean with roles in turns. A bundle on sig slots costs 1/sig bit for a gate from each party that answers.
"""
import random
import subprocess
import sys
import tempfile
from collections import Counter
from itertools import combinations
from math import ceil, comb, log2

import _cores as CO
import _exact_gates as EG
import exact_seeds_costs as X

bad, SE, EK, EP, EQ, TAG = [], X.SE, 40, 32.5, 32, 32          # the check on bits runs in GF(2^320), since a dealer hashes the coins of its link
blocks, values = X.blocks, X.values
for f in (3, 5): X.BAND[f] = X.band(f + 1)
NEW = {(11, 5): (5, [(1, 1), (1, 1), (7, 1)]), (13, 6): (2, [(4, 1), (9, 1), (6, 1)])}      # circulant codes with two numbers for a line
for k, (sh, bins) in NEW.items(): EG.CODES[k[0] + 100, k[1]] = EG.CODES_P[k[0] + 100, k[1]] = EG.circulant(*k, sh, [], bins)
AGAIN = 0.5                                                    # work for a further sharing of pieces that are drawn, in units of their stream
LEAD, CODE = {1: (3, 1), 2: (5, 2), 3: (7, 3)}, {4: (9, 4), 5: (111, 5), 6: (113, 6), 8: (17, 8)}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def lists(leaves, dealers):
    """One dealer's list: the tree, eleven sums modulo q and 26 modulo p, and its own fold of two levels with the last values."""
    d = ceil(log2(leaves / dealers + 66 * 11 + 31 * 26))
    return d * (d + 1) * EK + 89 * 11 / 8 + 26 * 51 / 8 + (values(blocks(d + 2)) + 4) * EK + 2 * (EQ + EP)


def after(J, reuse, a, y):
    rows = [(j, n >> (6 if n in (1536, 1280) else 5), 64 if n in (1536, 1280) else 32) for n, j in X.parts_of(J, reuse)]
    fw, fy, jw, jy = rows[0][0] * rows[0][1], sum(j * h for j, h, _ in rows[1:]), rows[0][0], sum(j for j, _, _ in rows[1:])
    return Counter(prod_p=a * (fw + jw) + y * (fy + jy), open2=a * jw + y * jy), sum(j * h + b for j, h, b in rows), 3 * (jw + jy)


def depth(key, after=True):
    """Rounds of a batch up to its last row, if all numbers enter at once: D', the dealing, then the longer of rounding and new parts.
    Only kept places of a new part pay for a flag, so its rounds follow the opened top."""
    m, pc, c = EG.CODES[key], EG.place_counts(*key), EG.Circuit(1)
    flag = max(EG.rounding(c, T + [EG.ZERO] * (24 - len(T)), key == (3, 1))[1][1] for T, _, _ in EG.lines(c, m, EG.fresh(m, 23), 2**23 - 1))
    return pc["rounding"]["open_q"] + max(flag + EG.part_counts(*key, 1536, 26, 77)["rounds"], pc["nonce"]["top"] + after * c.equal([(0, 0)] * 11)[1] + EG.part_counts(*key, 768, 17, 77)["rounds"])


def ends(k, pb, pp): return (2 * k + 1) * (EK * bool(pb) + EP * bool(pp))      # last points of a check by folds


def fold(f, live, k, sig, pb, pp, lin, tags=True, ride=False):
    """A check by folds on wires in k slots, with levels sent on sig slots at once: bytes sent and received, rounds of levels, bits of stream for a seed,
    levels in both rings, and the bytes of the level that rides. Tags go to all others, and come from all that answer. lin: a batch. An audit has no tags.
    A run folds bits on three levels and residues on four, as in Table 2. ride: its first level modulo p goes with round 7."""
    bb = blocks(ceil(pb / k) + 3, 3 if tags and not lin else None); bp = blocks(ceil(pp / k) + 3, len(bb) + 1 - lin)
    lv, last = k * (values(bb) * EK + values(bp) * EP), ends(k, pb, pp) + lin * k * EQ
    return lv / sig + last + TAG * 3 * f * (1 + tags), lv + (live - 1) * (TAG + tags * (last + TAG)), max(len(bb), len(bp) - ride), 8 * ((lv + 0.6 * k * values(bp) * EP) * (1 + f / sig) + last + 0.6 * ((2 * k + 1) * EP * bool(pp) + lin * k * EQ)), len(bb) + len(bp), ride * k * (2 * bp[0] - 2) * EP


def places(c, g, part, one=None):
    """Bytes that a party sends for places with the counts c: a share g of each gate (one, where given, of single openings) and a share part of the inputs."""
    return (g * (c["kept"] + c["open2"] + 10 * c["prod_p"]) + (g if one is None else one) * (c["open1"] + 23 * c["open_q"]) + part * (c["in_q"] + c["in_p"])) / 8


def stateful(N, f, out=0, K=32, many=1, laid=None, worst=False, plain=False, parts=None):
    """out: parties that do not answer. laid: slots in which the stock lies. plain: all goes on one slot, with folds.
    worst: each round is asked twice, which costs one bit for a gate in all; f + 1 lists open, each with its D'; both checks run.
    parts: (w, F, K, gates) for one batch alone, whose bytes are returned."""
    a, y, e1, e2, e3 = X.wave(many)
    code = f in CODE; key = CODE[f] if code else LEAD[f]
    t = X.load(key, X.MAIN, True, a, y)
    sig = 1 if plain else N - out - 2 * f; k = laid or sig; K = ceil(K / k) * k
    s, live, dealers, keys, known = K / a, N - out, (2 * f + 1 if code else f), comb(N - 1, f), comb(N - 2, f)
    calm = out == 0 and not worst and not plain
    g, z = (1, f) if worst else (1 / sig, f / sig)
    if parts:
        pc, c = EG.place_counts(*key), Counter()
        for n, J, u in ((1536, 26, parts[0]), (512, 15, parts[1]), (768, 17, parts[2])):
            x = EG.part_counts(*key, n, J, 77)
            for src, m in ((pc["rounding" if n == 1536 else "nonce"], n * u), (x["fetch"], u), (x["masks"], u), (dict(kept=x["sort"]["kept"], products=x["sort"]["rows"]), u)):
                for name in ("kept", "open1", "open2", "prod_p", "open_q", "in_q", "in_p", "products"): c[name] += m * src.get(name, 0)
        L = lists(c["in_q"] + c["in_p"] + parts[3] * 15360 * f, dealers)
        last = (EK + EP + EQ + TAG * (N - 1)) if calm else fold(f, live, k, min(sig, k), c["products"], c["prod_p"], 1)[0]
        return (places(c, g, 1 / live) + (parts[3] * 1536 * 23 * f / 8 + L * dealers) / live + last) / 1e3
    u, pp, pb = after(X.MAIN, True, a, y); share, mean = X.BAND[f]
    m = t + u; m["open1"] += a * 6144
    bits = m["kept"] + m["open2"] + m["open1"] + 10 * m["prod_p"] + 23 * m["open_q"]; ins = t["in_q"] + t["in_p"] + e3 * 1536 * 23 * f
    leaves = (t["in_q"] + t["in_p"] + e3 * 15360 * f) * s; L = lists(leaves, dealers); again = (f + 1) if worst else 1
    more = (again - 1) * t["open_q"]                            # the differences of further lists
    up = places(m, g, again / live) + 23 * more / 8 + again * (e3 * 1536 * 23 * f / 8 + L * dealers / s) / live + 64 / s
    down = (bits + 23 * more) / 8 + (ins / 8 + L * dealers / s) * (live - 1) / live + 64 * live / s
    st = (t["kept"] + 16 * (t["prod_p"] + a * 624 + y * 648)) * keys + z * (m["kept"] + m["open2"] + m["open1"] + 16 * m["prod_p"] + 40 * (m["open_q"] + more)) * keys
    zeros = z * (t["kept"] + t["open2"] + t["open1"] + 16 * t["prod_p"] + 40 * t["open_q"])
    # one: bits of stream for values known to a dealer. The families of leaders are disjoint, so each seed gives one piece for a line or a bit of a gate. With leaders the rounding has no source.
    two = 1 + AGAIN if k > 1 else 1
    one = (t["in_q"] + t["in_p"] + code * (t["in_q"] * 40 / 23 + t["in_p"] * 1.6) + e3 * 1536 * 40 * f) * two + 8 * L * dealers / s
    fam = (not code) * (40 * t["lines"] + 1.6 * t["in_p"] / f) * two + e3 * 1536 * 10
    wait = 40 * EG.place_counts(*key)["rounding"]["in_q"] / 23 * 1536 * a * code * known + (one * keys + fam * comb(N, f)) / live      # a list that waits: points for its D', and a dealer's own message
    st += one * ((live - 1) * known + keys) / live + fam * keys + (again - 1) * wait      # a dealer reads all its seeds, and a holder those that it shares with the dealer
    rb = depth(key)
    secs = (t["products"] + t["joined"]) / CO.GF + leaves / s * (SE["LEAF"] + again * SE["TREE"] / live) * SE["T256"] * 1.4
    # Keys of labels on a seed, by Table 1, with three rings: bits with GF(2^320), residues modulo p, residues modulo q. A round has one for zeros in each form that is asked,
    # and one for masks if it keeps places. Six rounds of a batch also keep residues modulo p. Inputs and stamps have labels for each dealer. Bare points need none.
    zero = (1 + worst) * (rb - code - 1 + 6 + again * code) / s
    keyed = zero + (rb - code - 1 + 6 + 3 + 2 * again + 6 * dealers * ((live - 1) * known / keys + again) / live) / s
    keyed += (e1 + e2 + e3) * (4 * (1 + worst) + 1) + (e2 + e3) * (3 * (1 + worst) + 1)
    join = t["joined"] * 0.2 * SE["T256"] * 1.4                 # each check of a batch weighs the products that join into rows
    pps = lambda n: n * (1272 + 128 * k)                        # products modulo p: the joined rows of Fetch stand once in each slot
    refused, lev, post = a * (1 - X.low * X.zed), [], up      # lev: rounds of levels in the checks by folds of batch, run and audit
    group = refused / (e1 + e2 + e3) if many > 1 else 1 if calm else 5      # refusals under one audit: all of a run of several attempts, else one in calm and five by folds
    for times, nb, np_, lin, audit in ((1 / s, t["products"] * s, t["prod_p"] * s, 1, False), (e3, pb, pps(1), 0, False), (refused / group, group * pb / 2, pps(group / 2), 0, True)):
        e = EK + EP + lin * EQ
        if calm or worst:
            cut = group if worst and audit and many == 1 else 1      # in the worst schedule each refusal also has an audit by all of its own
            n = times * cut
            up += n * (e + (not audit) * TAG * (N - 1)); down += n * (not audit) * (e + TAG) * (N - 1); st += n * 8 * (e + 0.6 * (EP + lin * EQ)) * f * keys
            secs += n * (nb * 0.2 * SE["T256"] * 1.4 + np_ * X.TP * 0.1) / cut + lin * join; keyed += n * (2 + lin)
        if not calm:
            sg, ride = 1 if worst else min(sig, k), many == 1 and not lin and not audit
            x = fold(f, live, k, sg, nb, np_, lin, not audit, ride); up += times * x[0]; down += times * x[1]; st += times * x[3] * keys
            secs += times * (nb * 5 * SE["T256"] * 1.4 + np_ * X.TP * 2.5) + lin * join; lev.append(x[2]); keyed += times * ((2 + worst) * x[4] + 2)
            if ride:   # the attempts that close at round 7 have worked and sent this level too, which takes about 2 of the 2.5
                up += e2 * x[5] / sg; down += e2 * x[5]; st += e2 * 8 * 1.6 * x[5] * (1 + f / sg) * keys; secs += e2 * np_ * X.TP * 2; keyed += e2 * (3 + worst)
        if lin: post = up                                       # the check of the batch ends here
    half = 1 if worst else (f + 1) / live
    for times, size in ((e3, 4416), (e3 * share, mean * 23 / 8)): up += times * (size * half + EQ + TAG * (N - 1)); down += times * (size + (live - 1) * (EQ + TAG))
    up += 3680 * half
    lb, last, aud = (0, 11, 1) if calm else (lev[0] + 1, 12 + lev[1], lev[2] + 2)      # levels, echo and points in place of the check by all
    rounds = e1 * 4 + e2 * 7 + e3 * (last + 2 * share) - (e3 - 1) + (many > 1) * (e1 + e2) * aud      # one audit for all refusals of a run
    if worst: rounds, rb, lb = e1 * 8 + e2 * 14 + e3 * (23 + 2 * lev[1] + 4 * share), 2 * (rb + f * code) + f, 2 * lb
    secs += st / CO.AES + keyed * keys * SE["LABEL"]
    run = up - post + g * (10 * u["prod_p"] + u["open2"] + a * 6144) / 8      # sent after the message
    return dict(up=up / 1e3, down=down / 1e3, secs=secs, rounds=rounds, ahead=rb + 1 + lb, batch=(up - run) * s / 1e3, list=L / 1e3, t=t, s=s, K=K, zeros=zeros, zero=zero, keyed=keyed, run=run / 1e3)


def account(N, f, nb, np_, senders, lin=1):
    """One account from each sender: bytes sent and received by a party that proves and tests, and seconds. lin: rows modulo q too, as after a batch."""
    bb, bp = blocks(int(nb) + 1), blocks(int(np_) + 1); e = EK + EP + lin * EQ
    proof, summary = values(bb) * EK + values(bp) * EP + EK + EP, 256 + (len(bb) + 2) * EK + (len(bp) + 2) * EP + e
    secs = (senders * 2 + 5) * (nb * SE["T256"] * 1.4 + np_ * X.TP / 2) + senders * comb(N - 1, f) * (8 * (proof + 0.6 * (values(bp) + 1) * EP) / CO.AES + (2 + (2 + lin) * f / (N - 1)) * SE["LABEL"])      # keys for masks in two rings, and for the vanishing mask in each ring, on the sets with the sender
    return (proof + TAG * (N - 1) + (senders - 1) * e) / 1e3, (senders - 1) * (summary + TAG) / 1e3, secs      # nobody answers on its own account


def loads(key, K=1):
    """Bits of stream for one value of zero under each label of a batch, so for each round and ring, from the circuits."""
    H, old, m, mp, (a, y) = Counter(), EG.Circuit.place, EG.CODES[key], EG.CODES_P[key], X.wave(1)[:2]
    def place(s, pairs, lin=(), kind="kept"):
        n = lambda: sum(v for (p, k), v in s.count.items() if k != "products" and p != "nonce flag")
        before = n(); w = old(s, pairs, lin, kind)
        if n() > before: H[w[1]] += 1
        return w
    def take(n, o=0):      # a place has round 1 or later, so masks that read no payload count after o too
        for r, v in H.items(): tot[r + o if r > 0 else r + 100] += v * n
        H.clear()
    layout, first = {n: EG.sort_counts(n, J, 77) for n, J in ((1536, 26), (512, 15), (768, 17))}, bool(EG.place_counts(*key)["nonce"]["first"])
    EG.Circuit.place = place; tot, off = Counter(), {}
    full = lambda x: x[0] + [EG.ZERO] * (24 - len(x[0]))
    for name, raw, step, n in (("w", False, lambda c, x: EG.rounding(c, full(x), key == (3, 1))[1][1], 1536 * K),
                               ("y", first, lambda c, x: (EG.nonce_first(c, x) if first else EG.nonce(c, full(x)))[1][2][1], (512 + 768 * y / a) * K / EG.KEEP_Q)):
        c = EG.Circuit(1)
        for x in EG.lines(c, m, EG.fresh(m, 23), 2**23 - 1, raw=raw): off[name] = step(c, x); c.part = ""
        take(n / m["k"])
    off["y"] = EG.Circuit(1).equal([(0, off["y"])] * 11)[1]; take((512 + 768 * y / a) * K)      # flags on kept places, after the top
    for n, J, cnt, o in ((1536, 26, K, off["w"]), (512, 15, K, off["y"]), (768, 17, K * y / a, off["y"])):
        x = layout[n]; EG.sort(EG.Circuit(1), [(0, 0)] * n, [[(0, 0)] * (11 if n == 1536 else 10)] * n, J, x["g"], list(x["fan"]), x["caps"], x["late"]); take(cnt, o)
        for b in EG.DIGITS[n]:
            c = EG.Circuit(1)
            for T, _, _ in EG.lines(c, mp, EG.fresh(mp, 10), 1023): EG.digit(c, T + [EG.ZERO] * (10 - len(T)), b)
            take(J * cnt / mp["k"] / EG.KEEP_P)
            for r in range(b): tot["p", r] += 16 * J * cnt * (2**r - (r == b - 1))      # powers of the digit
        o += x["last"]; tot[o + 1] += J * cnt * sum(EG.DIGITS[n]); c, pay = EG.Circuit(1), [(0, 0)] * 9
        root = EG.trim(c, (0, 0), pay, (0, 0), (0, 0) if n == 1536 else EG.ZERO, (0, 0))[0]; take(J * cnt, o)
        for T, _, _ in EG.lines(c, mp, EG.fresh(mp, 10, -99), 1023, [[(pay + [(0, 0)], 1023)] + [([(0, 0)], 1)] * (n == 1536)] * mp["k"]): EG.tables(c, EG.fold(c, T, 10, 11), root)
        take(J * cnt / mp["k"], o)
    EG.Circuit.place = old
    return tot


def held(M, f, k):
    """Most keys of k + 1 parties at one party, on the anchors of the packed file."""
    g = max(g for g in range(1, M + 1) if M - f > g * (k - 1))
    sets = {tuple(sorted(c + (j,))) for i in range(g) for c in combinations(range(i, f + g * (k - 1) + 1, g), k) for j in range(M) if j not in c}
    return max(sum(j in B for B in sets) for j in range(M))


def stair(f, less):
    """2f + 1 points of a bundle on f + 1 slots and the values on all slots but one give the last slot."""
    q, sl = X.Q, [-s % X.Q for s in range(f + 1)]; co = [random.randrange(q) for _ in range(3 * f + 1)]; ev = lambda x: sum(c * pow(x, i, q) for i, c in enumerate(co)) % q
    pts = random.sample(range(1, 3 * f + 2), 2 * f + 1) + sl[1 + less:]; out = 0
    for a in pts:
        w = ev(a)
        for b in pts:
            if b != a: w = w * (sl[0] - b) * pow(a - b, -1, q) % q
        out += w
    return out % q == ev(sl[0])


show = lambda r: "%.0f; %.0f | %.1f | %d | %.2g" % (r["up"], r["down"], r["rounds"], r["ahead"], r["secs"])

if __name__ == "__main__":
    print("Controls")
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(["cc", "-O2", "-o", d + "/codes", str(X.HERE / "_exact_codes.c")], check=True)
        rank = lambda M, f, p: [int(subprocess.run([d + "/codes", str(m), str(M), str(f), "1", "0", *map(str, p)], capture_output=True, text=True).stdout.split()[1]) for m in (8380417, 1021)]
        for M, f in NEW: check("code for %d dealers beside %d: rank is full off each set, modulo q and p" % (M, f), rank(M, f, EG.columns(EG.CODES[M + 100, f])[M]) == [0, 0])
        p = list(EG.columns(EG.CODES[111, 5])[11]); p[6] = 0
        check("control: with one term set to zero the code for 11 loses rank off 5 of the 210 sets that are tested", rank(11, 5, p) == [5, 5])
    r = X.row(25, 8, slots=9, approve=True); check("the signer that aborts sends %.0f and receives %.0f kB on nine slots (printed 46; 390)" % (r["up"], r["down"]), (round(r["up"]), round(r["down"])) == (46, 390))
    a, y = X.wave(1)[:2]; t = X.load((17, 8), X.MAIN, True, a, y)
    mine = lambda g, live, one: places(t, g, 1 / live, one) / 1e3      # the term that stateful() adds
    check("the places of a batch among 17 cost %.1f kB here and %.1f there" % (mine(1, 17, 9 / 17), X.ahead(17, 8, t, 0, 1)[0] / 1e3), abs(mine(1, 17, 9 / 17) - X.ahead(17, 8, t, 0, 1)[0] / 1e3) < 0.1)
    check("on nine slots %.1f and %.1f, and not as on five (%.1f)" % (mine(1 / 9, 25, None), X.ahead(25, 8, t, 0, 9)[0] / 1e3, X.ahead(25, 8, t, 0, 5)[0] / 1e3), abs(mine(1 / 9, 25, None) - X.ahead(25, 8, t, 0, 9)[0] / 1e3) < 0.1 < abs(mine(1 / 9, 25, None) - X.ahead(25, 8, t, 0, 5)[0] / 1e3))
    z = loads((17, 8)); bits, res = sum(v for k, v in z.items() if type(k) is int), sum(v for k, v in z.items() if type(k) is tuple) / 16
    check("the streams of zeros hold %.0f bit places and %.0f residues an attempt, where bytes charge %.0f and %.0f, and not without digits and masks" % (bits, res, (t["kept"] + t["open1"] + t["open2"]) / a, t["prod_p"] / a),
          abs(bits * a / (t["kept"] + t["open1"] + t["open2"]) - 1) < 0.005 and abs(res * a / t["prod_p"] - 1) < 1e-9 and sum(x["fetch"]["kept"] + x["masks"]["kept"] for x in (EG.part_counts(17, 8, n, J, 77) for n, J in ((1536, 26), (512, 15)))) > 0.01 * bits)
    r = 1 + max(k for k in z if type(k) is int); check("after the round for D' their last place lies in round %d, as counted (%d), and not as with flags beside the top (%d)" % (r, depth((17, 8)), depth((17, 8), False)), r == depth((17, 8)) != depth((17, 8), False))
    e = 14 * 2.0**-320 + 15 * X.Q**-11.0 + 15 * 1021**-26.0 + (X.Q + 1) * 2.0**43 / 2.0**320
    check("all counts for one call sum to 2^%.1f" % log2(e), e < 2.0**-248)
    random.seed(3); check("the points of a first request and the plain replies on the lacking slots give the rest, and not with one slot less", all(stair(f, 0) for f in (1, 2, 4, 8) for _ in range(20)) and not any(stair(f, 1) for f in (1, 2, 4, 8) for _ in range(20)))
    S = ((4, 1), (7, 2), (10, 3), (13, 4), (16, 5), (19, 6), (25, 8))
    print("\n1. kB sent; received | rounds after the message | rounds of a batch | core-seconds")
    for N, f in S:
        c, w, z = stateful(N, f), stateful(N, f, f), stateful(N, f, laid=f + 1, worst=True)
        print((N, f), "calm", show(c), "  f silent", show(w), "  worst schedule", show(z), "  a batch, MB %.2f; %.2f; a list %.1f kB" % (c["batch"] / 1e3, w["batch"] / 1e3, w["list"]))
    print("\n2. Eight at once, calm and f silent:", [(N, show(stateful(N, f, many=8)), show(stateful(N, f, f, many=8))) for N, f in S])
    print("stock from calm, f silent after the message, kB sent:", [(N, "%.0f" % (stateful(N, f)["up"] - stateful(N, f)["run"] + stateful(N, f, f, laid=f + 1)["run"])) for N, f in S])
    print("\n3. 25 parties with s silent:", ["%d: %.0f; %.0f" % (o, stateful(25, 8, o)["up"], stateful(25, 8, o)["down"]) for o in range(9)])
    print("batches of 128, calm and f silent:", [(N, "%.0f; %.0f" % (c["up"], c["down"]), "%.0f; %.0f" % (w["up"], w["down"])) for N, f in S for c, w in [(stateful(N, f, K=128), stateful(N, f, f, K=128))]])
    print("\n4. Accounts from all senders, kB sent, received, seconds: after a batch | after a run | after an audit of five")
    for N, f in S:
        c = stateful(N, f); nb, np_ = c["t"]["products"] * c["s"], c["t"]["prod_p"] * c["s"]
        n = 2.15 * (1272 + 128 * (f + 1))      # the joined rows of a run on f + 1 slots, with the levels of its check; a refusal has half as many
        print((N, f), " | ".join("%.1f, %.1f, %.2g" % account(N, f, x, z, N, lin) for x, z, lin in ((1.2 * nb, 1.2 * np_, 1), (400, n, 0), (1000, 2.5 * n, 0))))
    print("\n5. A cold start on 8 and on 32 attempts or the next full number, kB sent: calm | f silent. Until f cheaters are out, MB sent: if the others answer; if each lies in the plain form")
    for N, f in S:
        def cold(o, K):
            r = stateful(N, f, o, K); k, n = N - o - 2 * f, r["K"]
            return stateful(N, f, o, K, parts=(0, n, n, 0)) + stateful(N, f, o, K, parts=(n, 0, 0, k * (1 + (K > 8)))) + r["run"]
        def stop(o, p):      # a batch, a refill of parts, accounts, and a whole signature for each of ten attempts
            r = stateful(N, f, o, plain=p); n = r["K"]
            return stateful(N, f, o, plain=p, parts=(n, n, n * y / a, n / a)) * (1 + 10 * a / n) + stateful(N, f, o, plain=p, parts=(0, n, n, 0)) + 10 * r["run"] + account(N, f, 1e7, 2e5, N)[0]
        print((N, f), "%.0f, %.0f | %.0f, %.0f | %.1f; %.1f" % (cold(0, 8), cold(0, 32), cold(f, 8), cold(f, 32), sum(stop(o, False) for o in range(f)) / 1e3, sum(stop(o, True) for o in range(f)) / 1e3))
    print("\n6. Seeds kept, sent in the set-up (with salt and MACs), key, kB | memory for an open batch, MB: calm, plain, and X and Y after a first level | coordinator, MB sent; a party with coordinators in turns, kB")
    for N, f in S:
        c, w, b = stateful(N, f), stateful(N, f, f), 8 if N + f >= 32 else 5      # b: bits of a point, so gates in a bundle on one slot
        led = lambda r: (f in LEAD) * r["K"] * (1280 + 512 + 768 * y / a) * comb(N - 1, f) * 23 / 8e6      # with leaders, a piece modulo q of each seed for each place of carried and new parts
        mem = lambda r, sig: (r["t"]["kept"] * (1 + f / (b * sig)) + r["t"]["in_q"] + r["t"]["in_p"]) * r["s"] * b / 8 / 1e6 + led(r)
        n = w["t"]["products"] * w["s"]
        print((N, f), "%.1f, %.1f, %.0f | %.0f, %.0f, %.0f | %.1f; %.0f" % (comb(N - 1, f) * 0.032, comb(N, f) * (N - f - 2) * 0.032 / N + 0.064 + 0.032 * (N - 1), 2816 * 33 * (f + 1) / 8e3, mem(c, f + 1), mem(w, 1), 2 * EK * n / blocks(int(n) + 3)[0] / 1e6, c["down"] * (N - 1) / 1e3, (c["up"] + c["down"]) * (N - 1) / N))
    print("\n7. log2 of the term for AES on the streams of zeros, over 2^64 signatures: calm, plain, worst | core-seconds with zeros of batches from keys of f + 2 parties (KMAC): calm, f silent")
    for N, f in ((7, 2), (13, 4), (19, 6), (25, 8)):
        sq, dp, K = sum(v * v for v in loads(CODE.get(f) or LEAD[f], 1).values()), 40 * 1536 * (f in CODE), stateful(N, f)["K"]      # loads grow with the attempts of a batch
        term = lambda sig, n, K=K: log2((f + 1) * (f / sig) ** 2 * (sq + n * dp * dp) * K * K / 128**2) - 129 + 64 - log2(K / a)
        h = held(N, f, f + 1); alt = [r["secs"] - (r["zeros"] / CO.AES + r["zero"] * SE["LABEL"]) * comb(N - 1, f) + r["zeros"] / f * h / 3.6e9 for r in (stateful(N, f), stateful(N, f, f))]
        print((N, f), "%.1f, %.1f, %.1f; all forms on a view for each honest party %.1f | %d keys, %.2g, %.2g" % (term(f + 1, 1), term(1, 1, 32), term(1, f + 1), term(1, f + 1) + log2((2 * f + 1) * sum(1 / x**2 for x in range(1, f + 2))), h, *alt))
    print("a gate among 25, kB sent in calm and beside eight silent, and received: from leaders %.1f, %.1f, %.0f; made like a nonce about %.1f, %.1f, %.0f" % (35.3 / 25, 35.3 / 17, 35.3, 1536 * (130 / 9 + 69 / 25) / 8e3, 1536 * (130 + 69 / 17) / 8e3, 1536 * 199 / 8e3))
    sys.exit(1 if bad else 0)
