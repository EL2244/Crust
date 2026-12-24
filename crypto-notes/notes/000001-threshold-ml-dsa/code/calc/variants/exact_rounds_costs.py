"""Yedoma in fewer rounds: bytes against mean rounds after the message (proofs/exact-fewer-rounds.md).

Run:  python3 exact_rounds_costs.py              (about a minute)
      python3 exact_rounds_costs.py --controls   doubles the values that go toward keepers, trims K again for each mask set, sends marks to all, shows a key
                                                 for each attempt, draws keys on all seeds and blinds in all slots, and folds products that are not joined; the seven counts by hand must then fail
All units are those of exact_seeds_costs.py. An entry gives kB sent; received at a mean number of rounds, for the busiest party with roles in turns.
The form of three rounds (section 5 of the file) is priced by three().
"""
import contextlib
import io
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import ceil, comb, prod, sqrt
from pathlib import Path

from _exact_gates import CODES_P, ZERO, Circuit, entered, fold, fresh, lines, tables, tally, trim

HERE, bad, WRONG = Path(__file__).resolve().parent, [], "--controls" in sys.argv
sys.argv = sys.argv[:1]
Y = {"__file__": str(HERE / "exact_seeds_costs.py"), "__name__": "costs"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "exact_seeds_costs.py").read_text().split('if __name__ == "__main__":')[0], Y)
EB, EP, EQ, low, zed, MISS, MAIN, CO, SE, TP = (Y[x] for x in ("EB", "EP", "EQ", "low", "zed", "MISS", "MAIN", "CO", "SE", "TP"))
Y["LIKE"].update({(10, 3): (7, 3), (5, 1): (3, 1)})
Y["BAND"][3] = Y["band"](4)
NARROW = {f: Y["band"](f + 1, 512) for f in Y["BAND"]}      # gates of nine bits


def covers(M, f, k):      # most keys for covers at a party, as in seed_packed_costs.py
    g = max(g for g in range(1, M + 1) if M - f > g * (k - 1))
    sets = {tuple(sorted(c + (j,))) for i in range(g) for c in combinations(range(i, f + g * (k - 1) + 1, g), k) for j in range(M) if j not in c}
    return max(sum(j in B for B in sets) for j in range(M))


Y["COVERS"][4] = covers(10, 3, 4)
for name in ("place_counts", "part_counts"):
    Y[name] = lru_cache(None)(Y[name])
SLOTS = ((26, 24, 64), (17, 24, 32), (15, 16, 32))      # slots, values of h and of iota for w, K and F
HOT, p = 34 * 31, low * zed
TRIM = Circuit(1); trim(TRIM, (0, 0), [(0, 0)] * 9, (0, 0), ZERO, (0, 0))
again = lru_cache(None)(lambda code: Counter({key: v - 17 * tally(TRIM)[key] * (not WRONG) for key, v in Y["part_counts"](*code, 768, 17, 77)["masks"].items()}))      # a further mask set of K: by (B1) the trim stays with K


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def short(n, times, levels=1):
    """One level on b blocks beside a block of masks, sent 'times' times, then an opening of the whole left vector. Elements of each.
    levels: how many levels of this ring share a digest. (R8) caps their sum of 2b by 128."""
    if n == 0:
        return 0, 0
    b = min(range(1, 64 // levels + 1), key=lambda b: times * (2 * b - 1) + ceil(n / b))
    return 2 * b - 1, ceil(n / b)


def turned(times, rows, full):
    """Products of (B3): one for each h in a value of R, and one for each iota in a value of S. Second, the whole products into which the check joins them.
    Rows join as the engine's dots do, on 26 of the 256 values at a time: a dot for R has all slots of a part as its rows, and a dot for S has one slot."""
    return sum(n * j * 256 * (h + iota * full) for n, (j, h, iota) in zip(times, rows)), ceil(256 / 26) * sum(n * (h + j * iota * full) for n, (j, h, iota) in zip(times, rows))


def sealed(M, f, products, prod_p, joined, slots):
    """The second batch, which has no tie and no link. A product modulo p takes a fiftieth of a whole one to form and to join, and the folds read the joined ones."""
    x, flat, keys = SE["batch"](M, f, int(products), 0, flat=M > 3 * f), M > 3 * f, comb(M - 1, f)
    b = [] if flat else Y["blocks"](int(prod_p if WRONG else joined), x["levels"])
    st = 8 * 1.6 * EP * (Y["values"](b) + M * (2 - flat)) * keys + (slots - 1) * 8 * M * (EB + 1.6 * EP) * keys
    return dict(up=x["sent"] + EP * (Y["values"](b) * (2 * f + 1) / M + (not flat) * (f + 1) / M + M - 1), down=x["down"] + EP * (Y["values"](b) + (not flat) + 1),
                secs=(x["stream"] + st) / CO.AES + x["secs"] + (0.02 * prod_p + (not flat) * 2.5 * joined) * TP, rounds=0, levels=len(b), values=Y["values"](b))


def owned(M, f, h):
    """Keys of the f + 1 keepers at a party that is a keeper with chance h, in units of all its seeds. A key lies on the sets without its keeper."""
    r = 1 if WRONG else comb(M - 2, f) / comb(M - 1, f)
    return h * (1 + f * r) + (1 - h) * (f + 1) * r


def meets(M, T, slots, carry):
    """Slots that the wires of a lock meet, by Tables 1 and 2 of proofs/exact-on-slots.md and as in exact_slots_costs.py: the marks of w or the rows of Band,
    the marks of all parts (w and F share a slot, and a carried K has its own), the rows modulo p (spread if T = M) and the rows of Low (nonce, gate and key). The mask of a level in slot 1 is left out."""
    marks = min(1 + carry, slots)
    return (slots if T == M else 1,) * 4 if WRONG else (1, marks, slots if T == M else marks, min(3, slots))


ONE = (0.009, Y["band"](1)[1] + 3)      # the band under one exact mask of ten bits: its share of passes (exact_rounds_three.py) and its places


def three(M, f, T, slots, k, eager, ahead=False, fixed=False):
    """The low part opens beside Shift, on panels. No part is carried, w has 33 slots, and each attempt has a mask from an open top with 14 more kept bits a place.
    Round 3 has three locks for each position and Release for the eager ones. ahead: the tops of the next block open in round 3, and are spent."""
    flat, code, s, half, q = T > 3 * f, Y["LIKE"].get((M, f), (M, f)), slots if T == M else 1, 1.0 if fixed else (f + 1) / T, 1 - p * (1 - MISS)
    nb, rows = 1 / (1 - q ** k), ((33, 24, 64), (20, 20, 64))
    run, lazy = k * nb, (q ** eager - q ** k) * nb
    a = run + ahead * k
    t, pc = Y["load"](code, (33, 20, 100), False, a, a), Y["place_counts"](*code)["nonce"]
    for key in ("kept", "open1", "open2", "in_q", "products"):
        t[key] += 1536 * a * (pc.get(key, 0) + {"kept": 5, "products": 5, "open1": 6}.get(key, 0))      # digits 14 to 19 open on kept lines only
    t["lines"] += 1536 * a / Y["KEEP_Q"]
    extra = Counter() if flat else Counter(prod_p=a * 53 * 512, kept=a * 53 * HOT, products=a * 53 * HOT)
    per = ceil(32 / slots) * slots / a
    u, d, w = Y["ahead"](M, f, t + extra, 0, slots)
    b = Y["batch"](M, f, t["products"] * per, (t["in_q"] + t["in_p"]) * per, t["prod_p"] * per, M > 3 * f, slots)
    if not flat:
        x = sealed(M, f, extra["kept"] * per, *[v * per for v in turned((a, a), rows, True)], slots)
        b = {key: b[key] + x[key] for key in b}
    fetch = lambda n: flat * sum(ceil(j / n) * h for j, h, _ in rows) * 10 / 8
    up = a * 768 + run * (53 * 10 / 8 + fetch(s) + 4416 * (f + 1) / T + (EB + EP + EQ) * (f + 1)) + (eager * nb + lazy) * 3680 * half + ONE[0] * (EQ * (f + 1) + (3680 + ONE[1] * 23 / 8) * half)
    down = a * 768 + run * (53 * 10 / 8 + fetch(1) + 4416)
    secs = 8 * 1.6 * run * (fetch(1) + sum(z * (owned(M, f, half) + (f + 1) * n) for z, n in zip((EB / 1.6, EP, EQ), (*meets(M, T, slots, False)[1:3], min(2, slots))))) * comb(M - 1, f) / CO.AES
    secs += run * ((2 + flat) * comb(M - 1, f) * SE["LABEL"] + flat * sum(j * h + i for j, h, i in rows) * TP * 0.2 + 1536 * 121e-9)      # each position has labels for keys and blinds, among 3f + 1 also for masks, and rows modulo p and q
    return dict(up=(u + b["up"] / per + up) / 1e3, down=(d + b["down"] / per + down) / 1e3, post=up / 1e3, secs=w + b["secs"] / per + secs, a=a, y=a,
                rounds=(1 + 2 * nb if ahead else 3 * nb) + lazy + ONE[0], at=f"three rounds, k {k}, eager {eager}" + ", tops ahead" * ahead)


def plan(M, f, T, slots, k, form, turn="none", eager=0, early=False, carry=True, chain=False, ride=False, narrow=False, fixed=False, verdicts=False):
    """form: staged (w first) or whole (all parts at once). turn: none, half or full (keys turned to each slot ahead).
    eager: positions whose low part rides with their marks. early: the level rides with the marks. chain: marks of later positions wait for a refusal. ride: Top of the next block travels under the chain.
    fixed: the same f + 1 parties are keepers each time. verdicts: the printed checks in place of locks (the control)."""
    flat, code, s = T > 3 * f, Y["LIKE"].get((M, f), (M, f)), slots if T == M else 1
    share, mean = (NARROW if narrow else Y["BAND"])[f]
    none, noz = (1 - low) ** k, (1 - p) ** k
    ok = 1 - (1 - p * (1 - MISS)) ** k if verdicts else (1 - noz) * (1 - MISS)      # a miss at the count closes the run
    a, e1, e2, e3, half, keep = k / ok, none / ok, (noz - none) / ok, (1 - noz) / ok, 1.0 if fixed else (f + 1) / T, (f + 1) * (2 if WRONG else 1)
    linear = turn == "full"
    hot = (True, True, True) if linear or chain and not flat else (form == "whole" and carry and not flat, False, False)      # parts whose table is held as one vector
    assert (not (eager or chain) or form == "whole") and (not eager or flat or linear) and (chain or not ride)
    reach = lambda i: (1 - p) ** min(i, k if chain else eager)      # the chance that the marks of position i + 1 may show
    y = a if not carry else (k * low if form == "staged" else sum(low * reach(i) for i in range(k))) / ok
    uses = y if form == "staged" else a      # mask sets of K
    J, reuse = (MAIN, True) if carry else ((26, 20, 77), False)
    rows = SLOTS if carry else ((26, 24, 64), (20, 20, 64))
    t = Y["load"](code, J, reuse, a, y)
    if carry:
        for key, v in again(code).items():
            t[key] += (uses - y) * v
    times = (a, y, a) if carry else (a, a)
    tabs = (a, uses, a) if carry else (a, a)
    extra = Counter(prod_p=sum(n * j * 256 * {"none": 0, "half": 1, "full": 2}[turn] for n, (j, _, _) in zip(times, rows)), kept=sum(n * j * HOT * h for n, (j, _, _), h in zip(tabs, rows, hot)))
    extra["products"] = extra["kept"]
    K = ceil(32 / slots) * slots
    per = K / a
    u, d, w = Y["ahead"](M, f, t + extra, e3, slots)
    b = Y["batch"](M, f, (t["products"] + extra["kept"] * (turn == "none")) * per, (t["in_q"] + t["in_p"] + e3 * 1536 * (9 if narrow else 10) * f) * per, t["prod_p"] * per, M > 3 * f, slots)
    if turn != "none":      # a second, sealed batch with no tie
        x = sealed(M, f, max(extra["kept"], 1) * per, *[v * per for v in turned(times, rows, linear)], slots)
        b = {key: b[key] + x[key] for key in b}
    up = down = drawn = 0.0
    nodes = 0      # the largest sum of 2b in one ring under one digest
    def send(n, size, sent=None, mask=True):
        nonlocal up, down, drawn
        up += n * (size if sent is None else sent); down += n * size; drawn += n * size * mask
    cut = EB - EB / 1.6      # drawn counts 1.6 bytes of stream for a byte of residues, and an element in bits takes its bytes flat
    one, marks, modp, modq = meets(M, T, slots, carry)
    def key(n, size, met, bits=True, wires=1):      # one value toward each keeper. A lock has a key in one slot and a blind for each wire in the met slots, and a reverse lock (no wires) has its key in these
        nonlocal up, drawn
        up += n * size * keep; drawn += n * (size - bits * cut) * (owned(M, f, half) * (1 if wires else met) + (f + 1) * met * wires)
    def verdict(n, size):
        nonlocal up, down, drawn
        up += n * size * (T - 1); down += n * size; drawn += n * size * T * s
    tested = y if form == "staged" else a
    jw, jy = rows[0][0], sum(j for j, _, _ in rows[1:])
    fetch = lambda ps, q: sum(ceil(j / q) * h for j, h, _ in ps) * 10 / 8
    send(a, 768, 768, False)
    up += ride * k * 768
    send(1, (a * jw + tested * jy) * (11 if verdicts or WRONG else 10) / 8, (a * jw + tested * jy) * 11 / 8, False)      # Shift and Mark; under locks marks go to the coordinator only
    if turn == "none":
        if flat and form == "staged":
            send(y, fetch(rows[:1], 1), fetch(rows[:1], s)); send(y if k > 1 or not verdicts else e3, fetch(rows[1:], 1), fetch(rows[1:], s))
        else:
            send(a, fetch(rows[:1], 1), fetch(rows[:1], s)); send(y if verdicts else a, fetch(rows[1:], 1), fetch(rows[1:], s))
    shown = e3 * bool(eager or chain)      # keys that proofs show to a keeper: lock 1 of a pick, at most, and each refusal on w that ran. Names in proofs are not counted
    if form == "whole" and carry:
        key(a, EB, one); key(a, EB, one, wires=0)      # the wrap of the marks of K and F, and the key that shows a refusal on w
        shown += a if WRONG else (1 - low) * sum(reach(i) for i in range(k)) / ok
    down += shown * 32 * half
    if eager or chain:
        n = (a if chain else eager / ok)
        key(n, EB, marks, wires=0); up += n * 32 * half * carry
    pp = 0 if linear else sum(j * h + i for j, h, i in rows) if turn == "none" else sum(j * i for j, _, i in rows)
    pb = sum(3 * j * (not h) for (j, _, _), h in zip(rows, hot))
    lazy = e3 * (1 - (1 - (1 - p) ** eager) / (1 - noz))
    calls = eager / ok + lazy
    if verdicts:
        if flat:
            if k == 1: verdict(y, EP + EB); verdict(e3, EP + EB + EQ)
            else: verdict(e3, EP + EB); verdict(e3, EQ)
            r = (3, 5, 8 + (k > 1))
        else:
            bp, bb = Y["blocks"](pp, 4), Y["blocks"](pb, 3)
            send(e3, Y["values"](bp) * EP + Y["values"](bb) * EB); send((y - e3) * (k == 1), (2 * bp[0] - 2) * EP); send(e3, EP + EB); verdict(e3, EP + EB); verdict(e3, EQ); drawn += e3 * (EP + EB) * T
            r = (4, 7, 15 + (k > 1))
        verdict(e3 * share, EQ)
        band = 2
    else:
        if not flat and not linear:
            n = (tested if early else e3) / e3
            for count, size, bits in ((pp, EP, False), (pb, EB, True)):
                lv, op = short(count, n, k if early else 1)
                nodes = max(nodes, (lv + 1) * (k if early else 1) * (lv > 0))
                send(e3 * n, lv * size); send(e3, op * size, mask=False); drawn += e3 * n * (op * size - bits * cut * (lv + op))      # each level needs its block x0, and only the pick opens
        folds = not flat and not linear
        key(calls, EB, marks, wires=1 + (folds and pb > 0)); key(calls, EP, modp, False, 1 + folds); key(e3, EQ, modq, False); key(e3 * share, EQ, one, False)      # a short check leaves two wires
        gap, go = 2 - early if not flat and not linear else 0, turn == "none" and not flat
        r = (3 + go, 5 + go, 7 + go + gap) if form == "staged" else (3 + go - ride, 3 + go - ride, 5 + go + gap - (e3 - lazy) / e3)
        band = 1
    up += calls * 4416 * half + e3 * share * mean * 23 / 8 * half + 3680 * half
    down += e3 * 4416 + e3 * share * mean * 23 / 8
    keys, wrap, level = comb(M - 1, f), form == "whole" and carry, 0 if flat or linear else tested if early else e3
    masks = level if turn != "none" else y if flat and form == "staged" else a
    labels = masks + level + (a if wrap or chain else calls) + (a if wrap else calls)      # each attempt has its own labels, for masks, x0, keys and blinds
    work = 0.2 * calls if flat else 1.5 * (tested if early else calls) + calls      # of the 2.5 products of a short check, one follows the coin, for the pick only
    secs = 8 * 1.6 * drawn * keys / CO.AES + labels * keys * SE["LABEL"] + work * pp * TP + calls * 1536 * 121e-9
    return dict(up=(u + b["up"] / per + up) / 1e3, down=(d + b["down"] / per + down) / 1e3, post=up / 1e3, postdown=down / 1e3, secs=w + b["secs"] / per + secs, a=a, y=y, nodes=nodes, shown=shown, drawn=1.6 * drawn, load=t, parts=sum(times), pp=pp,
                rounds=e1 * r[0] + e2 * r[1] + e3 * (r[2] + band * share) - (e3 - 1) * verdicts,
                at=f"{form}, k {k}" + f", turn {turn}" * (turn != "none") + f", eager {eager}" * bool(eager) + ", early level" * early + ", chain" * chain + ", Top rides" * ride + ", no K carried" * (not carry))


def plans(M, f, T, slots, turns=("none", "half", "full"), rides=True, **o):
    flat, out = T > 3 * f, []
    for k in range(1, 25):
        for turn in ("none",) if flat else turns:
            for form in ("staged", "whole"):
                for carry in (True, False) if form == "whole" else (True,):      # a staged form with no K would have a Shift of 20 values
                    for early in (False, True) if form == "whole" and not flat and turn != "full" else (False,):
                        for eager in range(k + 1) if form == "whole" and (flat or turn == "full") else (0,):
                            for chain, ride in ((False, False), (True, False), (True, True))[:1 + (form == "whole") * (1 + rides)]:
                                out += [plan(M, f, T, slots, k, form, turn, eager, early, carry, chain, ride, **o)] if eager <= k else []
    return out


pick = lambda res, r: min((x for x in res if x["rounds"] <= r), key=lambda x: x["up"], default=None)
show = lambda x: "-" if x is None else "%.0f; %.0f at %.1f" % (x["up"], x["down"], x["rounds"])
if __name__ == "__main__":
    print("1. Controls: with the printed checks the model returns the printed rows")
    for M, f, T, s, k, want in ((17, 8, 17, 1, 1, (285, 34.0)), (17, 8, 17, 1, 8, (529, 17.9)), (25, 8, 25, 9, 1, (49, 22.2)), (25, 8, 17, 9, 8, (93, 17.9))):
        x, z = plan(M, f, T, s, k, "staged", verdicts=True), Y["row"](M, f, T, s, k=k)
        check(f"{T} of {M} online, {k} at once: {show(x)}, the script of Yedoma {show(z)}, printed {want}", abs(x["up"] / want[0] - 1) < 0.012 and abs(x["rounds"] - want[1]) < 0.06 and abs(x["down"] / z["down"] - 1) < 0.01)
    x = plan(25, 8, 25, 9, 1, "whole", eager=1, carry=False)
    by_hand = 3 * x["a"] + (1 + Y["BAND"][8][0]) / (1 - MISS)
    check("one eager attempt at a time takes three rounds if it fails and four and the band if not: %.2f, by hand %.2f" % (x["rounds"], by_hand), abs(x["rounds"] - by_hand) < 0.02)
    lock = plan(25, 8, 25, 9, 1, "staged")["post"] - plan(25, 8, 25, 9, 1, "staged", verdicts=True)["post"]
    hand = (9 * (64.5 + 32 * 1.286) * 1.004 + 0.62 * 100 - 24 * (1.62 * 64.5 + (96.5 + 0.286 * 32) * 1.004)) / 1e3
    check("locks in place of three Verdicts change the bytes after the message by %.2f kB among 25, by hand %.2f" % (lock, hand), abs(lock - hand) < 0.03)
    x = plan(25, 8, 25, 9, 4, "whole", eager=3, chain=True, ride=True)
    nb, h = 1.004 / (1 - 0.8047 ** 4), 9 / 25      # blocks, and the share of keepers; a block has four tops, Fetch, Shift, Mark, three values a keeper and three eager positions
    lazy = 1.004 * 0.8047 ** 3 * 0.1953 / (1 - 0.8047 ** 4)
    hand = (4 * 768 + nb * 4 * (768 + (3 * 24 + 2 * 24 + 2 * 16) * 1.25 + 58 * 11 / 8 + 3 * 9 * 32 + 64 * h * 0.5) + (3 * nb + lazy) * (9 * 64.5 + 4416 * h) + 1.004 * (1.286 * 9 * 32 + 0.286 * Y["BAND"][8][1] * 23 / 8 * h) + 3680 * h) / 1e3
    check("blocks of four, three eager, chain and ride among 25: %.1f kB after the message in %.2f rounds, by hand %.1f in %.2f" % (x["post"], x["rounds"], hand, 2 * nb + 1.004 * 2.286 + lazy),
          abs(x["post"] - hand) < 0.15 and abs(x["rounds"] - (2 * nb + 1.004 * 2.286 + lazy)) < 0.02)
    odds, keys = (0.6843, 0.1204, 0.1953), 0      # a position fails on w, fails on K or F only, or passes; under chain nothing runs after the first that passes
    for case in product(range(3), repeat=4):
        ran = case[:case.index(2)] if 2 in case else case
        keys += prod(odds[i] for i in case) * (ran.count(0) + (2 in case))
    check("there a keeper is shown %.2f keys for a signature; over all 81 cases of a block %.2f" % (x["shown"], nb * keys), abs(x["shown"] - nb * keys) < 0.02)
    hand = (nb * 4 * (768 + (26 * 24 + 17 * 24 + 15 * 16) * 1.25 + 58 * 10 / 8) + nb * keys * 32 * h + 1.004 * (4416 + 0.286 * Y["BAND"][8][1] * 23 / 8)) / 1e3
    check("there a party receives %.2f kB after the message, with no marks; by hand %.2f" % (x["postdown"], hand), abs(x["postdown"] - hand) < 0.02)
    own = (9 * (1 + 8 * 16 / 24) + 16 * 9 * 16 / 24) / 25      # a key lies on all seeds of its keeper and on 16 of 24 at the others
    # Nine blinds lie in one slot for wrap and lock 3, two for lock 1 in bits, nine for lock 1 modulo p and three for lock 2. The key of refused lies in one slot and that of chain in two.
    hand = nb * 4 * ((26 * 24 + 17 * 24 + 15 * 16) * 2 + 32 * (own + 9) + 32 * (1 + 2) * own) + (3 * nb + lazy) * (32 * (own + 18) + 52 * (own + 81)) + 1.004 * 51.2 * (own + 27 + 0.286 * (own + 9))
    check("there a seed gives %.1f kB of stream after the message, with no blind for the two reverse locks; by hand %.1f" % (x["drawn"] / 1e3, hand / 1e3), abs(x["drawn"] / hand - 1) < 0.002)
    raw, joined = turned((32, 7.5, 32), SLOTS, True); z = sealed(17, 8, 32 * 58 * HOT, raw, joined, 1)
    check("a full turn of 32 attempts among 17 joins %.1f million products modulo p into %d, on %d levels with %d values; by hand 741,480, 7 and 84" % (raw / 1e6, joined, z["levels"], z["values"]), (joined, z["levels"], z["values"]) == (741480, 7, 84))
    c, m, wire = Circuit(1), CODES_P[17, 8], (0, 0)
    for line, _, _ in lines(c, m, fresh(m, 10, -99), 1023, [[([wire] * 10, 1023)]] * m["k"]): tables(c, fold(c, line, 10, 11), wire)
    u, hand = Y["ahead"](17, 8, again((17, 8)), 0, 1)[0] * 8, 17 * (tally(c, m["k"])["kept"] + 10 * entered(m) / 17)
    check("a further mask set of K takes %.0f bits among 17, and its line, fold and tables on the wires of K %.0f" % (u, hand), abs(u - hand) < 1)
    if WRONG:
        print(len(bad), "checks fail")
        sys.exit(len(bad) != 7)
    print("   share of passes at which the band opens, gates of ten and nine bits:", {f: "%.3f, %.3f" % (Y["BAND"][f][0], NARROW[f][0]) for f in sorted(NARROW)})
    AT, NODES = (4.5, 5, 6, 7, 8, 12, 16, 24), []
    for title, cells in (("2. All M online, M > 3f, on slots", ((4, 1, 4, 2), (10, 3, 10, 4), (13, 4, 13, 5), (25, 8, 25, 9))),
                         ("3. M prepare on slots, 2f + 1 online", ((4, 1, 3, 2), (10, 3, 7, 4), (13, 4, 9, 5), (25, 8, 17, 9))),
                         ("4. 2f + 1 on all seeds", ((3, 1, 3, 1), (5, 2, 5, 1), (9, 4, 9, 1), (17, 8, 17, 1), (25, 12, 25, 1)))):
        print("\n" + title + ": within", AT, "rounds")
        for c in cells:
            res = plans(*c)
            NODES.extend(x["nodes"] for x in res)
            print("  ", c, "|", " | ".join(show(pick(res, r)) for r in AT))
            base = lambda **o: " | ".join(show(Y["row"](*c, k=k, **o)) for k in (1, 2, 4, 8, 16))
            print("      the base, 1, 2, 4, 8 and 16 at once:", base(), *(["; with a round of approval:", base(approve=True)] if c[2] == c[0] and c[3] > 1 else []))
            for r in (4.5, 5, 6, 8, 12):
                x = pick(res, r)
                if x: print(f"      at {r}: {x['at']}; {x['a']:.1f} attempts, {x['y']:.2f} kept parts, {x['post']:.0f} kB after the message, {x['secs']:.2g} core-seconds")
            x = min(res, key=lambda x: x["rounds"] + x["up"] / 2e3)
            print("      near the fewest rounds:", show(x), x["at"])
            for name, o in (("the same keepers each time", dict(fixed=True)), ("nothing rides", dict(rides=False))) + (("gates of nine bits", dict(narrow=True)),) * (c[1] >= 8):
                more = plans(*c, **o)
                NODES.extend(x["nodes"] for x in more)
                print("      " + name + ":", " | ".join(show(pick(more, r)) for r in AT), flush=True)
            tri = [three(*c, k, e, ahead) for k in range(1, 31) for e in range(k + 1) for ahead in (False, True)]
            print("      three rounds, within 3.1, 3.3, 3.5, 4, 4.5 and 5:", " | ".join(show(pick(tri, r)) for r in (3.1, 3.3, 3.5, 4, 4.5, 5)))
            for r in (3.3, 3.5, 4):
                x = pick(tri, r)
                print(f"         at {r}: {x['at']}; {x['a']:.1f} attempts, {x['post']:.0f} kB after the message, {x['secs']:.2g} core-seconds")
    free = 7 * (short(26 * 64 + 32 * 32, 7 / (1 - (1 - p) ** 7))[0] + 1)      # seven levels modulo p on a half turn, each with its cheapest b
    print()
    check(f"the levels of one ring under one digest have a sum of 2b of {max(NODES)} at most in all forms priced, where the cap is 128 and seven levels with no cap take {free}", max(NODES) <= 128 < free)
    sys.exit(1 if bad else 0)
