"""Yedoma for large groups in fewer rounds: bytes against mean rounds after the message (proofs/exact-large-rounds.md).

Run:  python3 exact_large_rounds.py              (about two minutes)
      python3 exact_large_rounds.py --controls   counts each value toward keepers twice, and the counts by hand must then fail
Units are those of exact_large_costs.py and _large.py. An entry gives kB sent; received by a party, as a mean over turns of keepers and dealers.
"""
import contextlib
import io
import sys
from collections import Counter
from functools import lru_cache
from math import ceil, comb, log2
from pathlib import Path

import _exact_gates as EG
from _large import Large
from _large_codes import CODES

HERE, bad, WRONG = Path(__file__).resolve().parent, [], "--controls" in sys.argv
sys.argv = sys.argv[:1]
X = {"__file__": str(HERE / "exact_large_costs.py"), "__name__": "costs"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "exact_large_costs.py").read_text().split('if __name__ == "__main__":')[0], X)
counts, row, band, S = X["counts"], X["row"], X["band"], X["space"]
low, zed, MISS = S["low"], S["zed"], S["MISS"]
p, BAND = low * zed, band(1)
RAW = dict(X["RAW"], Y=(1280, 1520, 20, (2, 2, 2, 4, 6), (6, 5)), v=(1536, 1536, 33, (2, 2, 2, 4, 6), (6, 5)))      # Y: the whole nonce as one part. v: the low part in three rounds
PLACE = {"w": (6, 5, 24), "v": (6, 5, 24), "K": (5, 5, 24), "F": (5, 4, 16), "Y": (6, 5, 20)}      # digits of a coefficient's index, and the values of h


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


@lru_cache(None)
def sorting(part):
    kind, (n, raw, J, fan, _) = "w" if part in "wv" else "y", RAW[part]
    full, width = 8, 11 if kind == "w" else 10
    for x in fan: full *= x
    caps, late = EG.caps_for(full, kind, J, 8, fan, 100 if part == "v" else 77 if part in "wKF" else 80); c = EG.Circuit(1)
    ok, slots = EG.sort(c, [(0, 0)] * raw + [EG.ZERO] * (full - raw), [[(0, 0)] * width] * raw + [[EG.ZERO] * width] * (full - raw), J, 8, list(fan), caps, late); t = EG.tally(c)
    return dict(kept=t["kept"], rows=t["products"] - (J * 8 * (width + 1) - 2) * (raw // 8))
filled = lru_cache(None)(lambda x: sum(comb(RAW[x][1], i) * EG.KEEP_Q**i * (1 - EG.KEEP_Q)**(RAW[x][1] - i) for i in range(RAW[x][0], RAW[x][1] + 1)))
TRIM = EG.Circuit(1); EG.trim(TRIM, (0, 0), [(0, 0)] * 9, (0, 0), EG.ZERO, (0, 0)); TRIM = EG.tally(TRIM)["kept"]


def ahead(N, f, g, w, lanes, made, masks, gates, keys, size=2, turn="full", hot="wvKFY", digit=0.0, kits=(0, 0), lane=False, fixed=False, merged=False):
    """Bytes before the message, for one signature. made: parts of each kind. masks: mask sets with tables of each kind. gates: gates of ten bits.
    keys: (blinds over bits, keys that keepers own, blinds modulo p, blinds modulo q in one slot, blinds modulo q in all slots), each toward all keepers.
    lane: blinds and keys over bits lie in the lane of their attempt. fixed: the figures of a party that always keeps. merged: one batch makes attempts and the next parts.
    turn: none, w (a half turn of the low part only), half or full. hot: parts whose table is held as one vector. digit: masks of fourteen bits with the low four in bits too, for the form in three rounds.
    kits: bytes of whole values in slots, which mask levels and opened vectors."""
    e, c, fill, part = Large(N, f, g, None, w, lanes, g == 2), counts((N, f)), 1.02, Counter()
    gate, D, tied = Large(N, f, g, None, w, lanes).gate(), counts((N, f))["numbers"], Counter()
    first = "w" if "w" in made else "v"
    a = made[first]; sigs = size * e.k * e.l / a
    res = lambda n: dict(n=n, kind="residue")
    def add(name, times, unit): part[name, 0] += times * unit[0] / 8; part[name, 1] += times * unit[1] / 8
    def line(name, times, kept, bits, late_batch, late=False):
        tied[late_batch] += times * bits * (fill * (D - late) + late)
        times *= fill; add(name, times * kept, gate); add(name, times * bits * (D - late), e.owned(chosen=True)); add(name, times, e.mixed(D, bits))
    def toward(name, n, kept):      # a line that absorbs a difference, which opens toward its dealer
        line(name, n, kept, 23, True, True); add(name, n, (e.opened(**res(23))[0], 23 / N)); add(name, 23 * n, (e.owned()[0] + 1 / N, e.owned(chosen=True)[1]))
    nonces = sum(made[x] * RAW[x][1] for x in made if x not in "wv")
    line("nonces", nonces, c["nonce"]["kept"] + 1, 23, False); add("nonces", 3 * nonces, e.opened())
    n = 1536 * a
    toward("rounding", n, c["rounding"]["kept"])
    kept, modp, turned = nonces * (c["nonce"]["products"] + 1) + n * c["rounding"]["products"], 0, 0
    for x, t in made.items():
        (_, raw, J, _, dig), s, mask = RAW[x], sorting(x), c["mask", "w" if x in "wv" else "y"]
        turns = turn in ("half", "full") or turn == "w" and x == "w"
        if turns: dig = PLACE[x][:2]
        add("sorting", t * s["kept"], gate); kept += t * s["rows"]
        line("digits", 2 * J * t * 123 / 104, c["digit"]["kept"], 10, x in "wv"); add("digits", 2 * J * t * 123 / 104 * 4 + J * t * 12, e.opened())
        add("digits", J * t * sum(2**i - 1 for i in dig), e.gate(**res(10)))
        line("masks", J * t, mask["kept"], 10, x in "wv" or lane and x in "FY"); line("masks", J * (masks[x] - t), mask["kept"] - TRIM, 10, True)
        moves = x == "K" and masks[x] > t or lane and x in "FY"      # a payload is kept times nu, and moves into the batch of its attempt
        add("masks", J * 10 * t * moves, gate); add("masks", J * 12 * a * moves, e.by_values(products=False))
        add("tables", J * masks[x] * mask["rows"] * 31 * (x in hot), gate); kept += J * masks[x] * mask["rows"] * 31 * (x in hot)
        if not turns:
            add("masks", J * (a if x == "K" and keys[0] else t) * ceil(raw / 2**dig[0]), e.drawn(10, "residue"))      # masks of Fetch. With locks those on K belong to the attempt
            continue
        index, full = 9 * sum(dig) * (x not in "wv"), turn == "full"      # the index of a coefficient travels as a payload
        add("sorting", J * t * index, gate); add("turn", J * t * (PLACE[x][2] + 256 + full * (2**dig[0] + 256)), e.gate(**res(10)))
        kept += J * t * index; modp += J * t * (PLACE[x][2] + full * 2**dig[0]); turned += J * t * 256 * (PLACE[x][2] + full * 2**dig[0])
    sq = (e.drawn(**res(23))[0] + e.opened(**res(23))[0], e.drawn(**res(23))[1] + 2 * 23 * e.out / N / e.k)
    add("gate", gates * 1536 * 10, sq); add("gate", gates * 1536, e.gate(**res(23)))
    add("digit", digit * 1536 * 14, sq); add("digit", digit * 1536 * 2, e.gate(**res(23)))      # the mask and its low digit
    toward("digit", digit * 1536 / 5, 5 * (c["key"] - c["digit"]["kept"] - 10)); add("digit", digit * 1536 * 14, gate)      # bits of five digits from one line, and the rule at the lone point
    wire = lambda rest: e.listed(N - e.d - 2, rest)      # elements that a dealer lists for one wire
    bit, keep = e.ell * w / e.k, f + 1
    blind = e.drawn(e.ell) if lane else (bit * wire(e.k * (1 - 1 / w)) / e.out, bit * (e.out - e.k / w) / N)
    own = e.owned(e.ell) if lane else (bit * wire(e.k * (1 - 1 / w)) / N, bit * (N - e.d - 2 + e.k * (1 - 1 / w)) / N)
    add("keys", keep * keys[0], blind); add("keys", keep * keys[1], (own[0] * (N / keep if fixed else 1), own[1]))      # a keeper lists its own keys
    add("keys", keep * (keys[2] * 260 + keys[3] * 256), e.drawn(1, "residue"))
    add("keys", keep * keys[4] * 256, (wire(e.k - 1) / e.out, (e.out - 1) / N))
    add("kits", 8 * sum(kits), e.drawn(1, "residue"))
    small, dealers = sum(made[x] * RAW[x][2] for x in made), CODES[N, f][0]
    entries = (kept + small * 400 + keep * (keys[0] + keys[1]) * e.ell * (1 if lane else e.l)) * sigs / e.k / e.l
    both = ((1, tied[True] + tied[False], 3 * 1536 * (14 * digit + 10 * gates)),)
    for share, bits, squares in both if merged else ((n / (n + nonces), tied[True], 1536 * digit), (nonces / (n + nonces), tied[False], 3 * 1536 * (14 * digit + 10 * gates))):
        z = e.batch(2 * share * entries, (), bits * sigs, dealers, ((32.5, (small * 45 + modp / (2 - merged)) * sigs / e.k), (32, squares * sigs / e.k + 1)), n_p=20)
        part["batch", 0] += z["sent"] / sigs; part["batch", 1] += z["down"] / sigs
    part["batch", 0] += 32 * dealers / N / sigs; part["batch", 1] += 32 * dealers / sigs      # the note that goes with an input in points
    if turn != "none":      # one sealed batch turns the parts and attempts of the two before it. Its weights join along the rotations
        z, bits_only = e.batch(1, (), 0, None, ((32.5, modp * sigs / e.k),)), e.batch(1)      # by (B3') the turn has no ring of bits
        z = dict(z, sent=z["sent"] - bits_only["sent"] + bits_only["up"]["echoes"], down=z["down"] - bits_only["down"] + bits_only["parts"]["echoes"])
        part["batch", 0] += z["sent"] / sigs; part["batch", 1] += z["down"] / sigs; long = 3 + (turn == "full") + z["rounds"]      # the salts, Deal, one or two rounds of places, the check
    wires, wk = entries / sigs, Large(N, f, g, None, w, lanes).work()
    secs = 3 * wires * wk["products"] / 2e10 + 3 * wires * wk["stream"] * w / 3.7e10 + ((tied[True] + tied[False]) * (4 + 9.5 / N) + 2 * wires * w * 5) * 14e-9 + turned * 27 / e.k / 1e9
    held = sum(RAW[x][2] * (2560 * (turn in ("half", "full") or turn == x) + c["mask", "w" if x in "wv" else "y"]["rows"] * 31 * w / lanes * (x in hot)) for x in made) / e.k / 8e3 + keep * ((keys[0] + keys[1]) * e.ell * w / (lanes if lane else 1) + keys[2] * 260) / a / e.k / 8e3
    return part, e, (secs, held, long if turn != "none" else 0, sigs)


def short(n, times, wide, levels):
    """One level on b blocks, sent 'times' times, then an opening of the left vector, whose entries are 'wide' times as long. The levels under one digest have a sum of 2b of 128 at most."""
    if n == 0: return 0, 0
    b = min(range(1, 64 // levels + 1), key=lambda b: times * (2 * b - 1) + wide * ceil(n / b))
    return 2 * b - 1, ceil(n / b)


def plan(N, f, T, g, k, form="whole", turn="full", eager=0, early=False, carry=True, chain=True, ride=True, w=8, lanes=4, fixed=False, size=2, joint=False, merged=False, plain=False):
    """Blocks of k in the forms of section 2 of exact-fewer-rounds.md for 2f + 1 parties: a full turn, or a short check before lock 1.
    joint: one lock modulo p for a block. plain: blinds and keys keep one bit in a slot also where lanes serve."""
    ok, q, linear = (1 - (1 - p) ** k) * (1 - MISS), 1 - p, turn == "full"
    a, e1, e2, e3 = k / ok, (1 - low) ** k / ok, (q ** k - (1 - low) ** k) / ok, (1 - q ** k) / ok
    reach = lambda i: q ** min(i, k if chain else eager)
    y = a if not carry else (k * low if form == "staged" else sum(low * reach(i) for i in range(k))) / ok
    lazy = e3 * (1 - (1 - q ** eager) / (1 - q ** k)); calls = eager / ok + lazy
    linked, wrap, tested = (a if chain else eager / ok), form == "whole" and carry, y if form == "staged" else a
    made = dict(w=a, K=y / filled("K"), F=a / filled("F")) if carry else dict(w=a, Y=a / filled("Y"))
    masks = dict(made, K=a) if wrap else made
    hot = "wKFY" if linear or chain else "w" * wrap
    flat = {x: turn == "none" or turn == "w" and x != "w" for x in made}      # parts that take Fetch
    dims = {x: (RAW[x][2], ceil(RAW[x][1] / 2**RAW[x][4][0]), 2**RAW[x][4][0]) if flat[x] else (RAW[x][2], PLACE[x][2], 2**PLACE[x][0]) for x in made}
    pp = 0 if linear else sum(j * h + i if flat[x] else j * i for x, (j, h, i) in dims.items())
    pb = sum(3 * j * (x not in hot) for x, (j, _, _) in dims.items())
    n = (tested if early else e3) / e3
    (lp, op), (lb, ob) = short(pp, n, 1, k if early else 1), short(pb, n, w, k if early else 1)
    level, opened = 32.5 * lp + 32 * lb, 32.5 * op + 32 * w * ob
    part, e, turned = ahead(N, f, g, w, lanes, made, masks, e3 * 1.002, (a * (1 + wrap), a * (wrap + (chain or eager > 0)), a, e3, e3), size, turn, hot, kits=(a * opened, a * level), lane=linear and form == "whole" and not plain, fixed=fixed, merged=merged)
    keep, half, pan = (f + 1) * (1 + WRONG), 1.0 if fixed else (f + 1) / N, 1.0 if fixed else (e.d + 1) / N
    jw, jy = dims["w"][0], sum(dims[x][0] for x in dims if x != "w")
    both = a * 768 + a * sum(j * h * flat[x] for x, (j, h, _) in dims.items()) * 10 / 8 + e3 * (n * level + opened)
    up = both + (a * jw + tested * jy) * 11 / 8 + ride * k * 768 + keep * (32 * (2 * a * wrap + linked + e3 * (1 + BAND[0])) + 32 * calls + 32.5 * (1 / ok if joint else calls)) + linked * 32 * half * carry
    up += pan * (calls * 4416 + e3 * BAND[0] * BAND[1] * 23 / 8 + 3680)
    shown = e3 * bool(eager or chain) + wrap * (1 - low) * sum(reach(i) for i in range(k)) / ok
    down = both + (a * jw + tested * jy) * 10 / 8 + a * 272 + e3 * (4416 + BAND[0] * BAND[1] * 23 / 8) + shown * 32 * half
    gap, go = (0 if linear else 2 - early), turn == "none"
    r = (3 + go, 5 + go, 7 + go + gap) if form == "staged" else (3 + go - ride, 3 + go - ride, 5 + go + gap - (e3 - lazy) / e3)
    return done(part, turned, up, down, e1 * r[0] + e2 * r[1] + e3 * (r[2] + BAND[0]), a, y,
                f"{form}, k {k}, turn {turn}" + f", eager {eager}" * bool(eager) + ", early level" * early + ", chain" * chain + ", ride" * ride + ", no K" * (not carry) + ", one lock modulo p" * joint)


def plans(N, f, T, g, **o):
    return [plan(N, f, T, g, k, form, turn, E, early, carry, chain, ride, joint=joint, **o) for k in range(1, 25) for form in ("staged", "whole") for turn in ("none", "half", "full") + ("w",) * (form == "staged")
            for carry in (True, False)[:1 + (form == "whole")] for early in (False, True)[:1 + (turn != "full" and form == "whole")] for E in (range(k + 1) if form == "whole" and turn == "full" else (0,))
            for chain, ride in ((False, False), (True, False), (True, True))[:1 + 2 * (form == "whole")] for joint in (False, True)[:1 + (form == "whole" and turn == "full")]]


ONE = (0.009, BAND[1] + 3)      # the band under one exact mask, with no gate: its share of passes and its places, as in exact_rounds_costs.py


def three(N, f, T, g, k, eager, w=8, lanes=4, size=2, merged=False):
    """Section 5 of exact-fewer-rounds.md: the low part opens beside Shift, on panels, and no part is carried. The locks modulo p and q serve a whole block."""
    q = 1 - p * (1 - MISS); nb = 1 / (1 - q ** k); a, lazy = k * nb, (q ** eager - q ** k) * nb
    made = dict(v=a, Y=a / filled("Y"))
    part, e, turned = ahead(N, f, g, w, lanes, made, made, 0, (a, 0, a, a, a), size, digit=a, lane=True, merged=merged)
    keep, pan = (f + 1) * (1 + WRONG), (e.d + 1) / N
    up = a * (768 + 53 * 10 / 8 + 4416 * pan + keep * 32) + nb * keep * 64.5 + (eager * nb + lazy) * 3680 * pan + ONE[0] * (keep * 32 + (3680 + ONE[1] * 23 / 8) * pan)
    down = a * (768 + 53 * 10 / 8 + 4416 + 272)
    return done(part, turned, up, down, 3 * nb + lazy + ONE[0], a, a, f"three rounds, k {k}, eager {eager}")


def done(part, more, up, down, rounds, a, y, at):
    u, d = (sum(v for (_, i), v in part.items() if i == j) for j in (0, 1))
    return dict(up=(u + up) / 1e3, down=(d + down) / 1e3, post=up / 1e3, rounds=rounds, a=a, y=y, at=at, secs=more[0], held=more[1], long=more[2], sigs=more[3], parts={x[0]: round(float(v) / 1e3, 1) for x, v in part.items() if x[1] == 0})


pick = lambda res, r: min((x for x in res if x["rounds"] <= r), key=lambda x: x["up"], default=None)
show = lambda x: "-" if x is None else "%.0f; %.0f at %.1f" % (x["up"], x["down"], x["rounds"])
SIZES = ((25, 8, 17, dict(w=5, lanes=3)), (34, 11, 23, dict(w=6, lanes=3)), (50, 16, 34, {}), (64, 21, 43, {}), (100, 33, 67, {}))
if __name__ == "__main__":
    for N, f, T, o in (SIZES[0], SIZES[4]):
        r, (a, y, _, _, e3) = row(N, f, T, 2, **o), S["wave"](1)
        part = ahead(N, f, 2, o.get("w", 8), o.get("lanes", 4), dict(w=a, K=y / filled("K"), F=a / filled("F")), dict(w=a, K=y / filled("K"), F=a / filled("F")), e3 * 1.002, (0,) * 5, turn="none", hot="")[0]
        mine, theirs = [sum(v for (_, i), v in part.items() if i == j) / 1e3 for j in (0, 1)], [r[t] - r[u]["after"] - r[u]["kits"] for t, u in (("up", "parts"), ("down", "downs"))]
        check(f"with no turn the batches among {N} cost %.1f; %.1f, and %.1f; %.1f in the script of the base" % (*mine, *theirs), all(abs(s - t) < 0.25 for s, t in zip(mine, theirs)))
    x = plan(100, 33, 67, 2, 4, eager=3); nb = 1.004 / (1 - 0.8047 ** 4); lazy = 1.004 * 0.8047 ** 3 * 0.1953 / (1 - 0.8047 ** 4)
    hand = (4 * 768 + 4 * nb * (768 + 80 + 3 * 34 * 32 + 11) + (3 * nb + lazy) * (34 * 64.5 + 2208) + 1.004 * 1.006 * 34 * 32 + 1840) / 1e3
    check("blocks of four, three eager, among 100: %.1f kB after the message in %.2f rounds, by hand %.1f in %.2f" % (x["post"], x["rounds"], hand, 2 * nb + 2.01 + lazy), abs(x["post"] - hand) < 0.2 and abs(x["rounds"] - (2 * nb + 2.01 + lazy)) < 0.03)
    got, hand = [x["parts"][t] / x["a"] for t in ("turn", "tables", "keys")], [(26 * 600 + 15 * 560 / 0.994 + 0.235 * 17 * 568) * 1.159 / 8e3, 58.1 * 1147 * 0.2318 / 8e3, 34 * (2 * 3.23 + 2 * 2.16 + 1.4 + (1.4 + 31) / 6.93) / 1e3]
    check("an attempt among 100 adds %.2f, %.2f and %.2f kB for turn, tables and keys, by hand %.2f, %.2f and %.2f" % (*got, *hand), all(abs(s - t) < 0.02 for s, t in zip(got, hand)))
    y = plan(100, 33, 67, 2, 4, eager=3, plain=True)["parts"]["keys"] / x["a"]
    check("control: with one bit in a slot the keys take %.2f kB" % y, abs(y - 34 * (2 * 14.4 + 2 * 9.6 + 1.4 + (1.4 + 31) / 6.93) / 1e3) < 0.02 and y > 3 * got[2])
    x = plan(100, 33, 67, 2, 1, "staged", "none", chain=False, ride=False)
    hand = (5.14 * (768 + 1029 * 1.25 + 26 * 11 / 8) + 1.62 * 32 * 11 / 8 + 1.004 * (98 * 32.5 + 49 * 32 + 7 * 256 + 34 * (64.5 + 32.2) + 2208) + 1840) / 1e3
    check("staged, one attempt at a time, no turn: %.1f kB after the message, by hand %.1f" % (x["post"], hand), abs(x["post"] - hand) < 0.05)
    x = three(100, 33, 67, 2, 10, 8); nb = 1 / (1 - 0.8055 ** 10)
    hand = (10 * nb * (768 + 66 + 2208 + 34 * 32) + nb * 34 * 64.5 + (8 * nb + (0.8055 ** 8 - 0.8055 ** 10) * nb) * 1840) / 1e3
    check("three rounds, ten attempts, eight eager: %.1f kB after the message, by hand %.1f" % (x["post"], hand), abs(x["post"] - hand) < 0.2)
    fan, J, rate = RAW["v"][3], RAW["v"][2], 1023 / 523383
    def lost(level):
        caps, late = EG.caps_for(1536, "w", J, 8, fan, level); size, x = 8, EG.tail(1536, rate, J)
        for cap, m in zip(caps, fan): x += ceil(1536 / size) * EG.tail(size, rate, cap) * (cap < J); size *= m
        return log2(x + sum(EG.tail(1536 // fan[-1] * (i + 1), rate, cap) for i, cap in enumerate(late[:-1]) if cap < J))
    check("the caps for three rounds overflow with 2^%.1f at the rate 1023/523383 (control: 2^%.1f at the level 84)" % (lost(100), lost(84)), lost(100) < -78 < lost(84))
    if WRONG:
        print(len(bad), "checks fail"); sys.exit(len(bad) != 3)
    AT, AT3 = (4.5, 5, 6, 8, 12, 16, 24, 30), (3.1, 3.3, 3.5, 4)
    for N, f, T, o in SIZES:
        for g in (2, 3):
            res = plans(N, f, T, g, **o)
            tri = [three(N, f, T, g, k, E, **o) for k in range(1, 31) for E in range(k + 1)]
            print((N, f, g), "within", AT, "|", " | ".join(show(pick(res, r)) for r in AT), "|| three rounds, within", AT3, "|", " | ".join(show(pick(tri, r)) for r in AT3))
            print("     the base, 1, 4 and 8 at once:", " | ".join(show(row(N, f, T, g, at_once=k, **o)) for k in (1, 4, 8)))
            if (N, g) == (100, 2): print("     within 4.6, 5.3 and 5.4 rounds:", " | ".join(show(pick(res, r)) for r in (4.6, 5.3, 5.4)))
            for r in (4.5, 6, 8, 12, 16, 24, 30):
                x = pick(res, r); print(f"     at {r}: {x['at']}; {x['a']:.1f} attempts, {x['y']:.2f} kept parts, {x['post']:.0f} kB after the message, {x['secs']:.2f} core-seconds ahead, {x['held']:.1f} kB of new wires for a ready attempt (what goes is not taken off), a turn of {x['long']} rounds", x["parts"] if g == 2 and N in (50, 100) else "")
            if g == 2:
                for name, more in (("one batch for attempts and the next parts", dict(merged=True)), ("the same keepers and panel each time", dict(fixed=True)), ("batches of twice the size", dict(size=4)), ("one bit in a slot", dict(plain=True))):
                    other = plans(N, f, T, g, **o, **more); print("     " + name + ":", " | ".join(show(pick(other, r)) for r in AT))
            x = pick(tri, 3.5); print(f"     at 3.5: {x['at']}; {x['a']:.1f} attempts, {x['post']:.0f} kB after the message", x["parts"] if g == 2 and N in (50, 100) else "", flush=True)
    sys.exit(1 if bad else 0)
