"""Prices of robust Frazil (proofs/frazil-robust.md), on the counts of moulin_tables_costs.py.

Run:  python3 names_tables_costs.py              (under two minutes)

N = 3f + 1 holders keep the seeds, M of them prepare on M - 2f slots, and any 2f + 1 of these sign in three rounds.
With the layer off and N = M the rows must be those of the signer that aborts.
Section 6 scales the rows of benchmarks/rows/frazil-robust.jsonl to the counted attempts and bodies.
"""
from functools import lru_cache
import json
import sys
from math import ceil, comb, log, log2
from pathlib import Path

from _moulin_tables import Consts
from names_costs import held

HERE, bad = Path(__file__).resolve().parent, []
text = (HERE / "moulin_tables_costs.py").read_text().split('\nprint("1. Controls")')[0]
for old, new in (("out.append(dict(any=", "out.append(dict(a=a, bodies=bodies, kits=kits, lists=lists, steps=steps, T1=T1, T2=T2, test=test, n=n, bits=bits, products=products, kp=kp, apart=fx is apart, chk=cn if fx is apart else fx, any="),
                 ("N + slots > 32", "N + f + 1 > 32"),                                   # the field of points holds all holders and all f + 1 slots,
                 ("n, products):", "n, products, wide):"), ("256 if M + slots > 32", "256 if wide"),      # and it sets the degree of the check
                 ("256 * 2816 / 256 + kits / a * 40))", "2816 * (not layer) + kits / a * 40), wide8)"),      # with the layer on, the rows for u leave the batch
                 ("2816 * 7)", "2816 * (7 - layer), wide8)"), ("256 * 40)", "256 * 40, wide8)"),
                 ("sum(n - a - i > 16 for i", "sum(n - a * (not layer) - i > 16 for i"),      # and points of x2 are held modulo 2^n, as those of x1
                 ("N=None):", "N=None, layer=False, cold=False):"), ("one if first else", "one if first or cold else")):      # cold: no other batch shares a check on kits
    assert text.count(old) == 1, old
    text = text.replace(old, new)
B = {"__file__": str(HERE / "moulin_tables_costs.py"), "__name__": "tables"}
exec(text, B)
SE, CO = B["space"], B["CO"]
SIG, TAG, EP, LABEL, SUMS = 4627, 16, 37, SE["LABEL"], 64


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def unit(N, f):
    """Bytes of an element of a check ring for each bit of its values. The degree is that of the checks of the base: 256 on points of eight bits, else 260. A single element of the field for bits takes whole bytes."""
    return (256 if N + f + 1 > 32 else 260) / 8


def width(N, f):
    """Bits of a point of a bit: the degree of the field of points divides that of the check rings."""
    return 8 if N + f + 1 > 32 else 5


def certificate(f, e):
    """kB of a certificate on an account whose values take e bytes."""
    return ((2 * f + 2) * SIG + (2 * f + 1) * e + 300) / 1e3


def dims(N, f, P, slots):
    """Mean number of values of a word for each value sent."""
    return P - slots - f * (P - 1) / (N - 1)


def audit(N, M, f, x):
    """One audited attempt: bytes sent by a preparer in the mean, and core-seconds."""
    T1, T2, w, keys = x["T1"], x["T2"], width(N, f), comb(N - 1, f)
    top, E = max(T1, T2), ceil(unit(N, f))      # E: a key or a sum in the check field of bits
    sent = top / M * (E * top + 32 + 3680) + (T1 * 1280 * x["n"] + T2 * 1536 * (x["n"] - 1)) / 8 / M + 2 * SUMS * w * x["n"] / 8 + 32 + E
    return sent, keys * (comb(top, 2) * comb(N - 3, f) / comb(N - 1, f) + top) * E * 8 / CO.AES * 2 + 2816 * SUMS * 20e-9


def dead(x, N, M, f, way=81, elements=True):
    """A dead batch by the steps of names_costs.dead(), on the rows of this batch and on the elements of its check rings: kB sent on the dearest path, kB received, core-seconds.
    A path cuts the rows of one slot and ends in pads with a dispute on a key, or in accounts of one row. A row of a ring reads up to 40 wires."""
    k, flat, w, size, per = M - 2 * f, M > 3 * f, width(N, f), x["size"], x["kits"] / x["a"]
    rings = [(x["n"], size * 2816 * 6, size * x["products"]), (22, 256 * 40, 256 * x["kp"])] if x["apart"] else [(22, size * (2816 * 6 + per * 40), size * (x["products"] + per * x["kp"]))]
    out = []
    for ring, rows, gates in rings:
        e, b, point = elements * unit(N, f) * ring, [] if flat else SE["blocks"](int(rows / k), len(SE["blocks"](int(gates / k)))), w * ring / 8      # b: blocks of the levels, on as many levels as the bits take
        head = e * (3 if flat else 6 * k + 3 + 2 * SE["values"](b) + len(b)) + ceil(log(rows / k) / log(way) - 1e-9) * way * e + 40 * point + k * e
        pads = (k > 1) * (w * k + 40) * point + held(M, f, k)[1] * (point if k > 1 else ring / 8) + SIG + 32
        secs = 0.8 * rows * SE["TRING"] * ring / 4 + comb(N - 1, f) * (8 * M * (3 * e + 64) / CO.AES + (f + 4) * LABEL)      # partial sums twice; the points for M accounts
        out.append(((head + max(pads, SIG + (M + 1) * e)) / 1e3, (max(M * (SIG + 300 + 2 * e), 2 * SIG) + 1000) / 1e3, secs))
    return tuple(map(max, zip(*out)))


def robust(x, N, M, f, rho):
    """A row of the base with the layer on. rho: audited attempts in a batch."""
    T, slots, keys, size, n = 2 * f + 1, M - 2 * f, comb(N - 1, f), x["size"], x["n"]
    show = 1 / slots if slots > 1 else 1
    made = x["a"] * size / (size - rho)                                   # nonces made for a signature
    batches = made / size
    checks = [(n if x["apart"] else 22, batches, x["a"] / size)] + [(22, x["kits"] / 256, x["kits"] / 256)] * x["apart"]      # ring, and checks for a signature here and in the base
    up, down, secs = (batches - x["a"] / size) * x["chk"]["sent"], (batches - x["a"] / size) * x["chk"]["down"], 0             # each batch that is made has a whole check
    for ring, times, old in checks:                                      # tallies for Join and Verdict, and the lock
        e = unit(N, f) * (1 + ring)
        up += times * (128 + 96 + e + 96 - (M - 1) * (32 + e))
        down += times * (128 + M * (64 + 32 + e + 64 + 32) + 32 - (32 + e))
        secs += keys * (times * (8 * ((32 + e) * dims(N, f, M, 1) + e * slots * (1 if M > 3 * f else 2)) / CO.AES + 2 * LABEL) - old * 8 * M * e * slots * (1 if M > 3 * f else 2) / CO.AES)
    e, levels = unit(N, f) * n, [] if M > 3 * f else SE["blocks"](2816)
    fold = SE["values"](levels) + slots if levels else 0                 # the run for u: its check in the ring of u
    up += batches * (64 + 96 + e * (1 + fold))
    down += batches * (64 + M * (32 + e) + e * fold + 8)
    secs += batches * keys * (8 * (size * 32 * n * show * dims(N, f, M, slots) + e * (1 + fold) * dims(N, f, M, 1) + e * (fold + 2 * slots)) / CO.AES + (4 + len(levels)) * LABEL)
    secs += batches * (2.5 if levels else 0.2) * 2816 * slots * 16e-6 + made * 2816 * SE["FLAT"] * SE["TRING"] * n / 4      # its products, after a weighted sum of x over the nonces
    extra = made - x["a"]                                                # audited attempts: a nonce and an opening, no Commit
    a_sent, a_secs = audit(N, M, f, x)
    up += extra * (x["bits"] * show * (1.01 if slots > 1 else 1) / 8 + a_sent) + x["a"] * 32 * max(x["T1"], x["T2"]) / M
    down += extra * (x["bits"] / 8 + 32)
    secs += extra / x["a"] * x["secs"] * 0.9 + extra * a_secs + made * keys * 8 * ceil(unit(N, f)) * (1 + (max(x["T1"], x["T2"]) - 1) * comb(N - 2, f) / keys) / CO.AES
    secs += batches * keys * 2 * LABEL                                   # the labels for noise keys and term keys
    late = TAG * (x["steps"] + 2 * x["bodies"]) + (x["lists"] - 1) * (f + 1) * 32      # tags, and sums after a miss
    return dict(x, any=x["any"] + (up + late) / 1e3, down=x["down"] + (down + (x["lists"] - 1) * 64) / 1e3, after=x["after"] + late / 1e3, secs=x["secs"] + secs,
                audit=a_sent / 1e3, added=(up + late) / 1e3, audits=extra * (x["bits"] * show / 8 + a_sent) / 1e3, fill=x["fill"] * (size - rho) / size + up / batches / 1e6, made=made, rho=rho)


@lru_cache(None)
def row(N, f, M, at=3.2, rho=1, on=True, profile=None, **k):
    res = B["rows"](M, f, 2 * f + 1, M - 2 * f, 0, N=N, layer=on, **k)
    res = [robust(x, N, M, f, rho) if on else x for x in res if profile in (None, x["profile"])]
    for r in (at, at + 0.03, at + 0.1):
        x = B["pick"](res, r, "any")
        if x: return x


def dispute(N, f, positions=3):
    """Sketches and accounts on all that is in the clear: kB sent and received, core-seconds for a holder that rebuilds its points."""
    T, keys, E = 2 * f + 1, comb(N - 1, f), ceil(unit(N, f))
    lk, lp = ceil(log2(2 * T + positions * T + 1)), ceil(log2((f + 1) * positions + 1))
    proof = (2 * lk + 1) * E + (2 * lp + 1) * EP
    sent = (T - 1) * (E + EP) + proof + SIG + T * (E + EP)
    got = T * (SIG + 600 + lk * E + lp * EP) + 200
    wires = 64 + T * 3 * E + positions * (256 * 7 + 7 + 2 * T * E + (f + 1) * EP + 1) + (f + 1) * EP + comb(T, 2) * (E + EP)
    secs = keys * (8 * (wires + T * (proof + E + EP)) / CO.AES + positions * 256 * 10e-9 + (6 + 2 * T) * LABEL)
    return sent / 1e3, got / 1e3, secs


def idle(f, s, honest, sound=False):
    """A search over all moves of f cheaters among 3f + 1 holders, under the queue and the strikes of the model of progress. The queue starts with 'honest' honest parties of s stays,
    which are struck from a stock that all have prepared. A new batch on all active holders follows each move. Returns the most events, the most events at which a batch idles
    (under 2f + 1 preparers are left), and the most at which all batches do. With sound, only batches count that were made while no honest party was late."""
    N, T = 3 * f + 1, 2 * f + 1      # holders 0 .. f - 1 are the cheaters
    good = frozenset(range(f, N))

    @lru_cache(None)
    def go(queue, stays, named, stock):
        late = [j for j, _ in queue]
        best = (0, 0, 0)
        for j in range(f):
            if j in named: continue
            for name in (True, False):
                if j in late and not name: continue      # a late party that misses a further deadline keeps its one place
                q = tuple(e for e in queue if e[0] != j) if name else queue + ((j, stays[j] + 1),)
                st, nm = stays if name else stays[:j] + (stays[j] + 1,) + stays[j + 1:], named | {j} if name else named
                while len(q) > f - len(nm):      # the fewest stays leave, the oldest first
                    i = min(range(len(q)), key=lambda x: (q[x][1], x))
                    q = q[:i] + q[i + 1:]
                left = frozenset(b - {j} for b in stock)
                kept = frozenset(b for b in left if len(b) >= T)
                active = frozenset(range(N)) - nm - {e[0] for e in q}
                more = go(q, st, nm, kept | ({active} if good <= active or not sound else set()))
                best = tuple(map(max, best, (more[0] + (j not in late), more[1] + (kept != left), more[2] + (bool(left) and not kept))))
        return best
    start = frozenset(range(N)) - set(range(f, f + honest))
    return go(tuple((j, s) for j in range(f, f + honest)), (0,) * f, frozenset(), frozenset([start] if good <= start or not sound else []))


if __name__ == "__main__":
    print("1. Controls")
    for (N, f, M), want in (((25, 8, 25), (22, 100)), ((13, 4, 13), (29, 100)), ((4, 1, 4), (59, 99)), ((17, 8, 17), (111, 102))):
        x = row(N, f, M, on=False)
        check("with the layer off, %d prepare beside %d: %.0f; %.0f kB (printed %s)" % (M, f, x["any"], x["down"], want), (round(x["any"]), round(x["down"])) == want)
    check("with the layer on the downloads differ", round(row(25, 8, 25)["down"]) != round(row(25, 8, 25, on=False)["down"]))
    x = B["rows"](3, 1, 3, 1, 0, N=4, size=4, layer=True, cold=True)[0]
    more = (robust(dict(x, fill=x["fill"] + 1e-3, chk=dict(x["chk"], sent=x["chk"]["sent"] + 1e3)), 4, 3, 1, 1)["fill"] - robust(x, 4, 3, 1, 1)["fill"]) * 1e6
    check("1000 bytes more in the check of a batch of four, one audited, are %.0f more for the batch" % more, abs(more - 1e3) < 1e-3 and not x["apart"])
    got = [round(dead(row(N, f, N), N, N, f, elements=False)[1]) for N, f in ((4, 1), (25, 8))]
    check("without its elements a dead batch receives %s kB among 4 and 25 (printed for robust Yedoma: 21 and 124)" % got, got == [21, 124])
    check("three cuts into 81 parts on elements of 552.5 bytes are 134 kB, and a dead batch among 13 sends more", dead(row(13, 4, 13), 13, 13, 4)[0] > 3 * 81 * 0.5525)
    verdict = lambda N, f, l: sum(SE["batch"](N, f, 99, 0, r, l=l, lr=l, flat=True)["parts"]["verdict"] * c for r, c in ((0, 1 - 17 / 4), (99, 17 / 4))) / (N - 1)      # as ring_check() scales it
    wide = [(N, f, 256 if N + f + 1 > 32 else 260) for N, f in ((13, 4), (25, 8))]
    check("the tallies carry the value of a verdict of the base, %s bytes among 13 and 25; control: degree 256 among 13 gives %.0f" % ([float(verdict(*x)) for x in wide], verdict(13, 4, 256)),
          all(abs(verdict(N, f, l) - unit(N, f) * 18) < 1e-9 for N, f, l in wide) and abs(verdict(13, 4, 256) - unit(13, 4) * 18) > 1)
    SET = ((4, 1), (7, 2), (10, 3), (13, 4), (16, 5), (19, 6), (25, 8))
    line = lambda x: "%.1f; %.0f at %.2f rounds, %.1f after the message, %.2g s" % (x["any"], x["down"], x["rounds"], x["after"], x["secs"])
    print("\n2. One attempt of a batch audited. The form that aborts | calm | one left out | f left out")
    for N, f in SET:
        print((N, f), " | ".join(line(x) for x in (row(N, f, N, on=False), row(N, f, N), row(N, f, N - 1), row(N, f, N - f))))
        x = row(N, f, N)
        print("      calm: audits %.2f kB, an opening %.1f kB; at 3.1 and 3.5 rounds %.1f, %.1f; short circuits %.1f; two and four audited %.1f, %.1f; batches of 72 with one %.1f; %s" % (
            x["audits"], x["audit"], row(N, f, N, 3.1)["any"], row(N, f, N, 3.5)["any"], row(N, f, N, depth="shallow")["any"], row(N, f, N, rho=2)["any"], row(N, f, N, rho=4)["any"], row(N, f, N, size=72)["any"], x["at"]))
    print("25 with s left out:", ", ".join("%d: %.0f; %.0f, %.0f s" % (s, x["any"], x["down"], x["secs"]) for s in range(9) for x in [row(25, 8, 25 - s)]))
    print("19 with s left out:", [round(row(19, 6, 19 - s)["any"]) for s in range(7)], "; misses in an honest run, per cent:", [round(float(100 * (1 - row(N, f, N)["test"] ** -1 / row(N, f, N)["a"])), 1) for N, f in SET])
    print("short circuits, calm and f left out:", ["%.0f; %.0f, %.0f; %.0f" % tuple(x[z] for x in (row(N, f, N, depth="shallow"), row(N, f, N - f, depth="shallow")) for z in ("any", "down")) for N, f in SET])
    print("what names add, calm and f left out:", ["%.1f, %.1f" % tuple(row(N, f, M)["any"] - row(N, f, M, on=False)["any"] for M in (N, N - f)) for N, f in SET])
    print("mean over all holders in calm:", ["%.1f" % (x["any"] - x["after"] * f / N) for N, f in SET for x in [row(N, f, N)]], "; with the coordinator's traffic:", ["%.0f" % ((x["any"] - x["after"] * f / N + x["down"]) * (N - 1) / N) for N, f in SET for x in [row(N, f, N)]])

    def events(N, f, noise, batch, thin=0, out=None, raw=False, **k):
        """Theorem 4 (e) in the mean: each event spoils releases, and loses a batch, one release and a list of six, with a dispute. MB sent and received, core-minutes.
        thin: with the term in n_u for these lost attempts. out: the numbers of parties that are left out at the events, 0 to f - 1 unless said."""
        up = down = cpu = 0
        for s in range(f) if out is None else out:
            x, d = row(N, f, N - s, **k), dispute(N, f)
            end = dead(x, N, N - s, f)
            spent = (noise * x["test"] * (x["size"] - x["rho"]) / x["rho"] + 1) * x["a"]      # listed attempts behind the releases: 1 / p_t p_f for each
            spent += thin * (batch * (x["size"] - x["rho"]) + 6) * (x["test"] * x["a"] - 1)      # (1 - p_f) / p_f for each attempt that no live position tests
            sigs = (spent + 6) / x["a"] + batch * x["size"] / x["made"]      # in signatures: each takes a listed attempts, out of made nonces
            up += sigs * (x["any"] - x["after"]) + (spent + 6 / 2) / x["a"] * x["after"] + d[0] + end[0] * batch      # six positions send six bodies, and signing sends about two for an attempt
            down += sigs * x["down"] + d[1] + end[1] * batch
            cpu += sigs * x["secs"] + d[2] + end[2] * batch
        if raw: return up / 1e3, down / 1e3, cpu / 60
        return "%.2g; %.2g; %.2g" % (up / 1e3, down / 1e3, cpu / 60) if up < 1e4 else "%.3g; %.2g; %.2g" % (up / 1e3, down / 1e3, cpu / 60)

    print("\n3. Once: a dispute on three and on nine positions (sent, received, seconds) | a batch, MB sent and received, core-minutes: calm, f out | releases that a cheater spoils, at 1, 2, 4 audited | until f are out (MB sent; received; core-minutes): after the message with no batch open, with a batch, false noise at 1 and at 4 | certificate for the account of a dispute, of the run for u, of a dead batch")
    for N, f in SET:
        xs = [row(N, f, M) for M in (N, N - f)]
        print((N, f), "%.1f, %.0f, %.2g; %.1f, %.0f, %.2g |" % (*dispute(N, f), *dispute(N, f, 9)), "; ".join("%.2f, %.1f, %.2g" % (x["fill"], x["down"] / x["made"] * x["size"] / 1e3, x["secs"] / x["made"] * x["size"] / 60) for x in xs),
              "| %.0f, %.0f, %.0f |" % tuple(xs[0]["test"] * (xs[0]["size"] - r) / r for r in (1, 2, 4)), " | ".join((events(N, f, 0, 0), events(N, f, 0, 1), events(N, f, 1, 1), events(N, f, 1, 1, rho=4))), "| %.0f, %.0f, %.0f" % tuple(certificate(f, e) for e in (ceil(unit(N, f)) + EP, 17 * unit(N, f), 22 * unit(N, f))))
    print("a dead batch, kB sent on the dearest path, received, core-seconds: calm | the most among 2f + 1 to 3f | sent with cuts into 16 parts, the same two")
    for N, f in SET:
        xs = [(M, row(N, f, M)) for M in range(N, 2 * f, -1)]
        top = lambda way, ys: tuple(map(max, zip(*[dead(x, N, M, f, way) for M, x in ys])))
        print("  ", (N, f), "%.0f, %.0f, %.2g | %.0f, %.0f, %.2g | %.0f, %.0f" % (*top(81, xs[:1]), *top(81, xs[1:]), top(16, xs[:1])[0], top(16, xs[1:])[0]))
    print("among 25, smaller batches or more audited: kB sent; received in calm, with eight out | until eight are out")
    for k in (dict(size=18), dict(rho=2), dict(size=9), dict(rho=4)):
        print("  ", k, "%.1f; %.0f, %.0f" % (row(25, 8, 25, **k)["any"], row(25, 8, 25, **k)["down"], row(25, 8, 17, **k)["any"]), "|", events(25, 8, 1, 1, **k))
    print("a first batch on short circuits, whole slots, one check, one audited, the profile of its row, and one list: attempts, kB sent; received | four attempts with f out")
    for N, f in SET:
        xs = [row(N, f, M, depth="shallow", size=(M - 2 * f) * ceil(4 / (M - 2 * f)), cold=True, profile=row(N, f, M)["profile"]) for M in (N, N - f)]
        print("  ", (N, f), " | ".join("%d, %.0f; %.0f" % (x["size"], x["fill"] * 1e3 + x["after"], x["down"] / x["made"] * x["size"]) for x in xs))
    print("accounts on the run for u, kB sent and received beside descriptions:", ["%.0f, %.0f" % (((2 * lv + 1) * e + SIG + N * e) / 1e3, N * (SIG + 600 + lv * 64 + 2 * e) / 1e3) for N, f in SET for lv, e in [(ceil(log2(2816 * (f + 1) + 70)), 17 * unit(N, f))]],
          "; a description of a nonce %.0f kB; its points %.0f to %.0f kB" % ((1280 * 84 + 1536 * 92) / 8e3, 2816 * 17 * 5 / 8e3, 2816 * 22 * 8 / 8e3))
    rise = [max(100 * (y / x - 1) for N, f in SET for x, y in zip(events(N, f, *c, raw=True, **k), events(N, f, *c, thin=1, raw=True, **k))) for c, k in (((0, 0), {}), ((0, 1), {}), ((1, 1), {}), ((1, 1), dict(rho=4)))]
    print("the term in n_u, left out above, adds at most these per cent to the four totals until f are out:", ["%.1f" % r for r in rise])
    check("the term in n_u raises each total, by under 4 per cent", all(0 < r < 4 for r in rise))
    print("one event while 2f + 1 prepare (MB sent; received; core-minutes): with a batch | with false noise | each batch that idles, MB sent | 64 of them")
    for N, f in SET:
        print("  ", (N, f), events(N, f, 0, 1, out=[f]), "|", events(N, f, 1, 1, out=[f]), "| %.2f | %.0f" % (row(N, f, N - f)["fill"], 64 * row(N, f, N - f)["fill"]))
    print("the queue with strikes, by a search over all moves. f | most events, events that idle a batch, events that idle all: no honest party late at the start | one, with 1, 2, 3 stays | f of them")
    found = {(f, s, h): idle(f, s, h) for f in (1, 2, 3) for s in (1, 2, 3) for h in range(f + 1)}
    for f in (1, 2, 3):
        print("  ", f, "|", found[f, 1, 0], "|", [found[f, s, 1] for s in (1, 2, 3)], "|", [found[f, s, f] for s in (1, 2, 3)])
    check("with no honest party late at the start f events come and nothing idles", all(v == (f, 0, 0) for (f, s, h), v in found.items() if h == 0))
    check("else at most sf events come, and with f honest parties late each of sf idles the whole stock", all(v[0] <= s * f for (f, s, h), v in found.items() if h) and all(found[f, s, f] == (s * f,) * 3 for f in (1, 2, 3) for s in (1, 2, 3)))
    check("a batch that is made while no honest party is late never idles", all(idle(f, s, h, sound=True)[1:] == (0, 0) for f, s, h in found))
    check("control: a stock that all have prepared does idle after one honest party was late", all(v[2] > 0 for (f, s, h), v in found.items() if h))
    print("\n4. Not proved: no clock after the message. kB more from a signer, core-seconds more")
    for N, f in SET:
        x, T, E = row(N, f, N), 2 * f + 1, ceil(unit(N, f))
        own = E * N * (x["lists"] + x["bodies"]) + EP * N * x["steps"] + 64 * x["lists"] + 7 * x["kits"]
        more = E * (N - T) * (x["lists"] + x["bodies"]) + EP * (N - f - 1) * x["steps"]
        print((N, f), "%.1f, %.2g" % (more / 1e3, comb(N - 1, f) * (8 * own * f / CO.AES + (x["rounds"] + 1) * LABEL + 7e-9 * f * (4 * x["bodies"] + 3 * x["lists"] + 2 * x["steps"]))))
    print("\n5. The levels of the specification for f = 1 to 8, in units of 2^-40:", [Consts(3, f, 2 * f + 1, 2 * f + 1, comb(3 * f + 1, f)).up for f in range(1, 9)])
    print("\n6. The build on streams from AES, at the counted attempts and at the counted bodies of three positions a step. N; left out | attempts made and signatures | attempts and bodies as run, and counted | kB sent, of it ahead of the message; received | the count, of it ahead | over the count of Table 2, per cent")
    RUN, over = {}, {}
    for r in map(json.loads, (HERE / "../../../benchmarks/rows/frazil-robust.jsonl").read_text().splitlines()):
        s = r["setting"]
        if (s.get("circuits"), s.get("streams")) == ("deep", "aes"): RUN.setdefault((s["n"], s["f"], s["out"], s["batch"]), {}).update({r["what"]: r["value"], "runs of " + r["what"]: r["runs"]})
    for (N, f, out, size), r in sorted(RUN.items()):
        x = row(N, f, N - out)
        y = next(y for y in B["rows"](N - out, f, 2 * f + 1, N - out - 2 * f, 0, N=N, layer=True) if y["profile"] == x["profile"] and "3 a step, masks ahead" in y["at"])
        made = y["a"] * size / (size - 1)      # one attempt of a batch is audited; bytes-attempt counts each attempt that a batch makes
        sent = (r["bytes-attempt"] * made + r["bytes-online"] * y["bodies"] / r["bodies"]) / 1e3
        got = (r["in-bytes-offline"] * r["bytes-attempt"] / r["bytes-offline"] * made + r["in-bytes-online"]) / 1e3
        over[N, f, out] = sent / x["any"] - 1, r["bytes-later"] / 1e3 / x["any"] - 1
        print(f"   {N}; {out} | {r['runs of bytes-attempt']}, {r['runs of attempts']} | {r['attempts']:.2f}, {r['bodies']:.2f}; {y['a']:.2f}, {y['bodies']:.2f} | {sent:.1f}, {r['bytes-attempt'] * made / 1e3:.1f}; {got:.0f} | {x['any']:.1f}, {x['any'] - x['after']:.1f} | {100 * over[N, f, out][0]:.1f}")
    most = lambda keep: 100 * max(v[0] for k, v in over.items() if keep(*k))
    print("   the most, per cent: in calm up to 19 holders %.1f, among 25 %.1f; with one left out %.1f; with f left out %.1f" % (
        most(lambda N, f, out: out == 0 and N < 25), most(lambda N, f, out: out == 0 and N == 25), most(lambda N, f, out: out == 1), most(lambda N, f, out: out == f)))
    check("each scaled row lies within 7 per cent of its count; control: some rows as run do not", max(abs(v[0]) for v in over.values()) < 0.07 < max(abs(v[1]) for v in over.values()))
    sys.exit(1 if bad else 0)
