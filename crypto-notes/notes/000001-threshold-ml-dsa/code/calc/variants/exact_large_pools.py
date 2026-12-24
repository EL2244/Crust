"""Pools and memory of Yedoma for large groups (proofs/exact-on-large.md, section 5, the paragraph on pools).

Run:  python3 exact_large_pools.py              (about three minutes)

Prices are those of exact_large_costs.py, on pair keys. The simulation plays honest runs on values. Each batch has two attempts at each position and leaves none empty.
Parts come in layers of one part at each position. A batch of parts makes the layers that the emptiest slot lacks, and a further batch follows if a part that did
not fill leaves a slot short. Gates stand ready for the mean need of a batch and three deviations. An attempt takes the oldest parts of its slot, and all attempts of a batch
are spent before the next batch is made. Memory counts whole wires, packed to their bits, just after a batch of attempts has passed. What a batch holds while it runs is left out.
"""
import contextlib
import io
import sys
from collections import deque
from math import ceil, comb, sqrt
from pathlib import Path

import numpy as np

from _large import Large, blocks

HERE, Q, bad = Path(__file__).resolve().parent, 8380417, []
R = {"__file__": str(HERE / "exact_large_rounds.py"), "__name__": "rounds"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "exact_large_rounds.py").read_text().split('\nif __name__ == "__main__":')[0], R)
X, SIZES = R["X"], R["SIZES"]
row, RAW, counts, low, zed = X["row"], X["RAW"], X["counts"], R["low"], R["zed"]
FILL, (A, Y, _, _, E3) = {x: X["filled"](x) for x in "KF"}, X["wave"](1)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def price(N, f, T, o, K, F):
    """kB sent and received for a signature if K and F parts are made for each attempt."""
    keep, X["filled"] = X["filled"], lambda x: Y / A / K if x == "K" else 1 / F
    r, X["filled"] = row(N, f, T, 2, **o), keep
    return np.array([r["up"], r["down"]])


def others(N, f, o):
    """kB sent and received for a gate, and for the link and the check of a further batch that makes one layer of F."""
    e, c, (_, raw, J, _, _) = Large(N, f, 2, None, o.get("w", 8), o.get("lanes", 4)), counts((N, f)), RAW["F"]
    made = dict(w=A, K=0, F=0)
    part = R["ahead"](N, f, 2, e.w, e.l, made, made, 1, (0,) * 5, turn="none", hot="")[0]
    z = e.batch(2 * (raw * (c["nonce"]["products"] + 1) + X["sorting"]("F")["rows"] + J * 400), (), e.k * e.l * 1.02 * c["numbers"] * (23 * raw + 10 * J * (1 + 2 * 123 / 104)), X["CODES"][N, f][0], ((32.5, J * 45 * e.l), (32, 1)), n_p=20)
    return np.array([[part["gate", i] + 128 * e.drawn(1, "residue", True)[i] for i in (0, 1)], [z["sent"], z["down"]]]) / 1e3


def bytes_of(N, f, o, top=3):
    """For each kind of item, bytes of its wires in one lane, of its wires of bits, which serve all lanes, and of its public and single values. top: bits kept for a line of a part."""
    w, c, out = o.get("w", 8), counts((N, f)), {}
    for x, (_, raw, J, _, dig) in RAW.items():
        short = J * 10 * (sum(2**i - 1 for i in dig) + 1 + ceil(raw / 2**dig[0]))      # powers, zeta and masks of Fetch
        bits = J * (c["mask", "w" if x == "w" else "y"]["rows"] + 33)      # both tables and lambda
        out[x] = [(short + 23 * raw * (x != "w")) / 8, (bits + 6144 * (x == "w")) * w / 8, (J * sum(dig) + top * raw * (x != "w")) / 8]
    pp = sum(J * ceil(raw / 2**dig[0]) + 2**dig[0] for _, raw, J, _, dig in RAW.values())
    out["w"][0] += sum(2 * i - 2 for i in blocks(pp)) * 32.5 + sum(2 * i - 2 for i in blocks(3 * 58)) * 32 + 3 * (32 * w + 33)      # a slot of a kit serves one attempt
    out["w"][2] += 64.5
    out["gate"] = [1536 * 23 / 8, 0, 4 * 32]
    return out


def play(k, l, B, runs, size, seed, apart=True):
    """B batches from a cold start. Gives, for each run, parts K and F, gates and further batches of parts for an attempt, and for each batch the bytes held in all, for K, and in all with one bit for a line. apart False: one pool serves all slots."""
    rng, pools, need, n = np.random.default_rng(seed), k if apart else 1, 2 * l * (1 if apart else k), 2 * k * l
    stock = ceil(n * low * zed + 3 * sqrt(n * low * zed * (1 - low * zed)))      # gates lie in any slot; this many stand ready
    made, held = np.zeros((runs, 4)), np.zeros((runs, B, 3))
    for r in range(runs):
        pool, layer, gates = {x: [[] for _ in range(pools)] for x in "KF"}, 0, deque()
        for b in range(B):
            size_of, tops, batches = {}, 0, 1
            for i, x in enumerate("KF"):
                turns = 0
                while (lack := need - min(map(len, pool[x]))) > 0:
                    turns += 1
                    for _ in range(ceil(lack / (need // 2))):      # a layer brings half of what a batch needs
                        layer += 1; made[r, i] += k * l; good = rng.random((k, l)) < FILL[x]
                        for s, lane in zip(*np.nonzero(good)): pool[x][s * apart].append((layer, lane))
                batches = max(batches, turns)
                items = [t for p in pool[x] for t in p]
                size_of[x] = len(set(items)) * size[x][0] + len({t[0] for t in items}) * size[x][1] + len(items) * size[x][2]
                tops += len(items) * RAW[x][1] * 2 / 8
            made[r, 3] += batches - 1
            while sum(gates) < stock: gates.append(rng.binomial(k, (1 - 1 / Q) ** 15360)); made[r, 2] += k
            rest = 2 * (l * size["w"][0] + size["w"][1]) + n * size["w"][2] + len(gates) * size["gate"][0] + sum(gates) * size["gate"][2]
            held[r, b] = size_of["K"] + size_of["F"] + rest, size_of["K"], size_of["K"] + size_of["F"] + rest - tops
            spent = rng.random((pools, need)) < low
            for s in range(pools):
                pool["K"][s] = [t for t, x in zip(pool["K"][s], spent[s]) if not x] + pool["K"][s][need:]
                pool["F"][s] = pool["F"][s][need:]
            used = min(rng.binomial(spent.sum(), zed), sum(gates))
            while gates and used >= gates[0]: used -= gates.popleft()
            if used: gates[0] -= used
    return made / (B * n), held


def extra(N, f, T, o, made):
    """kB a signature over the row of Table 1: sent for parts, gates and further batches, and in all sent and received with standard errors. Links keep the depth of the row."""
    K, F, (gate, batch) = low / FILL["K"], 1 / FILL["F"], others(N, f, o)
    slope = np.array([1e3 * (price(N, f, T, o, K + 1e-3 * (i == 0), F + 1e-3 * (i == 1)) - price(N, f, T, o, K, F)) for i in (0, 1)] + [A * gate, A * batch])
    more = made - [K, F, E3 * 1.002 / A, 0]
    x, each = more.mean(0) * slope[:, 0], more @ slope
    return "%.2f, %.2f, %.2f; %.2f +- %.2f; %.2f +- %.2f" % (x[0] + x[1], x[2], x[3], *[z for i in (0, 1) for z in (each[:, i].mean(), each[:, i].std() / sqrt(len(made)))])


class Lists(Large):
    """The share of each price that a dealer lists to the coordinator, on pair keys."""
    more = 1
    def listed(s, *a): return s.more * Large.listed(s, *a)
    def gate(s, n=1, kind="wire"): return s._per(s.listed(s.M - s.d - 2, s.k - 1) / s.out, 0, kind, n)
    def opened(s, n=1, kind="wire"): return s._per((s.k * s._shape(kind)[2] - 1) / s.out, 0, kind, n)
    def batch(s, entries, *a, **k):
        one = Large.batch(s, entries, *a, **k); s.more = 2
        two = Large.batch(s, entries, *a, **k); s.more = 1
        covers = (s.ell / 8 * s.w + 32.5 + 32) * (s.k - 1) / s.out      # the zero covers of Open
        return dict(one, sent=(two["sent"] - one["sent"] + covers) * (entries > 0), down=0)


def attempts(N, f, o, kind):
    """Bytes that a party sends in a batch of attempts, with prices of this kind."""
    w, l = o.get("w", 8), o.get("lanes", 4)
    e = kind(N, f, 2, None, w, l); n = 2 * e.k * l; made = dict(w=n, K=0, F=0)
    kit = bytes_of(N, f, o)["w"][0] - 26 * 10 * (63 + 31 + 1 + 24) / 8
    R["Large"] = kind; part = R["ahead"](N, f, 2, w, l, made, made, 0, (0,) * 5, turn="none", hot="", kits=(n * kit, 0))[0]; R["Large"] = Large
    return sum(v for (_, i), v in part.items() if i == 0) + n * (64.5 * e.drawn(1, "residue", True)[0] + 32 * (w - 1) / e.out)


if __name__ == "__main__":
    E = {N: Large(N, f, 2, None, o.get("w", 8), o.get("lanes", 4)) for N, f, T, o in SIZES}
    share = lambda N, f, o, top: sum(a / E[N].k + b / E[N].k / E[N].l + c for x, (a, b, c) in bytes_of(N, f, o, top).items() if x != "gate") / 1e3
    mine, theirs = [share(N, f, o, 1) for N, f, T, o in SIZES], [row(N, f, T, 2, **o)["held"] for N, f, T, o in SIZES]
    check("with one bit for a line of a part the share of a ready attempt is %s kB, within 2%% of exact_large_costs.py" % [round(x, 2) for x in mine], all(abs(a / b - 1) < 0.02 for a, b in zip(mine, theirs)))
    print("     with the three bits of h for a line, as the record of Table B keeps them:", [round(share(N, f, o, 3), 2) for N, f, T, o in SIZES])
    N, f, T, o = SIZES[-1]
    check("the long-run counts of parts return the row among 100", abs(price(N, f, T, o, low / FILL["K"], 1 / FILL["F"])[0] - row(N, f, T, 2)["up"]) < 1e-9)

    print("\n1. Pools. Batches (runs): K and F made for an attempt | kB more a signature, sent for parts, gates and further batches; in all sent; received | the same with one pool for all slots | MB held at the last batch, the most so far, for K alone, and with one bit for a line")
    PLAN, grow = ((20, 400), (100, 200), (400, 60), (1600, 20)), {}
    for N, f, T, o in SIZES:
        size, e = bytes_of(N, f, o), E[N]
        for B, runs in PLAN:
            made, held = play(e.k, e.l, B, runs, size, 1)
            one, flat = play(e.k, e.l, B, runs, size, 2, False)
            err = lambda x: "%.3f +- %.3f" % (x.mean() / 1e6, x.std() / sqrt(runs) / 1e6)
            print((N, f), "%d (%d): %.3f, %.3f | %s | %s | %s, %s, %s, %s" % (B, runs, *made.mean(0)[:2], extra(N, f, T, o, made), extra(N, f, T, o, one), err(held[:, -1, 0]), err(held[:, :, 0].max(1)), err(held[:, -1, 1]), err(held[:, -1, 2])), flush=True)
            grow[N, B] = [(x[:, -1, 1].mean(), x[:, -1, 1].std() / sqrt(runs)) for x in (held, flat)]
        fill = np.array([[low / FILL["K"] + (1 - low) / FILL["K"] / 20, 1 / FILL["F"], E3 * 1.002 / A, 0]])
        print("     the first fill of K alone adds %s kB over 20 batches; a batch of attempts holds %.3f MB as the sum of its shares" % (extra(N, f, T, o, fill).split(",")[0], 2 * e.k * e.l * share(N, f, o, 3) / 1e3))
    first = {N: 2 * (e.l * bytes_of(N, f, o)["K"][0] + bytes_of(N, f, o)["K"][1] + e.k * e.l * bytes_of(N, f, o)["K"][2]) for (N, f, T, o), e in zip(SIZES, E.values())}
    def ratio(N, i):
        (a, da), (b, db) = ((grow[N, B][i][0] - first[N], grow[N, B][i][1]) for B in (1600, 400))
        return a / b, a / b * sqrt((da / a) ** 2 + (db / b) ** 2)
    show = lambda i: ", ".join("%.2f +- %.2f" % ratio(N, i) for N in E)
    check("from 400 to 1,600 batches (60 and 20 runs) the wires of K beyond two layers grow by %s, within three errors of the root of four" % show(0), all(abs(ratio(N, 0)[0] - 2) < 3 * ratio(N, 0)[1] for N in E))
    check("control: with one pool for all slots they grow by %s" % show(1), all(abs(ratio(N, 1)[0] - 2) > 3 * ratio(N, 1)[1] for N in E))

    print("\n2. kB stored: points of the key modulo q and p, pair keys, and these with keys of three | MB of lists at the coordinator for a batch of attempts")
    for N, f, T, o in SIZES:
        print((N, f), "%.1f, %.1f, %.1f | %.1f" % (2816 * (23 + 10) / 8e3, 32 * (N - 1) / 1e3, 32 * Large(N, f, 3, None, o.get("w", 8), o.get("lanes", 4)).keys / 1e3, N * attempts(N, f, o, Lists) / 1e6))
    r = row(100, 33, 67, 2); x = attempts(100, 33, {}, Large) / r["sigs"] / 1e3
    keep, X["filled"] = X["filled"], lambda _: float("inf")
    z = row(100, 33, 67, 2); X["filled"] = keep
    rest = z["up"] - z["parts"]["after"] - z["parts"]["gate"] - E3 * 1.002 * 128 * Large(100, 33).drawn(1, "residue", True)[0] / 1e3
    check("at whole prices the items of a batch of attempts send %.1f kB a signature among 100, and the row with no parts, gate and run %.1f" % (x, rest), abs(x - rest) < 0.3)
    check("control: the lists alone are %.1f kB of these" % (attempts(100, 33, {}, Lists) / r["sigs"] / 1e3), attempts(100, 33, {}, Lists) < 0.7 * attempts(100, 33, {}, Large))
    sys.exit(1 if bad else 0)
