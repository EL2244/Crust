"""Prices of Frazil for large groups with few signers (proofs/tables-large-alone.md), on the units of _large_more.py.

Run:  python3 tables_few_costs.py              (about two minutes)
      python3 tables_few_costs.py --controls   doubles the gates of a place; the first check must then fail

An entry gives kB sent; received for a later signature. Inside, the busiest party is a signer that also prepares. A helper's bytes are means over the helpers.
"""
import contextlib
import io
import sys
from functools import lru_cache
from math import ceil, log2
from pathlib import Path

import numpy as np

import _large_more as LM
from _large_more import GATES, ML, add, chances, cores, fixed, less, units, work

HERE, TWICE, bad = Path(__file__).resolve().parent, 2 if "--controls" in sys.argv else 1, []
HM, LINES = ML["HM"], ML["ML"]
WIDE = {5: 64, 6: 54, 8: 40}
PLANS = dict(one=(1, 0, 1, 1), coin=(1, 0, 1, 1), two=(2, 0, 2, 3), three=(3, 0, 2, 5), pipe=(1, 1, 1, 3))      # positions a step; masks ahead; so many groups are paired with so many wires of kits
P = 0.584

def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def formula(n, ahead):
    """With kits to spare, for one release: lists, rounds but for a late response, steps, bodies, opened and masked kits."""
    steps = 1 / (1 - (1 - P) ** n)
    return np.array([1, 1 + (2 + steps if ahead else 3 * steps), steps, n * steps, n * (steps + ahead), n * (steps + 2 * ahead)])


@lru_cache(None)
def pool(attempts, n, ahead, groups, wires, runs=400):
    """The same counts by a walk through the messages, on pools of so many attempts. Each message answers what was opened, opens what was masked and masks
    what the request names. A position that may be dead is masked only if its attempt keeps a kit for a later list."""
    rng, out, passes, places = np.random.default_rng(1), np.zeros(6), 0, range(round(attempts / groups))
    for _ in range(runs):
        free, left, kit = ([x for _ in places] for x in (groups, groups, wires))
        while sum(free):
            listed, masked, opened, done, hit = [], 0, 0, 0, False
            out[:2] += 1
            while not hit:
                new = []
                for _ in range(n * bool(ahead or masked == done)):
                    sure = masked + len(new) == done
                    can = [x for x in places if free[x] and kit[x] > left[x] - sure]
                    if can:
                        x = (min if sure else max)(can, key=lambda x: kit[x] - left[x])
                        free[x] -= 1; kit[x] -= 1; new.append(x)
                if masked == done and not new:
                    break
                out[1:] += 1, opened > done, opened - done, masked - opened, len(new)
                for at in range(done, opened):
                    left[listed[at]] -= 1
                    if rng.random() < P:
                        hit = True
                        for x in listed[at + 1:] + new: free[x] += 1
                        break
                listed, masked, opened, done = listed + new, masked + len(new), masked, opened
            passes += hit
    return out / passes


def counts(plan, attempts):
    return np.array([1, 4, 1, 1, 1, 1]) / P if plan == "one" else pool(attempts, *PLANS[plan])


def rows(N, M, f, T, w=8, lanes=4, g=2, size=(68, 272), plan="one", early=False, outside=False, keepers=False, s=None, cut=True, three=False, cells=128, gates=GATES["deep"], turns=True, twice=1, first=False):
    """keepers: the keys belong to f + 1 helpers. three: no step Open. turns: inside, makers of noise are taken from the helpers that do not sign, as far as this lowers the largest load."""
    e, pair = units(M, f, g, None, w, lanes)
    k, eK, s, chain, own = e.k, e.ell / 8, s or WIDE[w], plan != "one", f + 1 if keepers else T
    n, n1, out = 64 + s, 17 + s, []
    row = lambda bits, products: (bits / k * e.pan(products), 0)      # one element of a packed wire, for one slot
    wide = lambda x, bits: (x.drawn(bits, "residue")[0], bits * x.out / M / k)      # one element of a mask whose reply is a slice
    nU, nG, kinds = ceil(256 / w), ceil(128 / w), 1 + chain
    for public in (False, True):
        core, kit, load, entries = cores(e, pair, gates, public, twice)
        nonce = add((1, core), (256 * 17, (e.pan(), 0)), (nU, wide(e, n1 * w)), (nU, row(n1 * w, False)))
        plain = (w * pair.listed(M - e.d - 2, k * (1 - 1 / w)) / e.out / k, w * e.out / M / k)
        bit = less(add((1, (e.pan(), 0)), (1, plain)), add((w / lanes / k, (1 + pair.listed(lanes * (M - e.d - 2), lanes * k - 1) / e.out, 0)), (1, (0, plain[1]))))
        kit = add((1, kit), (64, (e.pan(), 0)), (1, wide(pair, n * w)), (2 + own, pair.drawn(n * w, "residue")), (3 + own, row(n * w, False)), (1 + nG + own * (1 + three), row(n * w, True)), (cells, bit))
        if three:      # an offset for each owner, which each verdict bit multiplies
            kit = add((1, kit), (own, pair.drawn(8 * eK, "residue")), (own, row(8 * eK, False)), (cells * own, row(8 * eK, True)))
        else:
            kit = add((1, kit), (2 + kinds * own, pair.drawn(8 * eK, "residue")), (1 + kinds * own, row(8 * eK, False)), (cells + kinds * own, row(8 * eK, True)))
        tag = add((nU, row(n1 * w, True)))
        gamma = add((nG, pair.equal(n, w)), (128 * 64, (e.pan(False), 0)))
        fx, ahead = fixed(e, pair, size, entries, gates, (), ((e.ell * s / 8,), (e.ell * s / 8,)), first=first)
        f1 = fixed(e, pair, size, entries, gates, (), ((e.ell * s / 8,), (e.ell * s / 8,)), first=True)[0]      # a first batch uses up no earlier deal
        hand = (nG * n * w / 8 * e.pan(False) + 3680 * (f + 1) / M + 32 * T, 64 * T + 200)      # once for a hand-off, at a helper
        key = w * (s + 1 + ceil(log2(T + 1))) / 8 if cut else w * n / 8

        def parts(a, test, fit, commit):
            lists, rounds, steps, bodies, opened, masked = counts(plan, size[0]) / fit
            ring = steps
            if keepers:      # showings answer a position only after a refusal at the one before, each with a key in the ring
                bodies = ring = 1 / P / fit
                rounds = lists + 2 * steps + bodies
            kits, pairs = a * PLANS[plan][3] / PLANS[plan][2], a * PLANS[plan][3]
            up = lists * (32 * own if keepers else 64 + 32) + masked * n * w / 8 * (1 + three) + opened * (n * w / 8 + eK) * (not three) + ring * own * key + bodies * ((1 if three else kinds) * own * eK + 16 * (not keepers)) + (bodies if early else 1 / fit) * 3680
            down = lists * (300 + 32 * own + 33 * chain) + masked * 60 + opened * (2 * n * w / 8 + eK) + a * 2688 + keepers * own * (a * (64 + eK) + lists * 64) + a / size[0] * (64 * T + 232)      # keepers commit to the coin in place of the signers
            more = keepers * own / M * (a * (64 + kinds * own * eK) + lists * 64)
            p = dict(nonces=add((a / 8, nonce)), tags=add((pairs / 8, tag)), kits=add((kits / 8, kit), (kits / size[1] / 8, gamma)), batches=add((a / size[0], fx[0]), (kits / size[1], fx[1]), (a / size[0] / 8, load)),
                     hand=(a * commit[0] + a / size[0] * hand[0] + more, a / size[0] * hand[1]), after=(up + a / size[0] * 64, down))
            parts.kits = kits
            return p, rounds - three * (lists if PLANS[plan][1] else steps) + (not early) / fit

        found = []
        for T1 in range(e.d + 1, min(M, max(e.d + 12, 8 * f // 5)) + 1, 1 + (k < 3 and f > 20)):
            for T2 in range(max(T1, min(M, 2 * f - 6)), M + 1):
                for r in (12, 13, 14):
                    test, fit, _, _ = chances(f, T1, T2, r)
                    if fit < 0.85:
                        continue
                    a, mean = 1 / (test * fit), (3680 * T1 + 192 * r * T2) / M
                    p, rounds = parts(a, test, fit, (mean, 0))
                    up, down = (sum(y[i] for y in p.values()) / 1e3 for i in (0, 1))
                    helper, top = up - p["after"][0] / 1e3, up
                    if turns and not outside and M > T:      # the least share of a signer, or equal loads
                        least = a * (3680 * max(0, T1 - M + T) + 192 * r * max(0, T2 - M + T)) / T
                        top = helper + max(least - a * mean + p["after"][0], T / M * p["after"][0]) / 1e3
                    found.append(dict(kB=top, down=down, helper=helper, hdown=down - p["after"][1] / 1e3, rounds=rounds, parts=p, k=k, at=(T1, T2, r), test=test, fit=fit))
        x = min(found, key=lambda y: y["kB"])
        a = 1 / (x["test"] * x["fit"])
        parts(a, x["test"], x["fit"], (0, 0))
        x.update(public=public, a=a, kits=parts.kits, kit=kit[0] / 8, nonce=nonce[0] / 8e3, signer=[y / 1e3 for y in x["parts"]["after"]], ahead=ahead, key=key,
                 secs=work(e, a, parts.kits, gates, public) + parts.kits * 0.01, hand=hand[0] / 1e3,
                 fill=(size[0] * (nonce[0] + PLANS[plan][3] * tag[0]) + load[0] + size[1] * kit[0] + gamma[0]) / 8e6 + (f1[0][0] + f1[1][0]) / 1e6,
                 keep=(3680 + 2688 + nU * n1 * w / 8 * (1 + x["parts"]["tags"][0] / (tag[0] / 8) / a) + parts.kits / a * ((4 + nG + 2 * own) * n * w / 8 + (1 + cells + 2 * kinds * own) * eK)) / 1e3)
        out.append(x)
    return min(out, key=lambda x: x["kB"] + x["down"])


def named(N, f, T, w, l, size, chain=0):
    """The form with 2f + 1 signers if it too fixes its set before Commit and takes makers from the holders that do not sign: kB from the busiest party."""
    x, best = LM.rows(N, N, f, T, w, l, size=size, chain=chain, public=False), 1e9
    kz, eK, a0 = LM.lanes_of(N, f), ceil(256 / w) * w / 8, 1 / (x["test"] * x["fit"])
    kits0 = LM.chain_counts(a0, x["test"], x["fit"], chain)[1]
    whole, lo = x["parts"]["blinds"][0] / (a0 * T + LM.chain_counts(a0, x["test"], x["fit"], chain)[0]), max(f + x["k"] - 1, f + kz - 1) + 1
    for T1 in range(lo, N + 1):
        for T2 in range(max(lo, min(N, 2 * f - 6)), N + 1):
            for r in (12, 13, 14):
                test, fit, _, _ = chances(f, T1, T2, r)
                if fit >= 0.85:
                    a = 1 / (test * fit)
                    lists, kits, sums, bodies, _ = LM.chain_counts(a, test, fit, chain)
                    after, noise = lists * eK + sums * T * eK + kits * 8 * w + bodies * 3680 / kz, a * (3680 * T1 + 192 * r * T2) / N
                    ahead = a / a0 * (x["parts"]["nonces"][0] + x["parts"]["load"][0]) + kits / kits0 * x["parts"]["kits"][0] + (a * T + lists) * whole + a / size[0] * x["fixed"][0][0] + kits / size[1] * x["fixed"][1][0] + noise
                    best = min(best, ahead + max(a * (3680 * max(0, T1 - N + T) + 192 * r * max(0, T2 - N + T)) / T - noise + after, T / N * after))
    return best / 1e3


def helped(T, N, f, g=2):
    """Helped Moulin, packed where it can be, and the same on lines (packed: outside the claim of its file): kB from the busiest party."""
    r, p = HM.Run(T, N, f, N, 32, helped=True), HM.STANDARD
    k = min(16, (N - 2 * f + 1) // 2)
    lines = LINES["packed"](35, g, True, T, 1, f, k, max(2 * f + 1, 2 * (f + k) - 1), 2 * f + 1) if k > 1 else LINES["helped"](T, f, 35, g)[0]
    return max(max(r.sent) / 32, r.sent[0] / 32 + HM.four_rounds(T, 1)) / p / 1e3, lines / 1e3


def sealed():
    space = {"__file__": str(HERE.parent / "moulin" / "sealed-helpers.py"), "__name__": "sealed"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE.parent / "moulin" / "sealed-helpers.py").read_text().split("\ndef control")[0], space)
    return space["cost"]


both = lambda x: "%.0f; %.0f" % (x["kB"], x["down"])
apart = lambda x: "%.1f; %.1f | %.0f; %.0f" % (*x["signer"], x["helper"], x["hdown"])
ALL = (("one", 0), ("coin", 0), ("one", 1), ("coin", 1), ("two", 0), ("three", 0), ("two", 1), ("three", 1), ("pipe", 1))
INSIDE = ((25, 8, 5, 3, (30, 255)), (50, 16, 8, 4, (36, 288)), (100, 33, 8, 4, (68, 272)), (200, 66, 8, 4, (68, 272)))

if __name__ == "__main__":
    print("1. Controls")
    x = LM.rows(100, 100, 33, 67, base=True, twice=TWICE)
    check("the model returns the printed 57; 43 of the form with 67 signers: %s" % both(x), round(x["kB"]) == 57 and round(x["down"]) == 43)
    if TWICE > 1:
        sys.exit(len(bad) != 1)
    check("rivals return 379 and 192 (helped), 193 and 509 (lines): %s" % [round(v) for a in ((9, 25, 8), (34, 100, 33), (13, 25, 12)) for v in helped(*a)], [round(helped(9, 25, 8)[0]), round(helped(34, 100, 33)[0]), round(helped(9, 25, 8)[1]), round(helped(13, 25, 12)[1])] == [379, 192, 193, 509])
    rich = {a: pool(680, n, ahead, 1, 9, 60) for a, (n, ahead, _, _) in PLANS.items() if a != "one"}
    check("with kits to spare the walk meets the formulas: %s" % {a: [round(float(v), 2) for v in b] for a, b in rich.items()}, all(abs(formula(*PLANS[a][:2]) - b).max() < 0.03 for a, b in rich.items()))
    check("control: with one kit for an attempt a pipeline takes %.2f rounds, not %.2f" % (pool(68, 1, 1, 1, 1)[1], formula(1, 1)[1]), pool(68, 1, 1, 1, 1)[1] > formula(1, 1)[1] + 1)
    print("   on pools of 68 (lists, rounds, steps, bodies, opened, masked):", {a: [round(float(v), 2) for v in counts(a, 68)] for a in PLANS})
    print("   the term for keys in the ring, at 2^67 kits and 2^128 calls:", {w: round(67 + 128 + log2(s + 2) - w * (s + 1), 1) for w, s in WIDE.items()}, "; at s = 32 and w = 8:", round(67 + 128 + log2(34) - 264, 1))
    print("\n2. Inside, f + 1 sign, all prepare. Plans:", ", ".join(a + ("+early" if b else "") for a, b in ALL))
    for N, f, w, l, size in INSIDE:
        for g in (2, 3):
            xs = [rows(N, N, f, f + 1, w, l, g, size, a, b) for a, b in ALL]
            print(f"   {f + 1} of {N}, keys of {g} |", " | ".join("%s at %.1f" % (both(x), x["rounds"]) for x in xs))
            if g == 2:
                for x in (xs[0], xs[6]):
                    print("      %s; helper %.0f; %.0f; signer's part %.1f; %.1f; kits %.2f at %.0f B; nonce %.1f kB; key %.0f B; %.2f core-seconds; fill %.1f MB; the coordinator keeps %.0f kB an attempt; panels %s" % (LM.split(x), x["helper"], x["hdown"], *x["signer"], x["kits"], x["kit"], x["nonce"], x["key"], x["secs"], x["fill"], x["keep"], x["at"]))
        T2 = LM.SET[[y[0] for y in LM.SET].index(N)][2]
        print("      helped Moulin %.0f, on lines %.0f, on lines and keys of three %.0f;" % (*helped(f + 1, N, f), helped(f + 1, N, f, 3)[1]) if N <= 128 else "     ", f"{T2} online, the form that aborts: {LM.show(LM.rows(N, N, f, T2, w, l, size=size))};",
              "no turns %s, %s; whole keys %s; s = 32 or 52 %s; three rounds %s at %.1f; short circuits %s;" % (both(rows(N, N, f, f + 1, w, l, 2, size, turns=False)), both(rows(N, N, f, f + 1, w, l, 2, size, "two", 1, turns=False)), both(rows(N, N, f, f + 1, w, l, 2, size, cut=False)), both(rows(N, N, f, f + 1, w, l, 2, size, s=32 if w == 8 else 52)), *(lambda y: (both(y), y["rounds"]))(rows(N, N, f, f + 1, w, l, 2, size, "two", 1, three=True)), both(rows(N, N, f, f + 1, w, l, 2, size, gates=GATES["shallow"]))),
              "absent helpers", ", ".join("%d: %s" % (a, both(rows(N, N - a, f, f + 1, w, l, 2, size))) for a in (1, 2, 4, f // 2, N - 2 * f - 1) if N - a + 1 <= 256))
    print("\n3. Fewer spare parties, lists of one position, late response: pair keys, at rounds; keys of three, at rounds; helped Moulin; on lines, and on keys of three")
    for N, f, w, l, size in ((100, 25, 8, 4, (75, 275)), (100, 40, 8, 4, (70, 280)), (100, 45, 8, 4, (70, 280)), (99, 48, 8, 4, (64, 256)), (99, 49, 8, 4, (64, 256)), (50, 20, 6, 3, (60, 255)), (49, 24, 6, 3, (64, 256)), (25, 10, 5, 3, (36, 255)), (25, 12, 5, 3, (36, 256)), (17, 8, 5, 3, (36, 256))):
        x, y = (rows(N, N, f, f + 1, w, l, g, size) for g in (2, 3))
        print(f"   {f + 1} of {N}, {x['k']} slots: {both(x)} at {x['rounds']:.2f}; {both(y)} at {y['rounds']:.2f}; %.0f; %.0f, %.0f; on 32 cells about %s" % (*helped(f + 1, N, f), helped(f + 1, N, f, 3)[1], both(rows(N, N, f, f + 1, w, l, 2, size, cells=32))))
    print("\n4. Outside: signer sent; received | helper sent; received")
    cost = sealed()
    for N, f, w, l, size in INSIDE[:3]:
        for T in (3, 17, 67):
            xs = [rows(N, N, f, T, w, l, 2, size, a, b, True) for a, b in (("one", 0), ("coin", 0), ("two", 0), ("two", 1))]
            y = [rows(N, N, f, T, w, l, 2, size, a, b, True, True) for a, b in (("coin", 0), ("two", 1))]
            a, b = cost("A", "seeds", f, N, T), cost("four rounds", "", f, N, T)
            print(f"   {T} beside {N}, {f} corrupt |", " || ".join("%s at %.1f" % (apart(x), x["rounds"]) for x in xs), "|| keepers", " || ".join("%s at %.1f" % (apart(x), x["rounds"]) for x in y),
                  "|| keys of three %.0f || one number %.1f; %.0f at %.1f || helped Moulin %.1f; %.0f at %.1f" % (rows(N, N, f, T, w, l, 3, size, "coin", 0, True)["helper"], a["signer"] / 1e3, a["helper"] / 1e3, a["rounds"], b["signer"] / 1e3, b["helper"] / 1e3, b["rounds"]))
        T2 = LM.SET[[y[0] for y in LM.SET].index(N)][2]
        z = LM.rows(N, N, f, T2, w, l, size=size)
        print("      servers on the form that aborts, mean over servers: %.0f at %.1f rounds after the approval;" % (z["helper"] + (z["kB"] - z["helper"]) * T2 / N, z["rounds"]),
              "on chains", ", ".join("%.0f at %.2f" % (y["helper"] + (y["kB"] - y["helper"]) * T2 / N, y["rounds"]) for y in (LM.rows(N, N, f, T2, w, l, size=size, chain=c) for c in ((3, 0), (3, 1)))))
    for N, f, w, l, size in INSIDE:      # what a signer expands and keeps for an attempt with one kit, with lists of one position
        x, T, s = rows(N, N, f, f + 1, w, l, 2, size), f + 1, WIDE[w]
        d, eR, eU, eK, nU, nG = f + x["k"] - 1, (64 + s) * w / 8, (17 + s) * w / 8, (-(-256 // w) * w) / 8, ceil(256 / w), ceil(128 / w)
        lin, pro = nU * eU + (3 + T) * eR + (1 + T) * eK, nU * eU + (1 + nG + T) * eR + (128 + T) * eK
        print(f"   a signer at {T} of {N}: %.0f kB of streams and %.1f kB of shares for an attempt" % ((3680 * x["at"][0] + ((d + 1) * lin + (2 * d + 1) * pro) / x["k"]) / 1e3, (lin + pro + 2688 + 3680) / 1e3))
    print("\n5. 34 of 100, other batches (attempts, kits):", ", ".join(f"{s}: {both(rows(100, 100, 33, 34, size=s))}" for s in ((17, 68), (34, 136), (136, 544))), "; more signers:", ", ".join(f"{T}: {both(rows(100, 100, 33, T))}" for T in (40, 50, 66)))
    print("\n6. Beside the form with 2f + 1 signers, and the least pool")
    for (N, f, w, l, size), (_, _, T2, _, _, size2) in zip(INSIDE, LM.SET):
        x, chains = rows(N, N, f, f + 1, w, l, 2, size), (0, (3, 0), (3, 1))
        k, y = x["k"], rows(N, N, f, f + 1, w, l, 2, (x["k"], x["k"]), first=True)
        print(f"   {N}: two a step, late, noise spread over all {both(rows(N, N, f, f + 1, w, l, 2, size, 'two', 0, turns=False))}; {T2} sign, no chain, a body a round, all at once:",
              ", ".join("%.0f at %.2f" % (z["kB"], z["rounds"]) for z in (LM.rows(N, N, f, T2, w, l, size=size2, chain=c) for c in chains)), "; with the set fixed ahead:", ", ".join("%.0f" % named(N, f, T2, w, l, size2, c) for c in chains),
              "; f absent: %.0f against %.0f" % (rows(N, N - f, f, f + 1, w, l, 2, size)["kB"], LM.rows(N, N - f, f, T2, w, l, size=size2)["kB"]))
        print("      lists a signature %.2f, or %.2f at two a step; a set that signs once %.2f MB; a cold start %.2f; %.2f MB; noise of the hand-off of a batch %.2f MB" % (
            x["a"], counts("two", size[0])[0] / x["fit"], ((x["helper"] - x["a"] / size[0] * x["hand"]) * k / x["a"] + x["hand"]) / 1e3, (y["helper"] * k / y["a"] + y["signer"][0]) / 1e3, (y["hdown"] * k / y["a"] + y["signer"][1]) / 1e3 + ((k - y["a"]) * 2688 + (1 - y["a"] / k) * (64 * (f + 1) + 232)) / 1e6, x["parts"]["hand"][0] * size[0] / x["a"] / 1e6))
    print("   work with no spare party:", ", ".join("%d of %d: %.1f s" % (f + 1, N, rows(N, N, f, f + 1, 5, 3, 2, (36, 256))["secs"]) for N, f in ((17, 8), (25, 12))))
    sys.exit(1 if bad else 0)
