#!/usr/bin/env python3
"""The prices of proofs/glaze-lasting-pool.md: Glaze on the lasting engine in the main, early and late forms.
Run: python3 lasting_late_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

kB sent; received by one party. The engine is counted by _lasting_pool.py and signing by glaze_joined_prices.py.
A session of the main form that fails K6 at an honest party is run again, and this is counted. A proof on a key block is sent once a pool.
Controls: the count of signing returns the printed first signatures on the session-key engine, the merged block misses the level on the layout of the plain one,
and the count of rounds for repeated pools meets a simulation and misses it when the groups are not counted.
"""
from dataclasses import replace

import _glaze_joined as joined
import _lasting_late as late
import _lasting_pool as engine
import _lasting_setup as setup
import _small_pool as squares
import glaze_tossed_sizes as tossed
import small_pool_prices as small
from _glaze_groups import *
from glaze_joined_prices import mean_block, price

by = {r.no: r for r in ROWS + joined.NARROWER + joined.ROWS}
EXTRA, BITS = 27 + 70 * 26 / 8 + 32, 1286
found = ((argument(813 + BITS, 470, EXTRA, s, beta, q, eta, 14, (8, 14), SHORT), (s, beta, q, eta)) for s in range(14, 44) for beta in range(2, 8) for q in range(19, 27) for eta in range(14, 26))
MERGED, SHAPE = min((x for x in found if x[0][2] <= -192.6), key=lambda x: x[0][0])
TOSSED = tossed.best("I", 13)


def merged_tossed():
    out = []
    for s, beta, q, eta in ((s, b, q, e) for s in range(12, 44) for b in range(2, 9) for q in range(9, 14) for e in range(7, 14)):
        size, e, _, shape = argument(813 + BITS, 470, EXTRA, s, beta, q, eta, 13, (8, 0), SHORT)
        hashed = log2(sum(2.0 ** (x + 200) for x in (e[1], e[2], SHORT, -255))) - 200
        if hashed <= -192.6 and e[0] <= TOSSED["test"] + 6 and e[3] <= TOSSED["call"]:
            out.append((size - 4, (s, beta, q, eta), e[0], e[3]))
    return min(out)


MERGED_TOSSED = merged_tossed()


@functools.cache
def signing(no, toss, merged):
    """Bytes of one signature beside its pool, the chance that a block holds a passing attempt, that a call signs, and the mean blocks and calls."""
    r = by[no]
    size = (MERGED_TOSSED[0] if toss else MERGED[0]) if merged else TOSSED["size"] if toss else None
    x = tossed.tossed_price(r, dict(TOSSED, size=size)) if toss else price(r, k=r.k, proof=size)
    blocks, key, node = x["attempts"] / r.k, (KEY_PROOF + 70) / x["size"], 96 if toss else 48
    own = 1e3 * x["sent"] - x["attempts"] * (x["coins"][0] + key) - node * blocks, 1e3 * x["got"] - x["attempts"] * (x["coins"][1] + key * r.signers) - node * r.signers * blocks
    return own, 1 - (1 - 1 / mean_block(r.level)) ** r.k, x["passes"], blocks, 1 / x["passes"]


def pool_of(r, form, blocks, groups, toss, merged, tree, row):
    slots, opened, openings = late.shape(form, r.chain, r.comb, r.k, blocks, groups, tree)
    if slots > engine.COMMON["slots"] or groups > 64:
        return None
    lanes, s = 3 if toss else 5, r.signers
    x = engine.session(s, slots, opened, openings, row if form == "late" else "final", 2 * lanes * groups if form == "late" else 0)
    lists = costs.listed(s, (96 if toss else 48) * blocks + (192 if toss else 96))
    key = (0, 0) if merged else (KEY_PROOF + 70, (r.t - 1) * (KEY_PROOF + 70)) if form == "late" else costs.listed(s, KEY_PROOF + 70)  # Link lists the proofs of all signers
    return costs.add(x[:2], lists, key), x[2] - 1, x[3], slots


def call_of(r, toss, tree, row):
    eps, check = 5.5 * late.call_openings(r.chain, r.comb, tree), engine.check_call(r.signers, 3 if toss else 5, row)
    return eps + check[0] - 16.5, eps + check[1] - 16.5 * (r.t - 1)


def signs(b, g, p, f, m=1):
    """The chance of m signatures from b blocks and g calls."""
    return sum(stats.binom.pmf(c, b, p) * stats.binom.sf(m - 1, min(c, g), f) for c in range(m, b + 1))


def fails(signers, form, slots):
    """The chance that some honest party fails K6."""
    x = engine.ROWS["final"]
    return 0 if form == "late" else x["lanes"] * x["digits"] * signers * (up(slots, x["deg"]) + 1) * x["mu"] / x["hL"]


def repeated(b, g, p, f, ready, more, call):
    """Mean rounds if pools of b blocks and g groups repeat until one signs. A pool is ready, with its first block scored, after ready rounds."""
    @functools.cache
    def scored(j, left):
        after = lambda x: (lambda y: (more + y[0], y[1]))(scored(j + 1, x)) if j < b and x else (0, 1)
        miss, lost = after(left), after(left - 1)
        return (1 - p) * miss[0] + p * (call + (1 - f) * lost[0]), (1 - p) * miss[1] + p * (1 - f) * lost[1]
    own, again = scored(1, min(g, b))
    return (ready + own) / (1 - again)


def played(b, g, p, f, ready, more, call, runs=200000):
    rng, total = np.random.default_rng(1), 0
    for _ in range(runs):
        done = False
        while not done:
            total, left = total + ready, g
            for j in range(b):
                total += more * (j > 0)
                if rng.random() < p:
                    total, left, done = total + call, left - 1, rng.random() < f
                if done or not left:
                    break
    return total / runs


def best(no, form, m=1, rule=0.99, toss=False, merged=False, trees=(True,), rows=("late 256", "late 1024")):
    """The cheapest pool in bytes sent. With rule None, pools repeat until one signs."""
    r, (own, p, f, blocks, calls), out = by[no], signing(no, toss, merged), []
    for tree in trees:
        for row in rows if form == "late" else rows[:1]:
            each = call_of(r, toss, tree, row) if form == "late" else (0, 0)
            for g in range(m, m + 2 + m // 8 + 1) if form == "late" else (10 ** 6,):
                for b in range(m, 12 if rule is None else 10 ** 4):
                    chance, x = signs(b, g, p, f, m), pool_of(r, form, b, g if form == "late" else 0, toss, merged, tree, row)
                    if x is None or rule and b > 4 * m + 12:
                        break
                    if rule is None or chance >= rule:
                        lost = fails(r.signers, form, x[3]) / (1 - fails(r.signers, form, x[3]))
                        spent = (r.k * (352 * r.fmt.k + 5.5) + 96, r.k * HASH[r.fmt.name] + 100) if form == "early" else (0, 0)
                        cost = [a + calls * e + (w + lost * (w + v)) / m / (chance if rule is None else 1) for a, e, w, v in zip(own, each, x[0], spent)]
                        start, more, call = late.first_rounds(form, r.chain, x[1], x[2], tree, toss)
                        ready = start - call + lost * (start - call - (3 if form == "main" else 0))
                        out.append((cost, b, g, x[3], repeated(b, g, p, f, ready, more, call) if rule is None else ready + call + more * (blocks - 1) + call * (calls - 1), row, tree))
                        if rule:
                            break
    return min(out) if out else None


def on_squares(no, m=1, toss=False, merged=False, tree=True):
    """The pool of squares on session keys, with its tree and on its printed count: bytes per signature and rounds."""
    r, (own, p, f, blocks, calls) = by[no], signing(no, toss, merged)
    b = next(b for b in range(m, 10 ** 4) if signs(b, 10 ** 6, p, f, m) >= 0.99)
    flags, _, x = squares.best(4 * up(b * r.k, 4), r.chain, r.comb, small.weights(r.signers), tree=tree)
    pool_ = costs.add(small.session(r.signers, x), costs.listed(r.signers, (96 if toss else 48) * b + 96 * toss), costs.listed(r.signers, 0 if merged else KEY_PROOF + 70))
    return [a + w / m for a, w in zip(own, pool_)], 12 + 2 * toss + squares.rounds(r.chain, flags, tree) + 3 * blocks + (4 if toss else 2) * calls


def least(no, forms, m=1, **k):
    found = [best(no, f, m, merged=g, trees=(False, True), **k) for f in forms for g in (False, True)]
    return min((x for x in found if x), default=None)


def permutations(form, groups, toss):
    """Calls of Keccak's permutation in a session with one call: the trees, one stream for each leaf at Upload, and one more for the covers of Check."""
    x = engine.ROWS[form]
    rows = up(x["m"] + (12 if form == "final" else 2 * (3 if toss else 5) * groups), x["k"]) + 1 + (form == "final")
    size = rows * x["w"] / 8, 0 if form == "final" else 2 * x["w"] / 8
    return engine.leaves(17) * (2 + sum(ceil(y / 136) for y in size)), engine.leaves(17) * sum(size)


show = lambda x: "none" if x is None else "%.0f; %.0f (%.1f)" % (x[0][0] / 1e3, x[0][1] / 1e3, x[4])
more = lambda x, form: "%d blocks%s, %d slots" % (x[1], ", %d groups, %s" % (x[2], x[5]) if form == "late" else "", x[3])

if __name__ == "__main__":
    old = [costs.add(small.whole(by[n], "squares", small.enough(by[n], 1)), signing(n, False, False)[0]) for n in (203, 221)]
    loose = argument(813 + BITS, 470, EXTRA, 17, 2, 21, 17, 14, (8, 14), SHORT)
    ok = [round(x / 1e4) for y in old for x in y] == [264, 519, 258, 516] and loose[2] > -192
    print("controls: first signatures on the session-key engine %s MB (printed 2.64; 5.19 and 2.58; 5.16); the merged block on the plain layout 2^%.1f: %s"
          % (" and ".join("%.2f; %.2f" % (a / 1e6, b / 1e6) for a, b in old), loose[2], "hold" if ok else "MISSED"))
    print("1. The merged block: %.0f B on (s, layers, positions, tests) = %s, rows %d, columns %d, d0 %d, errors %s, sum 2^%.1f, %.2f times the values hashed; tossed %.0f B on %s, test 2^%.1f, positions 2^%.1f; key block %d B"
          % (MERGED[0], SHAPE, MERGED[3]["rows"], MERGED[3]["nc"], MERGED[3]["d0"], ["%.1f" % e for e in MERGED[1]], MERGED[2], MERGED[3]["wide"] / block()[3]["wide"], *MERGED_TOSSED, KEY_PROOF))
    print("   its term in nats on rows 141 to 149: %.4f" % max(QA * max(tossed.mass(r, h) * ((r.signers - h) * 2.0 ** MERGED_TOSSED[2] + 2.0 ** MERGED_TOSSED[3]) for h in r.honest) for r in ROWS))
    print("   a lane of weights errs with 2^%.2f, five with 2^%.2f" % (log2(2 / (P - 1)), 5 * log2(2 / (P - 1))))
    forms = ("main", "early", "late")
    for title, k in (("2. A first signature, chance 0.99, with the tree", {}), ("3. The same with the merged block", dict(merged=True)), ("4. Tossed, with the key block", dict(toss=True)),
                     ("5. Tossed and merged", dict(toss=True, merged=True)), ("6. Merged, no tree", dict(merged=True, trees=(False,))), ("7. Merged, pools repeated until one signs", dict(merged=True, rule=None)),
                     ("8. Tossed and merged, pools repeated", dict(toss=True, merged=True, rule=None))):
        print(title + ": row | " + " | ".join(forms) + " (rounds in all) | pools")
        for no in (141, 142, 143, 221, 145, 147, 149, 203):
            x = [best(no, f, **k) for f in forms]
            print("%d | %s | %s" % (no, " | ".join(map(show, x)), "; ".join(more(y, f) for y, f in zip(x, forms))))
    print("9. A set that signs m messages on one pool, chance 0.99, row 142, each at its least bytes: m | main store | late store | pool of squares | signatures that repay the larger set-up | K6 fails")
    LATE256, LATE1024, MAIN = setup.Form(degree=256, rank=32, bits=132, **setup.LATE), setup.Form(bits=132, **setup.LATE), setup.Form(rank=10, bits=160, **setup.MAIN)
    sent = lambda f: setup.total(f)[0]
    for m in (1, 2, 3, 5, 10, 100):
        a, c = (least(142, ("main", "early"), m), least(142, ("late",), m, rows=("late 256",))) if m < 100 else (None, None)
        print("%d | %s | %s | %.0f; %.0f | %s | %s" % (m, show(a).split(" (")[0], show(c).split(" (")[0], *[y / 1e3 for y in on_squares(142, m)[0]],
              "%d" % ((sent(MAIN) - sent(LATE256)) / (c[0][0] - a[0][0])) if a and c and c[0][0] > a[0][0] else "none", "%.3f" % fails(17, "main", a[3]) if a else "none"))
    print("   the same under the tossed proof: m | main | late | merged, in the main and in the late form")
    for m in (2, 3, 5, 6, 10):
        pick = lambda fs, **k: min((x for f in fs for mg in (False, True) for x in [best(142, f, m, toss=True, merged=mg, trees=(False, True), **k)] if x), default=None)
        wins = lambda f, **k: (lambda a, b: bool(a and b and a[0][0] < b[0][0]))(*[best(142, f, m, toss=True, merged=mg, trees=(False, True), **k) for mg in (True, False)])
        print("   %d | %s | %s | %s, %s" % (m, show(pick(("main", "early"))).split(" (")[0], show(pick(("late",), rows=("late 256",))).split(" (")[0], wins("early"), wins("late", rows=("late 256",))))
    r = by[142]
    for f in ("main", "late"):
        x = best(142, f, merged=True)
        slots, opened, openings = late.shape(f, r.chain, r.comb, r.k, x[1], x[2] if f == "late" else 0, True)
        parts = engine.fields(17, slots, opened, openings, x[5] if f == "late" else "final", 10 * x[2] if f == "late" else 0)
        print("10. Row 142, %s, merged, kB sent by field: %s; signing %.1f; a call adds %.1f" % (f, ", ".join("%s %.1f" % (a, b / 1e3) for a, b, _ in parts), signing(142, False, True)[0][0] / 1e3,
              call_of(r, False, True, x[5])[0] / 1e3 if f == "late" else 0))
    print("11. Table 6, early order and merged block: row | pool of squares with its tree, MB | main, no tree | main, tree | late, no tree | late, tree | late, tossed, tree | the same, pools repeated | main, tossed, no tree; tree | K6 fails, no tree and tree")
    for no in (141, 142, 143, 145, 147, 221, 203):
        x, cells = on_squares(no), [best(no, f, merged=True, trees=(t,), rows=("late 256",)) for f in ("early", "late") for t in (False, True)]
        cells += [best(no, "late", toss=True, merged=True, rows=("late 256",), rule=u) for u in (0.99, None)] + [best(no, "early", toss=True, merged=True, trees=(t,)) for t in (False, True)]
        print("%d | %.1f; %.1f (%.1f) | %s | %.3f, %.3f" % (no, x[0][0] / 1e6, x[0][1] / 1e6, x[1], " | ".join(map(show, cells)), *[fails(by[no].signers, "main", y[3]) for y in cells[:2]]))
    print("    the pool of squares on row 142, MB (rounds): tossed %.2f; %.2f (%.1f); with a merged block, which no theorem covers there, %.2f; %.2f; section 5 as it stands, with no tree: %s" % (
        *[y / 1e6 for y in on_squares(142, toss=True)[0]], on_squares(142, toss=True)[1], *[y / 1e6 for y in on_squares(142, merged=True)[0]], show(best(142, "main", trees=(False,)))))
    print("    the merged block saves on row 142, late, tree: plain %.0f; %.0f, tossed %.0f; %.0f" % tuple((a - b) / 1e3 for t in (False, True) for a, b in zip(best(142, "late", toss=t)[0], best(142, "late", toss=t, merged=True)[0])))
    print("    ML-DSA-65, late, merged, tree: row | plain | tossed | plain, pools repeated | slots of a block in the three forms, no tree | blocks in a session, blocks for 0.99")
    for no in (211, 214, 212, 213):
        r, (_, p, f, _, _) = by[no], signing(no, False, True)
        room = max([b for b in range(1, 40) if late.shape("late", r.chain, r.comb, r.k, b, 1, False)[0] <= engine.COMMON["slots"]], default=0)
        print("    %d %s | %s | %s | %s | %s | %d, %d" % (no, r.name, *[show(best(no, "late", merged=True, rows=("late 256",), **u)) for u in ({}, dict(toss=True), dict(rule=None, trees=(False, True)))],
              ", ".join("%d" % late.shape(g, r.chain, r.comb, r.k, 1, 1, False)[0] for g in forms), room, next(b for b in range(1, 99) if signs(b, 99, p, f) >= 0.99)))
    print("12. Rounds of the program with the tree on chains 6 to 23: %s. Rounds if the first block signs, chain 13, with the tree; without: main, early, late | tossed" % " ".join("%d" % squares.rounds(n, tree=True) for n in range(6, 24)))
    print(" | ".join(", ".join("%d; %d" % tuple(late.first_rounds(f, 13, 6, 4, t, toss)[0] for t in (True, False)) for f in forms) for toss in (False, True)))
    s, q = late.squares(13, 128, True)
    print("13. Chain 13 with the tree: squares %d, slots of a coin %d, of a group %d, openings at a call %d (%.1f kB), claims %d; a group costs %.1f kB at Upload and Multiply on late 256"
          % (s + q, s + q + 1, 5 * (s + q + 1), 5 * (s + q), 5.5 * 5 * (s + q) / 1e3, late.claims(13, 128), 5 * (s + q + 1) * (75 + 48) / 8e3 + 16 * 10 / 12 * 31 * 16.5 / 1e3))
    poly = q + 2 * (s + q + 5) + 6
    print("14. A check by one polynomial at six points would take %d slots and %d openings at the call in place of %d and %d: %.1f kB less for two groups and one call" % (
        poly, q + s + q + 5 + 6, 5 * (s + q + 1), 5 * (s + q), (2 * (5 * (s + q + 1) - poly) * 123 / 8 + 5.5 * (5 * (s + q) - (q + s + q + 11))) / 1e3))
    rival = on_squares(142)[0][0]
    print("15. Set-ups at 17 of 25: form | MB sent; received | stored | first signature on row 142 | new sets that repay it: of a party, of the group")
    for name, f, x in (("late, 256", LATE256, best(142, "late", merged=True, rows=("late 256",))), ("late, 256, tossed", LATE256, best(142, "late", merged=True, toss=True, rows=("late 256",))),
                       ("late, 1,024", LATE1024, best(142, "late", merged=True, rows=("late 1024",))), ("late, 1,024, tossed", LATE1024, best(142, "late", merged=True, toss=True, rows=("late 1024",))),
                       ("main", MAIN, best(142, "early", merged=True, trees=(False,)))):
        print("%s | %.0f; %.0f | %.0f | %s | %d, %d" % (name, *[y / 1e6 for y in setup.total(f)], setup.store(f) / 1e6, show(x), ceil(sent(f) / (rival - x[0][0])), ceil(sent(f) * 25 / 17 / (rival - x[0][0]))))
    gap = [best(142, "late", merged=True, toss=t, rows=("late 1024",))[0][0] - best(142, "late", merged=True, toss=t, rows=("late 256",))[0][0] for t in (False, True)]
    print("    degree 1,024 stays cheaper for the first %d new sets of a party (tossed: %d); at 13 of 19, degree 1,024: %s; tossed %s" % (*[(sent(LATE256) - sent(LATE1024)) / y for y in gap],
          *[show(best(147, "late", merged=True, toss=t, rows=("late 1024",))) for t in (False, True)]))
    small_ = replace(LATE256, parties=19, signers=13), replace(MAIN, parties=19, signers=13)
    print("    at 13 of 19, late 256 and main: MB sent %s, stored %s" % (", ".join("%.0f" % (sent(f) / 1e6) for f in small_), ", ".join("%.0f" % (setup.store(f) / 1e6) for f in small_)))
    print("16. Work of a session at 17 signers, one stream a leaf: form | millions of permutations | MB of stream")
    for name, x in (("late, two groups", permutations("late 256", 2, False)), ("late, tossed", permutations("late 256", 2, True)), ("main", permutations("final", 0, False))):
        print("%s | %.1f | %.0f%s" % (name, x[0] / 1e6, x[1] / 1e6, "" if name == "main" else "; %.1f million if the trees are grown again at Check" % ((x[0] + 2 * engine.leaves(17)) / 1e6)))
    places = lambda g, l: up(48 + 2 * l * g, 12) + 1 + 2 * g      # rows, the cover of the early test and two covers for each group
    calls_ = lambda g, l: 1 - 2.0 ** -11 + up(places(g, l) + 1, 8)      # one call for two children, and blocks of eight words with the spare among them (specs/glaze-lasting.md, section 3)
    print("    under the readings (a) to (c), groups: places and calls a leaf, MB of residues, on five lanes; on three | " + " | ".join(
        "%d: " % g + "; ".join("%d, %.0f, %.0f" % (places(g, l), calls_(g, l), engine.leaves(17) * places(g, l) * 16.5 / 1e6) for l in (5, 3)) for g in (1, 2, 3, 4, 6)))
    print("17. Three tossed lanes over 2^64 runs of 2 and 64 groups at phi 7.2: 2^%.1f, 2^%.1f; K6 at the caps: %.3f" % (*[64 + log2(7.2 * g) - 3 * log2(engine.P) for g in (2, 64)], fails(32, "main", 16384)))
    print("18. Pools on session keys beside a late store, row 142: proof | one late pool at 0.99, least kB a signature (messages) | late pools that are used up (blocks, groups) | signatures from which one pool of squares sends less than these")
    for toss in (False, True):
        x = min((y[0][0], m) for m in range(1, 11) for y in [least(142, ("late",), m, toss=toss, rows=("late 256",))] if y)
        own, p_, f_, _, calls = signing(142, toss, False)
        full = min((own[0] + calls * call_of(by[142], toss, tree, "late 256")[0] + y[0][0] / sum(signs(b, g, p_, f_, m) for m in range(1, g + 1)), b, g)
                   for tree in (False, True) for b in range(18, 27) for g in range(11, 19) for y in [pool_of(by[142], "late", b, g, toss, False, tree, "late 256")] if y)
        last = max(m for m in range(64, 96) if on_squares(142, m, toss, tree=False)[0][0] >= full[0])
        ok = ok and full[0] < x[0] and 64 < last < 90 and on_squares(142, last + 1, toss, tree=False)[0][0] < on_squares(142, last + 1, toss)[0][0]
        print("%s | %.0f (%d) | %.0f (%d, %d) | %d" % ("tossed" if toss else "plain", x[0] / 1e3, x[1], full[0] / 1e3, full[1], full[2], last + 1))
    refused = lambda f: log2(2 ** engine.ROWS[f]["w"] - engine.ROWS[f]["Q"]) - engine.ROWS[f]["w"]
    spare = lambda f, words, streams: 2 * (log2(words) + refused(f)) + log2(streams)
    most = up(48 + 2 * 5 * 64, 12) + 1 + 2 * 64
    runs = [spare("late 256", most, 2 * 31 * 31), spare("final", 7, 2 * 31 * 31), spare("late 256", 700, 2 * 31 * 31), spare("final", 5600, 2 * 31 * 31),
            spare("late 256", 31 * 700, 31), spare("final", 31 * 5600, 31)]
    ok = ok and LATE256.rows + 8 < 700 and MAIN.rows + 8 < 5600 and max(runs) < -203 and not spare("late 256", most, 2 * 31 * 31) - refused("late 256") < -201
    print("19. A spare word: a word is refused with 2^%.1f (late) or 2^%.1f (main); log2 of the distance in a run: session %.1f, %.1f; set-up %.1f, %.1f; seeded tags %.1f, %.1f; control, a refused word reduced in place: %.1f"
          % (refused("late 256"), refused("final"), *runs, log2(most * 2 * 31 * 31) + refused("late 256")))
    print("20. Products by carries, bt - 43 bits a coefficient, row 142: form | kB saved, sent; received | first signature | deviation of the sum over Q, by carries and by the printed Decode")
    from lasting_pool_rows import width
    r = by[142]
    for name, f, k in (("late", "late", {}), ("late, tossed", "late", dict(toss=True)), ("main, no tree", "early", dict(trees=(False,)))):
        x = best(142, f, merged=True, **k)
        row = engine.ROWS[x[5] if f == "late" else "final"]
        slots, opened, _ = late.shape(f, r.chain, r.comb, r.k, x[1], x[2] if f == "late" else 0, x[6])
        n, bits = up(slots, row["deg"]) * row["deg"], engine.bt(17) - 43
        saved = n * engine.bt(17) / 8 - n * bits / 8 - 5.5 * opened, (5.5 * (n - opened) - n * 5 / 8) / 17
        dev = [sqrt(17 * (float(width(row["pm"])) / row["Q"]) ** 2 + 17 * step * step / 12) for step in (2.0 ** -bits, engine.P / 2 ** engine.bt(17))]
        ok = ok and dev[0] < dev[1]
        print("%s | %.1f; %.1f | %.0f; %.0f | %.3f, %.3f" % (name, saved[0] / 1e3, saved[1] / 1e3, (x[0][0] - saved[0]) / 1e3, (x[0][1] - saved[1]) / 1e3, *dev))
    case = 3, 1, 0.6, 0.7, 12, 3, 3
    model, run = repeated(*case), played(*case)
    ok = ok and abs(model - run) < 0.1 and abs(repeated(3, 3, *case[2:]) - run) > 0.5
    print("control: rounds of repeated pools %.2f by the recursion, %.2f in 200,000 plays, %.2f if groups never run out" % (model, run, repeated(3, 3, *case[2:])))
    sys.exit(0 if ok else 1)
