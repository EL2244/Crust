"""The rows of Glaze with a centred row and their prices: two variants of proofs/glaze-centred.md, Table 1 of proofs/glaze-variants.md,
and the tables of prices in the notes on the centred row, on more signers and on ML-DSA-87's verifier.

Run: python3 glaze_centred_costs.py   (needs numpy and scipy; about six minutes on four cores)

The model and its ideal parts are in _glaze_costs.py. The pass is that of the crate's steering, on nine or three keys for a centred row and on one key for a
plain row and for four times the offsets, so a count of attempts carries an error of up to about 1%. Searches read the grid on three keys.
1. From the widths of each row that the crate lists (list.rs) the model must return B, the level, the chain and the block, and a search over widths must gain little. A search
ranks all widths roughly and prices the best 8 in full, or 30 where it tests a row.
2. The plain row beside each row takes the widths with the least sum of both directions, and no check of the proof runs on it.
3. Prices of the plain rows. 4. A narrower column 0 and four times the offsets.
Controls: B misses each row at the cap for two widths, and five large rows lie over 3% under the best rows with dev0 = dev2.
"""
from multiprocessing import Pool

from _glaze_costs import *

checks, sent = [], lambda r: price(r).sent
kb = lambda p: "{:,.0f}; {:,.0f}".format(p.sent, p.received)
few = lambda x: "{:,.{}f}".format(x, 1 if x < 20 else 0)
less = lambda a, b: "%.0f%%" % (100 * (1 - a / b))
THREE = (12, 23, 26)


def check(text, holds):
    checks.append(bool(holds))
    print("ok  " if holds else "FAIL", text)


def search(job):
    no, kind, offsets, how = job
    r = centred()[no]
    return again(r.fmt, r.key, r.t, r.n, r.signers, kind, offsets, **{False: {}, True: {"cost": sent}, "wide": {"top": 30}}[how])


def remake(job):
    no, narrow, whole = job
    r = centred()[no]
    return make(r.fmt, r.key, r.t, r.n, r.signers, 11, r.dev1, r.dev2, r.dev0, nine if whole else measured("centred", narrow=narrow), whole, narrow=narrow)


if __name__ == "__main__":
    moments(F65), moments(F87)
    rows, narrower = centred(), (1, 0.985, 0.97, 0.95)
    jobs = [(no, kind, 4096, how) for kind, how in (("centred", "wide"), ("plain", "wide"), ("plain", False), ("even", False)) for no in rows] + [(no, kind, 16384, False) for kind in ("plain", "centred") for no in THREE] + \
        [(no, kind, 4096, True) for kind in ("centred", "plain") for no in THREE]
    again_jobs = [(no, 1, True) for no in rows] + [(no, x, False) for no in (12, 20, 26) for x in narrower]
    with Pool(4) as workers:
        best, made = dict(zip(jobs, workers.map(search, jobs, 1))), dict(zip(again_jobs, workers.map(remake, again_jobs, 1)))
    print("1. Row | deviations | variance of a rest | cap | B | level | chain | block | format passes | prepared | kB of the pool per attempt | the search: deviations, sum")
    gain, two = {}, []
    for no, r in rows.items():
        m, b, (one, other, v, v0) = made[no, 1, True], best[no, "centred", 4096, "wide"], shape(r.fmt, r.key, r.signers, 11, r.dev1, r.dev2, r.dev0)
        gain[no] = 1 - total(price(b)) / total(price(r._replace(passes=measured("centred")(r.fmt, r.dev1, r.dev2, r.dev0))))
        two.append(up(pad(r.fmt, r.key, r.signers, 11, r.dev1, r.dev2, r.dev0, rest(r.t, r.n, r.signers), rests(r.t, r.n), lambda f, load, wide, n: own_cap(f, load, 1, n)), 4) < r.b)
        print("   %d, %s | %d; %d; %d | %.2f | %.3f | %.4f | %.3f | %d | %d | %.3f | %s | %.2f; %.2f | %d; %d; %d, %+.1f%%" % (
            no, name(r), r.dev1, r.dev2, r.dev0, rest(r.t, r.n, r.signers), own_cap(r.fmt, one / (one + other), v / v0, rests(r.t, r.n)), m.b, m.level, m.chain, m.block,
            m.passes, few(price(m).prepared), *pool(m.chain, m.signers), b.dev1, b.dev2, b.dev0, -100 * gain[no]))
    check("B, level, chain and block are those of the crate on all 28 rows; control, B at the cap for two widths falls short on %d" % sum(two),
          all(made[no, 1, True] == r for no, r in rows.items()) and all(two))
    even = {no: 1 - total(price(r)) / total(price(best[no, "even", 4096, False])) for no, r in rows.items()}
    check("the search lowers no sum by over %.1f%%; control, rows 7, 11, 12, 13 and 23 lie %.0f to %.0f%% under the best rows with dev0 = dev2" %
          (100 * max(gain.values()), *(100 * f(even[no] for no in (7, 11, 12, 13, 23)) for f in (min, max))), max(gain.values()) < 0.005 and min(even[no] for no in (7, 11, 12, 13, 23)) > 0.03)

    wide = [[1 - f(price(best[no, "plain", 4096, "wide"])) / f(price(best[no, "plain", 4096, False])) for no in rows] for f in (total, lambda p: p.sent)]
    check("a search over 30 candidates in place of 8 lowers the sum of a plain row by %.1f%% at most, and moves its bytes sent by up to %.0f%%" % (100 * max(wide[0]), 100 * max(map(abs, wide[1]))), max(wide[0]) < 0.005)
    far = max(abs(r.passes - measured("centred")(r.fmt, r.dev1, r.dev2, r.dev0)) for r in rows.values())
    check("the means over nine keys lie within %.3f of the grid on three" % far, far < 0.005)

    print("2. Row | attempts; rounds | sent; received | plain: attempts; rounds | plain: sent; received | saved: sent; received; sum | cells both ways: sent; received; plain received"
          " | received, all proofs | plain: deviations; B; level; chain; block; pass")
    for no, r in rows.items():
        x = best[no, "plain", 4096, False]
        p, q, own = price(r), price(x), price(r, "own")
        print("   %d | %s; %.1f | %s | %s; %.1f | %s | %s; %s; %s | %s; %s | %s | %d; %d; %.4f; %.3f; %d; %d; %.3f" % (
            no, few(p.attempts), p.rounds, kb(p), few(q.attempts), q.rounds, kb(q), less(p.sent, q.sent), less(p.received, q.received),
            less(total(p), total(q)), kb(own), few(price(x, "own").received), few(price(r, verifiers=r.signers - 1).received), x.dev1, x.dev2, x.b, x.level, x.chain, x.block, x.passes))
    print("   from 17 signers to 18 and to 25 at 17 of 25 on 65, bytes sent fall by %.1f and %.1f, and both directions by %.1f and %.1f; a pool of 16,400 serves %.0f and %.0f signatures of 17 and 25" % (
        *(f(price(rows[12])) / f(price(rows[no])) for f in (lambda p: p.sent, total) for no in (13, 16)), *(16400 / price(rows[no]).prepared for no in (12, 16))))

    r = rows[12]
    print("   the margin of 0.33%% on the key adds %.1f%% to the bytes sent on row 12" % (100 * (sent(make(*r[:9], r.passes)) / sent(make(*r[:9], r.passes, room=1)) - 1)))
    print("   whole blocks lower the bytes sent by up to %.1f%% against the factor 1.58" % (100 * max(1 - sent(r) / sent(r._replace(block=0)) for r in rows.values())))

    print("3. At 17 of 25, 17 sign | 65 | 87 (1, 1) | 87 (1, 0.663)")
    line = lambda text, f: print("   %s | %s" % (text, " | ".join(f(no) for no in THREE)))
    line("centred row", lambda no: kb(price(rows[no])))
    line("dev0 = dev2", lambda no: kb(price(best[no, "even", 4096, False])))
    line("plain, least sum", lambda no: kb(price(best[no, "plain", 4096, False])))
    line("plain with 16,384 offsets", lambda no: kb(price(best[no, "plain", 16384, False])))
    line("bytes sent that the centred row saves against it", lambda no: less(sent(rows[no]), sent(best[no, "plain", 16384, False])))
    crate = {no: built()[F87, rows[no].key, 17, 25, 17, 11] for no in THREE[1:]}
    one_pass = lambda r: r._replace(block=round(expected(r.level)), passes=measured("plain")(r.fmt, r.dev1, r.dev2))
    line("the crate's plain rows, blocks of one pass", lambda no: kb(price(one_pass(crate[no]))) if no in crate else "")
    line("least sent: centred against plain", lambda no: "%s against %s" % tuple(few(sent(best[no, kind, 4096, True])) for kind in ("centred", "plain")))
    long = price(rows[12]._replace(block=round(price(rows[12]).attempts)))
    print("   row 12 with blocks of the mean attempts: %s kB sent in %.1f rounds" % (few(long.sent), long.rounds))

    print("4. Column 0 narrower by 1.5, 3 and 5%, at unrounded B and level: row | change of bytes sent | of the sum")
    for no in (12, 20, 26):
        base, *others = (price(made[no, x, False]) for x in narrower)
        print("   %d | %s | %s" % (no, *(", ".join("%+.1f%%" % (100 * (f(p) / f(base) - 1)) for p in others) for f in (lambda p: p.sent, total))))
    line("four times the offsets, centred: kB", lambda no: kb(price(best[no, "centred", 16384, False])))
    for kind in ("centred", "plain"):
        line("fall of bytes sent, %s" % kind, lambda no: less(sent(best[no, kind, 16384, False]), sent(rows[no] if kind == "centred" else best[no, kind, 4096, False])))
    print("%d of %d checks hold" % (sum(checks), len(checks)))
