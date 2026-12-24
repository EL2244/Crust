"""Helped Gyre's forms with no code: parties of Tables A to D take messages, and a lying coordinator plays the moves of Table E (proofs/gyre-helped.md, section 9).

Run: python3 gyre_variants_inputs.py   (about five minutes)
Real: lock keys at several levels with their test of form, dealings, extraction, kept and opened shows, entries of nonces, echoes, the hand-off, all rounds, all locks in their fields, marks, vouches and restarts.
Ideal: links, the key with its products and shares, the coin of the test of form (two rows of weights modulo q), bits and trits, the digit E, and the check of a batch on the points of honest helpers.
A lie on opened squares is a slot that is told as void: its fresh values are known, and the check finds the lie.
Honest runs at full size sign for OpenSSL's verifier. The plays of _gyre_variants_locks.py run at full size. Those of _gyre_variants_plays.py run in a ring of degree 8 with the same modulus and rounding,
where s1 has eight values and a lock gives eleven equations.
"""
import sys
from functools import partial as P

from _gyre_variants_locks import *

bad, count = [], {}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def honest(net, form, ring=FULL, batches=3, n=4, **more):
    """Batches for two sets and all levels, with a void slot, a restart and, with reuse, chains of entries. Each release must verify."""
    net.ring, free = ring, []
    K = Key(net, form, **more)
    c = K.com
    ok = User(net, c).accept(reports=[{x: K.holder(i).recs[K.kid][x] for x in SHAPE} for i in range(c["T"])])
    for i in range(batches):
        net.void, used = {(1, 0)} if i == 0 else (), [(g, z, d) for z in range(c["k"]) for g, d in enumerate([x for x in free if x[2] == z][:n])]
        b, level = Batch(K, n, used), c["levels"][i % len(c["levels"])]
        free = [x for x in free if x not in [d for _, _, d in used]]
        least = max(2 * c["h"] + c["k"] + level - 1, (c["M"] + c["h"]) // 2 + 1)
        got = b.hand(None, range(n // 2), level, range(least)) + b.hand(range(c["N"] - c["T"], c["N"]), range(n // 2, n), level, range(c["M"] - least, c["M"]))
        ok = ok and len(got) == n * c["k"] - (i == 0)
        for a in got:
            out = a.sign(b"message %d" % i)
            ok = ok and out is not False
            if form == "reuse" and a.psi is None and a.frees(vouches={j: x if "vouch" in x else K.holder(j).close(name=a.name) for j, x in a.last.items()}):
                free.append(a.mark)
            x = count.setdefault(form, [0, 0, 0, 0, 0])
            x[0], x[1], x[2], x[4] = x[0] + 1, x[1] + (out is not None), x[2] + bool(out), x[4] + (bool(out) and a.name[1:] in [y[:2] for y in used])
        count[form][3] += len(used)
        if form != "reuse":
            K.host = [x.restart() for x in K.host]
    return ok and {r for _, _, r in net.refused} <= {"test", "cap"}


KEY, OPEN, FALSE = "the key", "the masks of a refused attempt open", "a batch passes with l not xi modulo 8"
one = lambda r, t, *p: (r, r + ": " + t, list(p))
TABLE = [
    one("levels in range", KEY, P(levels, held=(1, 2), level=1)), one("has row", "a refused attempt shows its response", no_masks), one("form in name, form in kid", OPEN, unlike_rows),
    one("level in stream", "an honest lock key", P(honest_key, how="stream")), one("level in pad", "the same", P(honest_key, how="pad")), one("names apart", "the same", same_name), one("parts of all", OPEN, P(one_lie, how="parts")),
    one("powers from one", "five equations on s1", zeroth), one("power each key", KEY, P(levels, change=cancel)),
    one("trial", "a key with a false share is not failed in 16 attempts", tested), one("step five", "a true key is failed", P(tested, shift=0, fails=True)),
    one("opening each", KEY, P(levels, lie={("K", 2): [DELTA] * 2, ("K", 3): [-DELTA] * 3})), one("each level", KEY, P(levels, lie={("K", 3): [DELTA] * 3}, level=3)),
    one("each level", KEY + " at full size, from 117 locks", second_key),
    one("level degree", KEY, P(levels, lie={("K", 2, "more"): DELTA}, senders=range(5))), one("level slots", KEY, P(levels, lie={("K", 2): [0, DELTA]})),
    one("own form", OPEN, other_steps), one("restart ends batches", KEY, P(twice, how="restart")), one("no copy of marks", KEY, P(reuse, how="restart")), one("report form", "a user takes a key of other widths", report),
    one("later batches", "an honest entry does not run", alone), one("no donors, no marks, no close", KEY, early_close), one("no donors, no marks, no close, unsent", KEY, band_reuse), one("same key", KEY, foreign),
    *[one(r, KEY, P(reuse, how=x)) for r, x in (("donor free", "unfree"), ("donor slot", "slot"), ("donors distinct", "distinct"), ("mark moves", "moves"), ("donors in rid", "unlike"), ("new mark", "new"),
                                                ("failed batch ends", "failed"), ("weight per group", "weight"), ("kept handed", "kept"), ("unsent", "sent"), ("T vouch", "short"), ("distinct vouch", "repeat"),
                                                ("label from mark", "label"), ("all vouches", "few"), ("group in vouch", "group"), ("slot in vouch", "lane"))],
    one("one donor a slot", FALSE, P(reuse, how="two")), one("zero weights", FALSE, P(reuse, how="zero")), one("new R", "s2", no_R), one("a in degree test", OPEN, misfit),
    *[one(r, t + ", " + f, P(p, how=x)) for r, x, t in (("veil", "veil", OPEN), ("veil once", "veil once", OPEN), ("a each", "each", OPEN), ("a whole", "whole", "the honest seed is one of q values"), ("last round once", "last thrice", OPEN))
      for f, p in (("band", band_lie), ("one key", one_lie))],
    one("kept masks", "an honest run does not sign", stalls),
    one("level held", KEY, P(levels, level=1, senders=range(4))), one("size at level", KEY, P(levels, level=3, senders=range(5))), one("level in label", KEY, P(levels, unlike={3: 3, 4: 3, 5: 3})),
    one("unspent", KEY, P(twice, how="spent")), one("group in stream", KEY, P(streams, how="group")), one("output in stream", KEY, P(streams, how="output")), one("a under all", OPEN, P(one_lie, how="known")),
    one("range", "the masks open on a false w1", over_q), one("round 2 once", KEY + ", reuse", two_twice),
    one("round 4 once", OPEN + ", band", P(band_lie, how="four twice")), one("round 3 once", OPEN + ", one key", P(one_lie, how="three twice")),
    one("order, low from record, round 3 ends", KEY, skipped), one("half once, unsent", KEY, half_twice),
    one("offset formed", "a valid signature leaves on an attempt that the test on the true offset refuses", offsets),
    *[one(r, OPEN, P(band_lie, how=x)) for r, x in (("own seed", "centre"), ("band test", "test"), ("weights after masks", "early"), ("index in weights", "index"), ("all places", "J"), ("seed on last digest", "seed"))],
    one("test", OPEN + ", one key", P(one_lie, how="test")), one("test", OPEN + ", reuse", P(reuse_lie, how="test")), one("low test", OPEN, P(reuse_lie, how="low")), one("low from record", OPEN, P(reuse_lie, how="record"))]
IDLE = [(r, r, list(p)) for r, *p in (
    ("levels rise", P(levels, held=(3, 2), lie={("K", 2): [0, DELTA]}), P(levels, held=(3, 2), lie={("K", 3): [DELTA] * 3}, level=3), P(levels, held=(3, 2), level=3, senders=range(5)),
     P(levels, held=(2, 2), lie={("K", 2): [DELTA] * 2}), P(levels, held=(2, 2), lie={("K", 2, "more"): DELTA}, senders=range(5))),
    ("levels in name", P(levels, N=2, T=2, bad=(0, 6), other={7: dict(levels=(2,))}), P(levels, held=(2,), N=2, T=2, bad=(0, 6), other={7: dict(levels=(2, 3))})),
    ("form in name", unlike_rows), ("form in kid", unlike_rows), ("restart ends marks", P(reuse, how="restart")), ("range", lifted),
    *[(x + ", unsent", early_close, band_reuse) for x in ("no donors, no marks", "no donors, no close", "no marks, no close")],
    ("alpha once", P(band_lie, how="alpha once")), ("void ends", P(reuse, how="void")), ("cap", P(band_lie, how="cap")), ("refusal ends", P(band_lie, how="retry")),
    ("group listed", P(reuse, how="listed")), ("order, round 3 ends", skipped), ("order, low from record", skipped), ("half once", half_twice))]
B = dict(M=7, N=4, T=3, levels=(2, 3, 4), bad=(1, 7, 8))
HONEST = [P(honest, form=f, batches=3 + 3 * (f == "reuse"), **k) for f in ("short", "band", "one", "reuse") for k in (dict(M=3, k=1, bad=()), dict(M=8, h=2, levels=(2, 3), bad=(0, 5)), B)] + [P(honest, form="band", e=9, row=ROWS[1], bad=()), P(tested, shift=0)]

controls(check, TABLE, IDLE, HONEST, World)
for form, x in count.items():
    check("%s at full size: %d attempts, %d released, %d accepted by OpenSSL, %d entries of a nonce, %d signatures after one" % (form, *x), x[1] == x[2] > 0 and (form != "reuse" or x[4] > 0))
print("rows with a play: %d; idle rows: %d" % (len(TABLE), len(IDLE)))
sys.exit(bool(bad))
