"""Pass rates, bits of the adder, proofs, bytes and rounds of the stateless signer for four parties (proofs/stateless-four.md, sections 5 and 6, Tables 1 and 2).

Run:  python3 four_schedule_costs.py   (under a minute)

Bytes are counted message by message on dealt keys, in the layout of specs/nunatak-stateless.md. The design takes that layout with its own plan for w, proofs by halving, tags of
26 bytes, three MACs on a fact beside the cookie, a MAC on each reply, and no reply from a party that owes nothing. Means and shares of rounds are exact sums over the chain of sessions.
Ideal: verdicts are independent, on uniform t, c and openings, all parties are honest, and the caps of 1,024 are left out.
The runs of the crate are read from ../../nunatak-stateless/runs, which its example costs.rs writes.
"""
import re
import sys
from math import log2
from pathlib import Path

from _four_schedule import *
from _hint_share import Q, share

BETA, G = 196, (Q - 1) // 16
ROWS = ((1, 0, 2), (1, 1, 4), (2, 0, 4), (2, 0, 8), (4, 0, 12))      # nonces, spare nonces, attempts on a nonce
RUNS, bad = Path(__file__).resolve().parent / "../../nunatak-stateless/runs", []


def check(name, holds, control):
    print(("ok   " if holds else "FAIL ") + name + ("; the control PASSED" if control else ""), flush=True)
    bad.extend([name] * (control or not holds))


def counted(low=592, up=576, down=572):
    """The chance that a coefficient with c t0 = e counts in (T2), for psi' uniform on the window of (T1) and w1 uniform."""
    spans = [(low + 16 * BETA + w1 - 8 * G, Q - low - 16 * BETA - 1 + w1 - 8 * G) for w1 in range(16)]      # the range of Y
    high, deep = lambda e: 16 * (G // 2 - e + 1) - up, lambda e: 16 * (-G // 2 - e) + down
    return lambda e: sum(np.clip(b + 1 - np.maximum(a, high(e)), 0, None) + np.clip(np.minimum(b, deep(e)) + 1 - a, 0, None) for a, b in spans) / (16 * (Q - 2 * low - 32 * BETA))


def rates(low=592, bound=55, ends=128 + 64):
    """(T1), (T2) after (T1) with its error, and (T3)."""
    return (1 - (2 * low + 32 * BETA) / Q) ** N2, *share(counted(low), bound), (1 - (ends + 16 * BETA) / Q) ** N1


print("1. Pass rates")
t1, t2, error, t3 = rates()
p = t1 * t2
print("(T1) %.4f, (T2) after it %.4f +- %.5f, both %.4f; (T3) %.4f; all three %.4f" % (t1, t2, error, p, t3, p * t3))
points, direct = (-200704, -5000, -197, 0, 198, 5000, 200704), 0
for w1 in range(16):
    Y = np.arange(592 + 16 * BETA, Q - 592 - 16 * BETA) + w1 - 8 * G
    above, below = (Y + 576) // 16, -((572 - Y) // 16)
    direct += np.array([((above + e > G // 2) | (below + e <= -G // 2)).mean() / 16 for e in points])
check("the chance of a count in (T2) equals a direct count at seven values of c t0; control: offsets that are 16 lower",
      *[np.allclose(f(np.array(points)), direct, rtol=1e-12, atol=0) for f in (counted(), counted(592, 560, 556))])
other, pooled = rates(512, 53, 0), 0
for keys in ("dealt", "generated"):
    w, h, F, S, tried, first = np.array([re.findall(r"\d+", x)[1:] for x in (RUNS / "rates.txt").read_text().splitlines() if re.match(keys + r" \d", x)], int).sum(0)
    seen = lambda part, of: (part / of, (part / of * (1 - part / of) / of) ** .5)
    runs = seen(h + F + S, w + h + F + S), seen(F + S, h + F + S), seen(S, F + S), seen(F + S, w + h + F + S), seen(first, tried), seen(tried - first, w + h + F + S - tried)
    print("the crate in the clear, %d signatures on %s keys: (T1) %.4f +- %.4f, (T2) after it %.4f +- %.4f, (T3) %.4f +- %.4f; (T1) and (T2) %.4f +- %.4f, on first attempts %.4f +- %.4f, on later ones %.4f +- %.4f"
          % (S, keys, *np.ravel(runs)))
    fits = lambda count: [abs(x - r) < 3 * e for x, (r, e) in zip(count, runs)]
    pooled = pooled + np.array([first, tried, tried - first, w + h + F + S - tried])
    check("  each lies within three errors of the count; control: margins of 512 in (T1), 53 places in (T2), no margins in (T3)", all(fits((t1, t2, t3, p, p, p))), any(fits((other[0], other[1], other[3]))))
print("on both kinds of keys together, first attempts pass with %.4f +- %.4f and later ones with %.4f +- %.4f" % (*seen(*pooled[:2]), *seen(*pooled[2:])))
print("the mean of the bound on pairs is %.1f; 1,024 nonces fail with 2^%.0f, and 1,024 attempts with 2^%.0f" % ((1 / t3 + 3) * (1 / p + 15), 1024 * log2(1 - t3), 1024 * log2(1 - p)))

print("2. The adder, for one coefficient")
serial = lambda b, top, digits: (b, top, digits, ((0, 1),) + tuple((len(digits) + i, i + 2) for i in range(len(digits) - 2)))
by_round = lambda plan: [[counts(plan)[k, r] for r in range(9) if counts(plan)[k, r]] for k in ("dealt", "opened")]
TABLE_5 = [[[41, 1, 1, 1, 1, 1, 2], [2, 2, 2, 2, 2, 1, 3]], [[40, 1, 1, 1, 1, 3], [2, 2, 2, 2, 1, 4]], [[41, 5, 5, 2], [8, 4, 1, 3]], [[40, 5, 5, 3], [4, 4, 1, 4]]]
check("the four plans of the specification give its Table 5; control: the design's plan for w", [by_round(x) for x in (serial(*NONCE[:3]), serial(*GROUPS[:3]), NONCE, GROUPS)] == TABLE_5, by_round(PAIRS) == TABLE_5[3])
rng = np.random.default_rng(1)
for name, plan in (("nonce", NONCE), ("w, the design's plan", PAIRS), ("w, the specification's plan", GROUPS)):
    c, (b, top, digits, _) = counts(plan), plan
    A, B, r = rng.integers(0, 2 ** (b + top), (3, 20000))
    for low, u in zip(np.cumsum((0,) + digits), digits):      # on the second half, three digits in four pass a carry on
        turn = (np.arange(len(r)) >= 10000) & (rng.random(len(r)) < .75)
        r = np.where(turn, r & ~(2 ** u - 1 << low) | ~(A + B) & 2 ** u - 1 << low, r)
    true = lambda flip=None: np.array_equal(adder(plan, A, B, r, rng, flip)[0], (A + B + r) % 2 ** (b + top) >> b)
    print("%s: %d dealt, %d openings and %d masks, %d bits; by rounds %s and %s; the form with batches takes %d" % (name, c["dealt"], c["opened"], top, c["dealt"] + 2 * (c["opened"] + top), *by_round(plan),
          4 * b - 6 + 3 * top + (2 * top if top == 4 else 0)))      # proofs/nunatak.md, section 2.3, with the masks on w1 that both signers show
    check("  the halves give the rounding on 20,000 coefficients; control: each dealt bit flipped in turn", true(), any(true(k) for k in range(1, c["dealt"] + 1)))

print("3. Proofs: bytes of levels and coins")
size = lambda proof, plan, values: [sum(proof(values // 16 * n)) for n in (2 * counts(plan)["dealt"], counts(plan)["products"])]
check("five levels take 2,784 bytes on one nonce, and 3,360 and 3,296 on two attempts, as in section 8 of the specification; control: halving",
      *[size(f, NONCE, N1) + size(f, GROUPS, 2 * N2) == [x + 224 for x in (2784, 2784, 3360, 3296)] for f in (five_levels, halving)])
for name, plan, values in (("one nonce", NONCE, N1), ("four nonces", NONCE, 4 * N1), ("two attempts", PAIRS, 2 * N2), ("16 attempts", PAIRS, 16 * N2), ("48 attempts", PAIRS, 48 * N2)):
    print("%s: by halving %d for D and %d for an evaluator, in %d halvings; on five levels %d and %d" % (name, *size(halving, plan, values), (values // 8 * counts(plan)["dealt"] - 1).bit_length(),
          *size(five_levels, GROUPS if plan is PAIRS else plan, values)))

print("4. The count against runs of the crate and against cases by hand")
lines = [x.split(": ")[1].split("; ") for x in (RUNS / "schedules.txt").read_text().splitlines() if re.match(r"\d+ \d+: ", x)]
ran = np.array([[y.split() for y in x[1:]] for x in lines], int)
again = lambda F: np.array([[play(F, in_turn, row, lambda nu, a, v=x[0].split(): v[nu][a])[:4] for row in ROWS] for x in lines])
check("on the verdicts of %d messages, rounds and bytes of D, E1 and E2 equal those of the run in all five schedules; control: tags of 26 bytes" % len(lines),
      np.array_equal(again(SPEC), ran), (again(dict(SPEC, tag=26)) == ran).all(2).any())

by_hand = (      # row, verdicts, rounds with no wait and with each wait: 7 for nonces, 1 for a deal, 8 up to step 7, 1 for each of steps 8 and 9
    (0, "S", 7 + 8 + 2, 7 + 8 + 2, 7 + 8 + 2),
    (0, "wwS", 15 + 1 + 8 + 2, 15 + 1 + 1 + 8 + 2, 15 + 1 + 1 + 8 + 2),
    (0, "F S", 15 + 1 + 7 + 8 + 2, 15 + 1 + 7 + 8 + 2, 15 + 2 + 7 + 8 + 2),
    (1, "F S", 15 + 1 + 1 + 8 + 2, 15 + 2 + 1 + 8 + 2, 15 + 2 + 1 + 8 + 2),
    (2, "wwwwS S", 15 + 1 + 1 + 8 + 2, 15 + 1 + 1 + 8 + 2, 15 + 1 + 1 + 8 + 2),
    (2, "wwwwwwwwF S", 15 + 1 + 1 + 8 + 1 + 8 + 2, 15 + 1 + 1 + 8 + 1 + 1 + 8 + 2, 15 + 1 + 1 + 8 + 1 + 1 + 8 + 2))
laid = lambda F, lead, row, v, **rule: play(F, lead, ROWS[row], lambda nu, a: v.split()[nu][a], **rule)
check("the design's coordinator takes the rounds of six cases laid out by hand, with no wait and with both waits; control: the coordinator of the specification",
      *[all(laid(DESIGN, lead, row, v, wait=wait)[0] == x for row, v, *xs in by_hand for wait, x in zip(("", "attempts", "all"), xs)) for lead in (ahead, in_turn)])
# One nonce and two attempts, of which the first signs: replies, messages, bits, proof, what steps 3 to 5 add, and then the report on g or steps 6 to 9.
D = (6 * 105 + 8 * 36 + 53 * 160 + 1984 + 2 * (32 + 128)) + (6 * 105 + 8 * 36 + 51 * 384 + 2080 + 2 * (32 + 17 * 26 + 128))
E = (6 * 105 + 7 * 36 + 19 * 160 + 1984 + 64 + 128 + 32 + 485 + 128) + (6 * 105 + 7 * 36 + 18 * 384 + 2080 + 64 + 128 + 32)
hand = [D, E + 2 * 105 + 36 + (1 + 4416 + 26 + 3680 + 26) + 4 + 3309, E + 2 * 105 + 2 * 36 + 2 * (4416 + 26) + (1 + 4 + 3680 + 26 + 480 + 1280)]
check("the design's bytes on a first attempt that signs are %d, %d and %d, as summed by hand; control: the sizes of the specification" % tuple(hand),
      *[list(laid(F, ahead, 0, "S")[1:4]) == hand for F in (DESIGN, SPEC)])

chance = dict(w=1 - t1, h=t1 * (1 - t2), F=p * (1 - t3), S=p * t3)
name = lambda row: "%d; %d%s" % (row[0], row[2], ", one spare" * row[1])


def table(title, F, lead, rows=ROWS, **rule):
    print(title)
    for row in rows:
        m, done = chain(F, lead, row, chance, **rule)
        print("  %-15s D %.2f, E1 %.2f, E2 %.2f kB; mean of three %.2f, of four %.2f; rounds %.2f, at 95%% %d; done in %d rounds %.3f; attempts %.2f, nonces %.2f"
              % (name(row), *m[1:4] / 1e3, m[1:4].sum() / 3e3, m[1:4].sum() / 4e3, m[0], np.searchsorted(done.cumsum(), .95), done.nonzero()[0][0], done[done > 0][0], *m[4:]))
        assert abs(done.sum() - 1) < 1e-12


print("5. One signature")
table("the design, where a later deal starts on one evaluator's report", DESIGN, ahead)
table("the design, where each later deal waits for both reports", DESIGN, ahead, wait="all")
table("the design, where only deals for attempts wait", DESIGN, ahead, wait="attempts")
table("a spare nonce rounded beside each session for attempts, so that parties hold two sessions", DESIGN, ahead, ROWS[1:2], beside=True)
table("the same, where deals for attempts wait", DESIGN, ahead, ROWS[1:2], beside=True, wait="attempts")
table("the specification", SPEC, in_turn)
print("the runs of part 4, with standard errors")
for row, x in zip(ROWS, ran.transpose(1, 0, 2)):
    x = np.c_[x[:, 1:] / 1e3, x[:, 1:].sum(1) / 4e3, x[:, 0]]
    print("  %-15s D %.1f +- %.1f, E1 %.1f +- %.1f, E2 %.1f +- %.1f kB; mean of four %.1f +- %.1f; rounds %.1f +- %.1f" % (name(row), *np.ravel([x.mean(0), x.std(0, ddof=1) / len(x) ** .5], "F")))
first = chain(DESIGN, ahead, ROWS[0], chance)[0], chain(SPEC, in_turn, ROWS[0], chance)[0]
named = lambda F, lead: "; ".join("%.1f, %.1f, %.1f" % tuple((chain(dict(F, link=100), lead, row, chance)[0] - chain(F, lead, row, chance)[0])[1:4] / 1e3) for row in ROWS)
print("a name of 64 bytes on each message, under pair keys from key generation, adds kB to D, E1 and E2: %s in the design, and %s in the specification" % (named(DESIGN, ahead), named(SPEC, in_turn)))
print("all four triples at once, on a cache of three sessions, first row: a party sends up to %.0f kB in the design and %.0f in the specification" % tuple(x[1:4].sum() / 1e3 for x in first))
print("from the design to the specification, one change after another: kB of D, mean of four and rounds, in the first and the third row")
F, lead = DESIGN, ahead
for what, change in (("the design", {}), ("plan for w", dict(plan=GROUPS)), ("five levels", dict(proof=five_levels)), ("tags, MACs and replies", SPEC), ("its coordinator", None)):
    F, lead = (F, in_turn) if change is None else (dict(F, **change), lead)
    print("  %-24s" % what + "; ".join("%.1f, %.1f, %.1f" % (m[1] / 1e3, m[1:4].sum() / 4e3, m[0]) for m in (chain(F, lead, ROWS[k], chance)[0] for k in (0, 2))))

print("6. The sums against plays on drawn verdicts, 10,000 for each row")


def played(row, **rule):
    draw = lambda nu, a: seen.setdefault((nu, a), "whFS"[np.searchsorted(edges, rng.random())])
    edges, out = np.cumsum(list(chance.values()))[:3], []
    for _ in range(10000):
        seen = {}
        out.append(play(DESIGN, ahead, row, draw, **rule))
    return np.mean(out, 0), np.std(out, 0) / 100


for wait in ("", "all"):
    plays = [played(row, wait=wait) for row in ROWS]
    fits = lambda **rule: [(abs(chain(DESIGN, ahead, row, chance, **rule)[0] - m) < 4 * e).all() for row, (m, e) in zip(ROWS, plays)]
    check("the design%s: rounds %s lie within four errors of the sums, and so do bytes; control: a spare nonce beside" % (" with the wait" * bool(wait), ", ".join("%.1f" % m[0] for m, _ in plays)),
          all(fits(wait=wait)), fits(wait=wait, beside=True)[1])
sys.exit(bool(bad))
