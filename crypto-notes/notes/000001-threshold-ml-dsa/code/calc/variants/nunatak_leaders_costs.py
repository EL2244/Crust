"""Bytes of Nunatak with leaders in the form of Part A of proofs/nunatak-wider.md, counted message by message.

Run:  python3 nunatak_leaders_costs.py

Parts 1 and 2 price f + 1 of 2f + 1, parts 3, 4 and 7 the variants and the key generation of section A4, part 5 the direct form in which every
piece is a summand (ideas/test-opened/nunatak-wider.md), and part 6 the link of section A2. Other counts read part 1 and part 4 through _leaders_rows.py.
Lengths follow sections A1 to A4 and Tables 1 and 2 of the proof file. Widths come from the table of section A4, and no margin is computed here.
A list comes back whole, with the entries of its receiver, as Table 1 tests them; a second figure leaves these entries out, as the count
on the engine does (seed_leaders_costs.py). Duties are means over nonces and batches, and heads of messages are not counted.
Rough: the text cites the checks (a) to (c) with no lengths. The tree of the link takes d(d + 1) elements at depth d, as in section 3 of
proofs/seed-engine.md. We take blocks of at most 16 for (a), blocks of two for (b) and the last proof of (c), and three, three, four and one last
values for (a) to (d). Part 1 gives the share of the whole check. Salts and names take 64 bytes and MACs 32, as on the engine. Spare digits of key
generation (6 bytes each) are left out.
Schedule: one pool of nonces serves all batches, so each preparer that leads a nonce proves a link in each batch. Lines marked "one list" give
each batch one list of f leaders, which takes a pool for each list.
The pass rates are those of seed_leaders_costs.py, where c t0 is read as Gaussian and the count of hints as Poisson.
"""
import importlib
import re
import sys
from math import ceil, comb, erfc, exp, log2, pi, prod, sqrt
from pathlib import Path

import numpy as np
from scipy.stats import poisson

from _cores import column_shows

HERE, Q, BETA, SHORT, bad = Path(__file__).resolve().parent, 8380417, 196, False, []
sys.path.insert(0, str(HERE.parent / "moulin"))
HM = importlib.import_module("_majority_model")
for name, first, last in (("seed_leaders_costs.py", "def rates", "def price"), ("_plain_cores.py", "def odd", "JOINT ="), ("seed_engine_costs.py", "def tree", "def batch")):
    exec(first + (HERE / name).read_text().split(first)[1].split(last)[0])      # rates, odd, tree, blocks and values
Y, Z, E, SALT, MAC, KEY_TAG = 1280 // 8, 1536 // 8, 32, 64, 32, 256 * 11 * 23 // 8      # bytes of one bit at each place of y and of w; an element of K or F
ROWS = {2: (288, 18, 19, 15), 3: (216, 27, 19, 14), 4: (180, 27, 19, 14), 6: (144, 36, 20, 14), 8: (126, 36, 17, 14)}      # section A4
DIGITS = [(b, bp) for b in range(16, 22) for bp in range(13, 18)]
fold = lambda rows: (values(blocks(int(rows), most=16)) + 2) * E      # Shows of check (a), with two more for the mask of the last level
own_proof = lambda rows: (2 * ceil(log2(rows)) + 4) * E


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def amounts(p, size, first):
    """Attempts and openings of psi after the message; attempts, new nonces and batches ahead of it. A first signature starts with no nonce."""
    A, n = 1 / prod(p), 1 / p[2]
    if not first:
        return A, n, A, n, A / size
    signs = 1 - (1 - 1 / A) ** size
    spent = 1 if first == "all new" else p[0] * p[1] * (1 - p[2]) / (1 - 1 / A)      # share of the nonces that a batch with no signature spends
    return A, n, size / signs, size * (1 + (1 / signs - 1) * spent), 1 / signs


def after(T, A, n):
    """Steps 1 to 3 of section A3, sent and received by a signer."""
    return A * (4 * Z + E * (T - 1) + 23 * Z) + n * (23 * Y + E * (T - 1)), A * (4 * Z + E + 23 * Z) + n * (23 * Y + E)


def count(N, T, f, W, W2, b, bp, size=32, first=None, sums=9, wide=E, split=None, one_list=False):
    """m = 2f + 1 of N parties prepare and T sign. y signers are among the preparers, and out leaders of a nonce do not sign."""
    m, H, (i1, r1), (i2, r2) = 2 * f + 1, N - T, odd(W), odd(W2)
    A, n, made, new, runs = amounts(rates(f, W, W2, b, bp), size, first)
    gates = new * Y * (f * (b + 2) - (f > 1)) + made * Z * (f * (bp + 3) - (f > 1))      # at f = 1 each place but the lowest takes a carry
    tags = made * 3 * E + runs * KEY_TAG      # toward one signer: named nonce, xi' and w1 for each attempt, and sigma for each batch
    lead = new * Y * 25 + made * (Z * (50 + i2) + Y * i1)      # one leader of all nonces
    leaves = (new * 1280 * 23 + made * (1536 * (27 + i2 + r2) + 1280 * (3 + i1 + r1))) / runs
    claims = (new * 1280 * 4 + made * 1536 * 7) / runs      # products in the relations of a nonce and of an attempt
    depth = lambda share: ceil(log2(share * leaves + 44 * sums + comb(N - 1, f)))
    link = lambda share: (tree(depth(share))[0] + 1 + 2 * ceil(log2(depth(share))) + 6) * wide + 44 * sums / 8
    proof = lambda share: link(share) + own_proof(share * claims) if share > 0 else 0
    on, on_in = after(T, A, n)
    best, folds = None, fold(8 * gates / runs)
    for y, out in [split] if split else ((y / 50, out / 50) for y in (range(50 * T + 1) if N > m else [50 * T]) for out in range(50 * f + 1)):
        if f - out > y or out > m - y:
            continue
        shares = (f - out) / y if y else 0, out / (m - y) if m > y else 0      # of a signer and of another party that prepare
        ps, ph = (x * proof(1) if one_list else proof(x) for x in shares)
        bare = (f if one_list else y * (ps > 0) + (m - y) * (ph > 0)) * (sums * 23 / 8 + 3 * E + 4 * wide) + 4 * E      # points of e and of last values
        each = gates + T * tags + new * 3 * Y * (f + 1) / m + runs * (folds + bare + MAC * (3 * (m - 1) + T - y))
        signer = runs * SALT + y / T * (each + runs * ps) + (f - out) / T * lead + on + (3 + i1 + r1) * Y * (out + (f - out + 1) / T)
        helper = (m - y) / H * (runs * SALT + each + runs * ph) + out / H * lead if H else 0
        request = runs * SALT * (1 + m + T - y) + made * f + (made - new) * (SALT + 1 + 3 * Y)
        got = request + gates + new * 3 * Y + f * lead + tags + on_in + runs * (y * ps + (m - y) * ph + m * bare + folds + MAC * (y / T * 3 * (m - 1) + (1 - y / T) * (f + 1)))
        own = runs * SALT + (f - out) / T * lead + y / T * runs * (ps + bare)
        rough = runs * (folds + bare + (y * ps + (m - y) * ph) / m)
        row = dict(sent=max(signer, helper) / 1e3, got=got / 1e3, less=(got - own) / 1e3, A=A, n=n, split=(y, out), set=(W, W2, b, bp), rough=rough / 1e3,
                   links=[link(x) / 1e3 for x in (*shares, 1) if x > 0], runs=runs)
        best = row if best is None or row["sent"] < best["sent"] else best
    return best


def row(N, T, f, **kw):
    """The row of section A4 for this f. For another f, the cheapest of its five pairs of widths, with the cheapest digits."""
    if f in ROWS:
        return count(N, T, f, *ROWS[f], **kw)
    coarse = lambda x: count(2 * f + 1, 2 * f + 1, f, *x)["sent"]
    return min((count(N, T, f, *x, **kw) for x in sorted(((W, W2, b, bp) for W, W2, _, _ in ROWS.values() for b, bp in DIGITS), key=coarse)[:4]), key=lambda x: x["sent"])


def direct(W, W2, b, bp, listed, N=5, f=2, size=32):
    """Every piece is a summand, with a mask of its own. Holders form all bits alike, so no sum is entered and no link is needed.
    listed: each leader lists the carries of the pieces of its group, with a proof of its own, and all add the f + 1 results."""
    S, T, (i1, r1) = comb(N, f), f + 1, odd(W)
    A, n, made, new, runs = amounts(rates(S - 1, W, W2, b, bp), size, None)
    shows = lambda k: new * Y * column_shows([k] * (b + 3)) + made * Z * column_shows([k] * (bp + 4))
    gates, lead = (shows(f + 1), sum(shows(comb(N - i, f - i + 1)) for i in range(1, f + 1))) if listed else (shows(S), 0)
    proof, folds = own_proof(16 * lead / runs / N) if listed else 0, fold(8 * gates / runs)
    bare, tags, (on, on_in) = (4 + 3 * N * listed) * E, made * 3 * E + runs * KEY_TAG, after(T, A, n)
    each = gates + T * tags + runs * (SALT + folds + bare + proof + 3 * MAC * (N - 1))
    free, last = lead + new * 3 * Y * (f + 1), (3 + i1 + r1) * Y * S / T      # helpers may take all lists, and f places of the panel for g
    sent = each + max((free + T * (on + last)) / N, on + last + new * 3 * Y / T)
    got = runs * SALT * (1 + N) + (made - new) * (SALT + 1 + 3 * Y) + gates + new * 3 * Y + lead + tags + on_in + runs * (N * (proof + bare) + folds + 3 * MAC * (N - 1))
    return dict(sent=sent / 1e3, got=got / 1e3, A=A, set=(W, W2, b, bp))


def moulin(T, N, p=HM.STANDARD):
    """Packed Moulin with the standard key, as moulin/majority-costs.py counts it: kB sent and received for a later signature."""
    f = (T - 1) // 2
    run = HM.Run(T, N, f, N, 32)
    got = HM.packed_received(f, run.kappa, run.m, T, 32, True) if run.kappa > 1 else HM.plain_received(f, run.m, 32)
    return HM.later(run.sent[0], HM.six_rounds(f, T, 1), p) / 1e3, (got / (32 * p) + HM.six_rounds_received(f, T, 1) / p) / 1e3, run.kappa


print("1. f + 1 of 2f + 1, a later signature in batches of 32: attempts, new nonces | kB sent, received, received less own entries | leaders among helpers; kB of a link at a signer, at a helper and at a leader of all nonces; share of the check in the bytes sent")
table = {f: row(2 * f + 1, f + 1, f) for f in ROWS}
for f, x in table.items():
    print(f"   {f + 1} of {2 * f + 1} {x['set']}: {x['A']:.2f}, {x['n']:.2f} | {x['sent']:.1f}, {x['got']:,.0f}, {x['less']:,.0f} | {x['split'][1]:.1f}; " + ", ".join(f"{v:.1f}" for v in x["links"]) + f"; {100 * x['rough'] / x['sent']:.1f}%")
lists = {f: row(2 * f + 1, f + 1, f, one_list=True) for f in ROWS}
print("   one list, kB sent and received:", "; ".join(f"{x['sent']:.1f}, {x['got']:,.0f}" for x in lists.values()))
print("   with the cheapest digits:", [(x["set"][2:], round(float(x["sent"]), 1)) for x in (min((count(2 * f + 1, f + 1, f, W, W2, b, bp) for b, bp in DIGITS), key=lambda x: x["sent"]) for f, (W, W2, _, _) in ROWS.items())])
p = rates(2, *ROWS[2])
print("   rounds after the message at 3 of 5, one attempt and eight at once: %.1f, %.1f" % tuple((2 + 1 - (1 - p[0] * p[1]) ** k) / (1 - (1 - prod(p)) ** k) + 1 for k in (1, 8)))
print("2. A first signature, from no nonce, in batches of 16: chance that a batch signs | kB sent, received | sent if a failed batch leaves no nonce | sent under the split of part 1 | sent in batches of 8 and 32")
for f, x in table.items():
    one = lambda **kw: row(2 * f + 1, f + 1, f, **{"size": 16, "first": "again", **kw})
    print(f"   {f + 1} of {2 * f + 1}: {1 / one()['runs']:.2f} | {one()['sent']:,.0f}, {one()['got']:,.0f} | {one(first='all new')['sent']:,.0f} | {one(split=x['split'])['sent']:,.0f} | {one(size=8)['sent']:,.0f}, {one(size=32)['sent']:,.0f}")
print("3. T = 2f + 1 prepare and sign: kB sent, received, both | packed Moulin at T of 3f + 1: kB sent, received, both, slots | keys of a set run, kB sent in the mean and by the first holder")
lead = []
for f in range(2, 9):
    T, x, r = 2 * f + 1, row(2 * f + 1, 2 * f + 1, f), moulin(2 * f + 1, 3 * f + 1)
    z = row(T, T, f, one_list=True)
    lead.append((T, x["sent"] + x["got"] < r[0] + r[1], z["sent"] + z["less"] < r[0] + r[1], x["sent"] < r[0]))
    print(f"   {T} {x['set']}: {x['sent']:.0f}, {x['got']:,.0f}, {x['sent'] + x['got']:,.0f} | {r[0]:.0f}, {r[1]:.0f}, {r[0] + r[1]:,.0f}, {r[2]} | {comb(T, f) * f * 32 / T / 1e3:.1f}, {comb(T - 1, f) * f * 32 / 1e3:,.1f}")
print("   packed Moulin moves fewer bytes in both directions together from T =", min(T for T, a, _, _ in lead if not a), "(one list, less own entries:", str(min(T for T, _, a, _ in lead if not a)) + "), and sends fewer from T =", min(T for T, _, _, a in lead if not a))
print("4. Spare parties, f + 1 of 3f + 2, where sets of 2f + 1 preparers take turns: kB sent, received, less own entries | signers among the preparers, leaders that do not sign")
for f in (1, 2, 3, 4):
    x = row(3 * f + 2, f + 1, f)
    print(f"   {f + 1} of {3 * f + 2} {x['set']}: {x['sent']:.1f}, {x['got']:.0f}, {x['less']:.0f} | {x['split'][0]:.1f}, {x['split'][1]:.1f}")
print("5. Ten summands at 3 of 5, the cheapest of the five pairs of widths: attempts, kB sent, received")
for listed, name in ((False, "all parties show each carry"), (True, "two leaders list the carries of six and of three pieces")):
    x = min((direct(W, W2, b, bp, listed) for W, W2, _, _ in ROWS.values() for b, bp in DIGITS), key=lambda x: x["sent"])
    print(f"   {name} {x['set']}: {x['A']:.1f}, {x['sent']:.0f}, {x['got']:.0f}")
print("6. The link with twelve combinations in a field of 320 bits: log2 of the two terms, before and after | more bytes sent and received, in %")
more = lambda rows, **kw: "; ".join("%.1f, %.1f" % (100 * (y["sent"] / x["sent"] - 1), 100 * (y["got"] / x["got"] - 1)) for f, x in rows.items() for y in [row(2 * f + 1, f + 1, f, sums=12, wide=40, **kw)])
print("   %.0f, %.0f; %.0f, at most %.0f |" % (9 * log2(2 / Q), 67 - 256, 12 * log2(2 / Q), 67 - 320), more(table))
print("   one list |", more(lists, one_list=True))
print("7. Key generation beside seeds and pair keys: kB sent = products + fold + rho and t + salt, last values and five Echoes | received")
for f in ROWS:
    N, parts = 2 * f + 1, (4 * 2816 * 23 / 8, fold(4 * 2816), 32 + 23 * Z)
    small = SALT + 3 * E + 5 * MAC * (N - 1)
    print(f"   N = {N}: {(sum(parts) + small) / 1e3:.1f} = " + " + ".join(f"{v / 1e3:.1f}" for v in (*parts, small)) + f" | {(parts[0] + parts[1] + (N - 1) * (parts[2] + SALT + 3 * E + 5 * MAC)) / 1e3:.0f}")
print("8. Checks")
check("adders by columns need no more ANDs than the rows count", all(column_shows([f + 1] * (n + 1)) <= f * n - (f > 1) for f in range(1, 9) for n in range(16, 24)))
check("control: at f = 1 the ripple takes b + 2, so f(b + 2) - 1 is one short", all(column_shows([2] * (n + 1)) > n - 1 for n in range(16, 24)))
rng, p, plays = np.random.default_rng(1), rates(8, *ROWS[8]), 200000
new, tries, live = np.full(plays, 16), np.zeros(plays, int), np.arange(plays)
while len(live):      # a batch of 16 attempts in turn: an attempt that passes (T1) and (T2) spends its nonce
    spends = rng.random((len(live), 16)) < p[0] * p[1]
    signs = spends & (rng.random((len(live), 16)) < p[2])
    done = signs.any(1)
    tries[live] += np.where(done, signs.argmax(1) + 1, 16)
    live = live[~done]
    new[live] += spends[~done].sum(1)
near = lambda x, want: abs(x.mean() - want) < 3 * x.std() / sqrt(plays)
check(f"{plays:,} played first signatures at 9 of 17 take {tries.mean():.2f} +- {tries.std() / sqrt(plays):.2f} attempts and {new.mean():.3f} +- {new.std() / sqrt(plays):.3f} new nonces, as counted",
      near(tries, amounts(p, 16, "again")[0]) and near(new, amounts(p, 16, "again")[3]))
check("control: the count with new nonces in each batch misses these plays", not near(new, amounts(p, 16, "all new")[3]))
stored = (HERE.parent / "moulin" / "majority-costs.out").read_text().split("4. Packed Moulin")[1]
want = [int(re.search(x, stored)[1]) for x in (r"7 of 10: .*later (\d+) kB", r"17 of 25: .*later (\d+) kB", r"received for a later .* packed (\d+) kB")]
check(f"packed Moulin returns {want} of moulin/majority-costs.out", [round(x) for x in (moulin(7, 10)[0], *moulin(17, 25)[:2])] == want)
check("control: the pass rate of the lopsided key misses them", round(moulin(7, 10, HM.LOPSIDED)[0]) != want[0])
sys.exit(1 if bad else 0)
