"""Bytes and rounds of the stateless signer on fixed groups of seeds (proofs/stateless-seven.md, section 4).

Run:  python3 stateless_seven_costs.py   (about three minutes)

Each message of steps 1 to 6 is counted for each party. Means over the parties that answer are exact, over all outcomes of the schedule, shifts and silent sets.
The busiest party of a signature is the mean times a ratio from 3,000 drawn signatures. Coverings and adders are those that stateless_seven_inputs.py runs,
and the chances are those of stateless_seven_windows.py.
- Values of a session stay in memory, and a party takes an opening and forms its facts in the request of the next step. Lists of windows and places are left out.
- Windows spread evenly over the parties that answer. A spare nonce is made in a session of its own, beside the session for attempts.
- Beside silent parties each session first splits the entries among all knowers, and one more round asks each prover for the rest. In the case "kept" an open request
  outlives its session, so a prover is asked at once. A prover is the knower that has sent least, and its link runs beside step 2.
- At the release points of bits take four bits each, and the pairs asked for are the 2,560 kept ones behind m.
- What a member relays as the coordinator is left out.
Rough: no file fixes the bytes of proofs and links. A proof of step 3 has the size of stateless_costs.py, on four products for each AND. A link takes the tree of
proofs/seed-engine.md (section 3), a sumcheck of degree ten with eight partial products, and one last proof on all products.
"""
import contextlib
import io
import random
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import ceil, comb, log2, prod
from multiprocessing import Pool

import numpy as np

from _seven_lead import Lead, Scene
from _seven_values import KNOWERS, Adder, World, adder, story
from stateless_seven_windows import MASK, chances, tests

with contextlib.redirect_stdout(io.StringIO()):
    import stateless_costs as gyre

TAG, HASH, RUNS, bad = 32, 64, 3000, []
SIZES = 1280, 1536, 32, 32      # values of a nonce and of a commitment; bytes of an element of GF(2^256) and of the tag on a reply
PLANS = ((1, 2, 0), (1, 4, 1), (2, 8, 0))      # nonces, attempts on each, spare nonces


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


@lru_cache(maxsize=None)
def shape(kind, N, form):
    """Rounds, ANDs and top bits with no product, for one coefficient. A form (adder, b, b') adds all 21 pieces among seven, on indices of these lengths."""
    rounds = adder(kind, len(KNOWERS[N]), form).shape if type(form) is str else (Adder(form[1] + 3, form[1], 21, form[0]) if kind == "nonces" else Adder(form[2] + 4, form[2], 21, form[0])).shape
    return len(rounds), sum(int(p.sum()) for p, _ in rounds), sum(int((~p).sum()) for p, _ in rounds)


def link(N, wide, attempts):
    """Bytes of a prover's message on one nonce or on this many attempts: entered bits and flags, and all other parts."""
    trits = 2 * 1280 + (2 + wide) * 1536
    places, pool = (1536 * attempts, (3 * trits // 2 + 64) * attempts) if attempts else (1280, 0)
    leaves = 23 * places + 9 * 44 + comb(2 * (N // 3), N // 3) + (3 * 1280 + attempts * (1536 * (5 - wide) + 1280 * (5 if N == 7 else 4) + 2 * trits) if attempts else 0)
    depth = ceil(log2(leaves))
    products = places * ((7 if attempts else 4) + 13) + pool + depth + 9
    return (places * (10 if attempts else 8) + pool) / 8, 32 * (depth * (depth + 1) + 10 * ceil(log2(places)) + 8 + 2 * ceil(log2(products)) + 3) + 9 * (23 + 44) / 8


class Run:
    """One signature. up and down hold the bytes that each party sends and receives, and asked its replies."""

    def __init__(r, N, wide, form, point, kept, silent, shift, sizes=SIZES):
        r.N, r.f, r.wide, r.form, r.point, r.kept, r.tags, (r.nl, r.nk, r.field, r.seal) = N, N // 3, wide, form, point, kept, TAG * (N - 1), sizes
        r.live, r.shift, r.up, r.down, r.asked = [l for l in range(N) if l not in silent], shift, np.zeros(N), np.zeros(N), np.zeros(N)

    def knowers(r, nu): return [[l for l in r.live if m >> (l - r.shift(nu)) % r.N & 1] for m in KNOWERS[r.N] if type(r.form) is str]

    def each(r, up, down=0, replies=0, who=None):
        who = r.live if who is None else who
        r.up[who] += up + replies * r.seal
        r.down[who] += down
        r.asked[who] += replies

    def opening(r, size): r.each(size + r.tags, r.f * size + TAG * (len(r.live) - 1), 1)
    def fact(r): r.each(TAG + r.tags, TAG)

    def session(r, nonces, attempts):
        """Steps 1 to 5. Gives the rounds."""
        f, live, (places, entry, top) = r.f, len(r.live), (r.nk * attempts, 19 + 23, 4) if attempts else (r.nl, 20, 3)
        rounds, ands, plain = shape("attempts" if attempts else "nonces", r.N, r.form)
        entries, provers = places * entry / 8, set()
        for nu in nonces:
            for K in r.knowers(nu):
                r.each(0, entries)
                if len(K) > f:
                    r.each(0, TAG * len(K))
                    r.each(HASH + r.tags + entries / len(K), -entries / len(K) - TAG, who=K)
                    continue
                r.each(HASH + r.tags + (not r.kept) * entries / (f + 1), who=K)
                p, size = min(K, key=lambda l: r.up[l]), sum(link(r.N, r.wide, attempts))
                r.each((entries if r.kept else entries * f / (f + 1) + HASH + r.tags) + size + r.tags, -entries - size - TAG, 1, p)
                r.each(0, size + TAG)
                r.opening(9 * 23 / 8 + 4 * r.field)
                provers |= set() if r.kept else {p}
        r.each(0, 0, 1, list(provers))
        places *= len(nonces)
        r.each(places * (ands * (2 * f + 1) + plain * (f + 1)) / live / 8, places * (ands + plain) / 8, 1 + rounds)
        proof, ends = r.field * (2 * gyre.levels(4 * ands * places, (2 * f + 1) / live) + 3), 3 * r.field * live
        r.each(proof + ends + 2 * r.tags, (live - 1) * (proof + TAG) + 2 * f * (ends + TAG), 2)
        r.opening(places * top / 8)
        return 1 + bool(provers) + rounds + 2 + 1

    def nonces(r, new):
        for _ in new:
            r.fact()
        return r.session(new, 0)

    def low(r, attempts, failed):
        for a in range(attempts):
            r.opening(r.nk * 23 / 8)
        for a in range(failed):
            r.fact()

    def high(r, failed):
        r.opening(r.nl * 23 / 8)
        if failed:
            r.fact()

    def release(r, nu):
        groups = r.knowers(nu)
        for K in groups:
            r.each(r.nl * (3 + ceil(log2(len(MASK[r.N])))) / 8, who=K)
        short = sum(len(K) <= r.f for K in groups)
        r.each(short * r.nl * (3 + (5 if r.N == 7 else 4) + 4) * r.point / 8 if groups else r.nl * 23 / 8, 0, 1 + bool(short))
        return 1 + bool(short)


def played(N):
    """Bits that all parties of the toy send in calm for a nonce and two attempts, of which the second signs. Its proofs are ideal, so only their tags count.
    Entries count once, a bit of step 2 counts at the parties of its window, and cookies on passes stay in memory. Its windows do not turn, so its 2f + 1 provers are scaled to N."""
    w = World(0, N=N)
    msg = next(m for m in (b"m%d" % i for i in range(999)) if (lambda t: not t[0][3] and t[1][3] and t[1][5])(story(w, m, 1)[0][0][1]))
    L, tags = Lead(Scene(w, [msg])), lambda x: 8 * TAG * len(x)
    first, d = L.session(msg, [0]), L.session(msg, [(0, 0), (0, 1)])
    points = lambda got: sum(x["points"][0].size + 23 * x["points"][2].size + tags(x["tags"]) for x in got.values())
    bits = 0
    for s in (first, d):
        bits += sum(b.size + 23 * v.size for x in s.entries for b, v in x) + sum(8 * HASH + tags(y["tags"]) for by in s.said.values() for y in by.values())
        bits += sum(len(W) for x in s.windows for W in x) * len(s.items) * s.c.n + sum(tags(x["tags"]) for x in s.proofs.values()) * N // len(s.proofs) + sum(map(tags, s.ends.values()))
        bits += points(s.ask("unmask", facts=False, passed=lambda i: s.passed[i], **s.whole()))
    for part, item in (("low", (0, 0)), ("low", (0, 1)), ("high", (0, 1))):
        d.open(part, item)
        bits += points(d.sent)
    bits += sum(3 * u.size + ceil(log2(len(MASK[N]))) * m.size for x in d.release((0, 1)).values() for u, m in x.values())
    return bits + sum(8 * TAG + tags(x[1]) for by in L.sc.book[msg].values() for x in by.values())


def counted(N, form):
    r = Run(N, 0, form, 4, 0, (), lambda nu: 0, (16, 16, 0, 0))
    r.nonces([0]), r.session([0], 2), r.low(2, 1), r.high(False), r.release(0)
    return round(8 * r.up.sum())


def plan(state, made, width, spare):
    """A nonce is open (0), waits with a pass on psi (1) or has failed (2). Gives the state, the new nonces, whether attempts wait for them, and the listed nonces."""
    base = next((i for i, x in enumerate(state) if x != 2), len(state))
    want = len(state) + (0 if 1 in state else max(0, min(width - state.count(0), base + 4 - len(state))))
    new = range(made, made if 1 in state else max(made, want + spare))
    state = state + (0,) * (want - len(state))
    return state, new, want > made, [i for i, x in enumerate(state[:state.index(1) if 1 in state else None]) if x == 0]


def after(state, listed, outcome): return tuple(dict(zip(listed, outcome)).get(i, x) for i, x in enumerate(state))
def lead(state): return next((i for i, x in enumerate(state) if x != 2), len(state))


def drawn(r, rng, width, attempts, spare, low, high):
    state, made, rounds = (), 0, 0
    while state[lead(state):][:1] != (1,):
        state, new, waits, listed = plan(state, made, width, spare)
        extra, made = r.nonces(new) if new else 0, new.stop
        own, outcome = r.session(listed, attempts) + 1, []
        for nu in listed:
            first = next((a for a in range(attempts) if rng.random() < low), attempts)
            outcome.append(0 if first == attempts else 1 if rng.random() < high else 2)
            r.low(attempts, first)
            if outcome[-1]:
                r.high(outcome[-1] == 2)
        state, rounds = after(state, listed, outcome), rounds + (extra + own + any(outcome) if waits else max(extra, own + any(outcome)))
    rounds += r.release(lead(state))
    return r.up[r.live].mean() / 1e3, r.up.max() / 1e3, rounds


def exact(N, wide, form, point, kept, silent, width, attempts, spare, low, high):
    """Rounds, kB sent and received, and replies, in the mean. Over all silent sets one shift serves, since means add up over nonces."""
    @lru_cache(maxsize=None)
    def cost(step, *a):
        runs = [Run(N, wide, form, point, kept, S, lambda nu: 0) for S in combinations(range(N), N // 3 * silent)]
        return np.mean([(getattr(r, step)(*a) or 0, r.up[r.live].mean() / 1e3, r.down[r.live].mean() / 1e3, r.asked[r.live].mean()) for r in runs], 0)

    none = (1 - low)**attempts
    chance, opened = (none, (1 - none) * high, (1 - none) * (1 - high)), sum((1 - low)**a * (low if a < attempts else 1) * cost("low", attempts, a) for a in range(attempts + 1))
    total, mass = cost("release", 0).copy(), Counter({((), 0): 1.0})
    while sum(mass.values()) > 1e-12:
        mass, old = Counter(), mass
        for (state, made), weight in old.items():
            state, new, waits, listed = plan(state, made, width, spare)
            extra, own = cost("nonces", range(len(new))) if new else np.zeros(4), cost("session", range(len(listed)), attempts)
            for outcome in product(range(3), repeat=len(listed)):
                w, late, first = weight * prod(chance[x] for x in outcome), own[0] + 1 + any(outcome), lead(after(state, listed, outcome))
                step = extra + own + len(listed) * opened + sum(cost("high", x == 2) for x in outcome if x)
                total += w * np.r_[extra[0] + late if waits else max(extra[0], late), step[1:]]
                rest = after(state, listed, outcome)[first:]
                if rest[:1] != (1,):
                    mass[rest, new.stop - first] += w
    return total


def pieces(form, b, b2):
    """All 21 pieces as summands, in the first column. Holders of a seed share its index with no message, m' has 9 values, and dithers and masks open as one residue."""
    cells, cells2 = 10 * 2**(23 - b) + 21, 10 * 2**(23 - b2) + 21
    _, low, high = tests(max(cells2, 79 * 21 + 1), max(cells2, 64 * 21 + 16), 64 * 21, 79 * 21, cells, cells)
    return *exact(7, 0, (form, b, b2), 4, 0, 0, *PLANS[0], low, high)[1::-1], low, high, b, b2


def cell(job):
    """kB sent by a party that answers and by the busiest one, rounds, kB received, replies, the gap of the drawn means in standard errors, and the relative error of the ratio."""
    N, wide, form, point, kept, silent, schedule = job
    rng, (_, low, high) = random.Random(repr(job)), chances(N, wide)
    rounds, up, down, replies = exact(N, wide, form, point, kept, silent, *schedule, low, high)
    x = np.array([drawn(Run(N, wide, form, point, kept, rng.sample(range(N), N // 3 * silent), lru_cache(None)(lambda nu: rng.randrange(N))), rng, *schedule, low, high) for _ in range(RUNS)])
    ratio = x[:, 1].mean() / x[:, 0].mean()
    return up, up * ratio, rounds, down, replies, max(abs(x[:, i].mean() - y) / x[:, i].std() * RUNS**.5 for i, y in ((0, up), (2, rounds))), (x[:, 1] - ratio * x[:, 0]).std() / x[:, 1].mean() / RUNS**.5


if __name__ == "__main__":
    rows = [(N, wide) for N in (7, 10) for wide in (0, 1)]
    columns = [(0, 0, p) for p in PLANS] + [(0, 1, PLANS[1]), (1, 1, PLANS[1])]
    jobs = [(*row, form, 4, *column) for row in rows for form in ("tree", "ripple") for column in columns] + [(N, 0, "tree", 1, *columns[3]) for N in (7, 10)]
    for row in rows:
        chances(*row)
    with Pool(4) as pool:
        got = dict(zip(jobs, pool.map(cell, jobs, 1)))
    at = lambda row, form="tree": [got[(*row, form, 4, *c)] for c in columns]
    for N in (7, 10):
        toy = played(N)
        check("%d parties: the toy sends %d bits in calm on 16 values, as counted here with no proofs; control: the ripple counts %d" % (N, toy, counted(N, "ripple")), toy == counted(N, "tree") != counted(N, "ripple"))
        _, low, high = chances(N, 0)
        rounds = lambda J: (shape("nonces", N, "tree")[0] + 4 + (shape("attempts", N, "tree")[0] + 5) / (1 - (1 - low)**J) + 1) / high + 1
        check("%d parties: a formula gives the %.2f rounds of the first column; control: three attempts give %.2f" % (N, rounds(2), rounds(3)), abs(at((N, 0))[0][2] - rounds(2)) < 1e-6 < abs(at((N, 0))[0][2] - rounds(3)))
    check("ten parties each know four groups, so in calm the busiest sends the mean; control: seven do not", all(abs(x[1] / x[0] - 1) < 1e-9 for x in at((10, 0))[:3]) and at((7, 0))[1][1] > at((7, 0))[1][0] + 1)
    check("drawn means of bytes and rounds lie within 3.5 standard errors of the exact ones in all %d cells, and the ratios have errors under 0.3%%" % len(got), max(x[5] for x in got.values()) < 3.5 and max(x[6] for x in got.values()) < 0.003)
    print("parties; values | pass: low part; psi | 1 nonce, 2 attempts | 1; 4, one spare | 2; 8 each | the middle column beside f silent | the same, kept. Each cell: kB sent in the mean (by the busiest); rounds")
    for form in ("tree", "ripple"):
        for row in rows:
            print("%s, %d; %d | %.2f; %.2f |" % (form, row[0], (18, 27)[row[1]], *chances(*row)[1:]), " | ".join("%.0f (%.0f); %.0f" % x[:3] for x in at(row, form)))
    span = lambda values, form="%.2f": (form + " to " + form) % (min(values), max(values))
    for N in (7, 10):
        f, shown = N // 3, int(N == 10)      # the table shows means at seven and the busiest at ten
        both = [x for wide in (0, 1) for x in zip(at((N, wide)), at((N, wide), "ripple"), [gyre.signature(N, N - s * f, w) / 1e3 for s, w in ((0, 1), (0, 4), (0, 8), (1, 4))])]
        print("%d parties, four columns: busiest over mean %s in calm and %s beside f silent; ripple over tree %s in bytes and %s in rounds; received over sent %s in the mean; the Gyre circuit over the table %s in calm and %s beside f silent" % (
            N, span([t[1] / t[0] for t, _, _ in both[:3] + both[4:7]]), span([t[1] / t[0] for t, _, _ in both[3::4]]), span([r[shown] / t[shown] for t, r, _ in both]), span([r[2] / t[2] for t, r, _ in both]),
            span([t[3] / t[0] for t, _, _ in both], "%.1f"), span([g / t[shown] for t, _, g in both[:3] + both[4:7]], "%.1f"), span([g / t[shown] for t, _, g in both[3::4]], "%.1f")))
        for form in ("ripple", "tree"):
            depth, ands, _ = shape("attempts", N, form)
            print("  %s: a rounding of w takes %d ANDs a coefficient in %d rounds (a nonce %d in %d) and %.1f MB of stream for masks and zeros at all places; a verifier makes %.1e additions in GF(2^256), one for each end, AND in a prover's windows and seed that both hold" % (
                form, ands, depth, *shape("nonces", N, form)[1::-1], comb(N - 1, f) * ands * 1536 * (1 + 4 * f) / 8e6, 3 * ands * 1536 * (2 * f + 1) / N * ((N - 1) * comb(N - 2, f) + comb(N - 1, f))))
        print("  a link: %.1f + %.1f kB on a nonce, %.1f + %.1f kB on four attempts (bits and flags + proofs); points packed eight bits to a byte at the release give %.0f (%.0f) beside f silent; there a party gives %.0f replies (%.0f at 27 values)" % (
            *(x / 1e3 for a in (0, 4) for x in link(N, 0, a)), *got[(N, 0, "tree", 1, *columns[3])][:2], at((N, 0))[3][4], at((N, 1))[3][4]))
    for form in ("tree", "ripple"):
        print("all 21 pieces as summands, %s, first column: %.0f kB; %.0f rounds; pass %.2f; %.2f, at the lengths %d and %d, the cheapest from 17 to 23 and 15 to 17" % (form, *min(pieces(form, b, b2) for b in range(17, 24) for b2 in range(15, 18))))
    sys.exit(bool(bad))
