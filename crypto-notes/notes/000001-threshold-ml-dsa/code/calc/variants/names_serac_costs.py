"""Prices of Serac with names for cheaters among N = 3f + 1 holders (proofs/serac-robust.md), on the counts of moulin_cores_costs.py.

Run:  python3 names_serac_costs.py              (under a minute)
An entry gives kB sent by the busiest party / kB received by a signer for a later signature, at a mean number of rounds after the message.
Sets S have 2f + 1 signers (the second kind), M = N - s parties prepare on M - 2f slots, and the seeds are those of all N holders. Work is an estimate.
"""
import contextlib
import io
import random
import sys
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, exp, factorial, log2, sqrt
from pathlib import Path

from scipy.special import ndtr

import _cores as CO
from _local_cores import hints

HERE, Q, bad = Path(__file__).resolve().parent, CO.Q, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().split(mark)[0], space)
    return space


MC = part("moulin_cores_costs.py", 'print("1. Controls")')
PK, SE = MC["PK"], MC["PK"]["SE"]
nonce, batch, busiest, KIT, SD2, LEVEL = (MC[x] for x in ("nonce", "batch", "busiest", "KIT", "SD2", "LEVEL"))
SIG, SUMMARY, MASKS, LABEL, AES = 4627, 300, 8, SE["LABEL"] * CO.AES, CO.AES      # bytes of a claim and of a short summary; masks for commitments; a label in bits of stream


@lru_cache(None)
def dims(N, f, T, k):
    """Mean number of values that a seed gives for one element of a word among T senders on k slots."""
    return sum(comb(T - 1, u) * comb(N - T, f - u) * max(T - k - u, 0) for u in range(f + 1)) / comb(N - 1, f)


class Group(SE["Cores"]):
    """M of N holders prepare on k slots, and fold if M <= 3f."""
    total = PK["floored"]

    def __init__(s, N, M, f, most=None):
        super().__init__(M, f, 2 * f + 1)
        k = min(M - 2 * f, f + 1)
        l = 256 if N + (most or k) > 32 else 260
        s.N, s.more, s.l, s.w8, s.cover = N, comb(N - 1, f) / comb(M - 1, f), l, 8 if l == 256 else 5, 0
        if k > 1:
            s.win, s.show, s.d, s.cover = M, 1 / k, M - 1, PK["family"](M, f, k)[3] / k
        s.opt, s.slots, s.wide = dict(l=l, lr=l, flat=M > 3 * f), k, k - 1      # wide: further slots that hold a blind
        s.keys, s.bare = s.keys * s.more, comb(N - 2, f)      # a value known to another party lies on the seeds of the sets that miss both
        s.known = ((M - 1) * s.bare + s.keys) / M      # the mean over dealers, since an owner reads all seeds that it holds

    def matrices(s):      # a matrix for six cheaters also serves beside five
        return super().matrices() + [m for m in CO.MATRICES if s.f == 5 and m["f"] == 6 and m["dealers"] <= s.M]

    def _masks(s, n): return super()._masks(n) + n * s.cover

    def batch(s, rows, leaves, ring=0, key_tags=0):
        x = super().batch(rows, leaves, ring, key_tags)
        wide = 8 * s.wide * s.M * s.keys * (s.l / 8 + s.l / 2 * bool(ring))
        s.link = s.last["masks"] * ((s.M - 1) * s.bare + s.keys) / ((s.M - 1) * comb(s.M - 2, s.f) + comb(s.M - 1, s.f))      # masks of the links of all M dealers
        rest = (s.more - 1) * (s.last["stream"] - s.last["masks"] + s.last["labels"] * AES)
        return dict(x, stream=x["stream"] + rest + s.link - s.last["masks"] + wide, verdict=s.last["parts"]["verdict"] / (s.M - 1), blinds=s.more * s.last["blinds"] + wide)


robust = lambda N, s, f: Group(N, N - s, f, f + 1)      # the key lies in f + 1 slots, which fixes the field of points


def tally(n, size, listed=True): return 96 + size, 64 + listed * (n - 1) * (32 + size)      # commitment, salt and value sent; root and list received


def points(e, top="binary"): return 64 * 17 * e.w8 / 8 + 64 + e.l / 8 + (0 if top == "binary" else 32)      # bytes of one signer's points of (A3)


def once(e, r, k, top, size):
    """Bytes sent and received and bits of stream at a signer: the audit of an attempt, and the dispute on responses."""
    T, N, f, out = e.T, e.N, e.f, (e.N - 1 - e.f) / (e.N - 1)      # out: the chance that a seed of this party is held by a given other one
    listed, masks = 3680 + 32 + 64 * ceil(log2(size * MASKS)), (1 + (T - 1) * out) * 1280 * 40 * e.keys
    pairs = 256 * e.keys * (comb(T - 1, 2) * out * (N - 2 - f) / (N - 2) + (T - 1) * out)
    share = 160 * (17 - ((k & -k).bit_length() - 1))      # a share is a multiple of the power of 2 in k
    up = tally(T, 32)[0] + 32 * T + share + (23 - r) * 192 + listed + points(e, top) + (768 if top == "binary" else 0)
    lists, dither = (1 + (T - 1) * out) * LABEL * e.keys, (top == "binary") * (f + 1) * out * 6144 * e.keys      # a label for each list; dither bits are rebuilt from the seeds
    audit = (up, tally(T, 32)[1] + 64, masks + pairs + lists + dither + 256 * e.keys * (T * out + dims(N, f, T, 1)) + 4 * LABEL * e.keys)
    dispute = (listed + 32 * (T - 1) + SIG + 32 * T, 64 + (T - 1) * (SIG + SUMMARY), masks + pairs + lists + (T - 1) * (1 - out) * (256 + LABEL) * e.keys + 2 * LABEL * e.keys)
    return audit, dispute


whole = lambda e, n: ceil(n / e.slots) * e.slots


def rows(e, names=True, rho=1 / 64, size=128, kits=256, tops=("binary", "ring"), fill=None, only=None, join=4, fixed=None, first=False):
    """fill: the price of a whole batch of attempts with new cores ('c'), nonces ('n') and a pool ('k'). first: the nonces come in one batch of whole rows of slots. Each row holds the fast form, and the slow one under 'slow'."""
    T, f, M, N, out = e.T, e.f, e.M, e.N, []
    h, nonces, dT = T - f, ceil(size / 4 / e.slots) * e.slots, dims(N, f, T, 1)
    for top in tops:
        ew = e.l / 2 if top == "ring" else e.l / 8
        for b in (18, 19):
            m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, top), 1, 1536)])[0] * (1 + CO.cut(m["weight"], b) * 1536 / Q))
            for r, r2 in ((11, 9), (11, 10), (10, 10), (10, 9)):
                for pre, low, masks in e.digits(r2):
                    core, att = e.core(b, m, top, pre), e.attempt(r, r2, top, low, masks)
                    joint = comb(N, f) * 255 / 12 / 256 if top == "ring" else 0
                    spread, lost, edge = sqrt(T * 1200 ** 2 / h + CO.noise(T, r, r2) ** 2 + joint), core["cut"] + 16, 196
                    window, hint = (1 - (32 * edge + lost) / Q) ** 1536, hints(round(spread, -2), round(edge + lost / 32, -1))[0]
                    for k in (320, 384, 480):
                        step = k * Q / 2 ** 17
                        sigma, B, circle = sqrt(step ** 2 * (9 + T * SD2 / h) + T * 32 * 1183 ** 2 / h), 843 / (3 * step), 2 ** 17 / (9 * step)
                        test, fit = exp(-LEVEL * B) * (1 - exp(-circle / 64)) * 64 / circle, (1 - 2 * ndtr(-(2 ** 19 - 196) / sigma)) ** 1280 * hint
                        for stages in (1, 2, 3):
                            for ahead in (1, 0):
                                form = (top, b, r, r2, pre, k, stages, ahead)
                                if only and (stages, ahead) != only or fixed and form != fixed:
                                    continue
                                x, a = window ** (1 / stages), 1 / (0.985 * window * test * fit)
                                opened, void = 0.985 * sum(x ** i for i in range(stages)), T * 1536 / Q
                                cores, last, calls, tries = a * opened / stages, a * 0.985 * x ** (stages - 1), 1 / (test * fit), (a + ahead) / (1 - void)
                                used, audits = tries, names * (a + ahead) * rho / (1 - rho)
                                tries += audits / (1 - void)
                                made, fresh, nb, kb, kn = cores + tries * void + audits, calls + audits + names * tries * void, nonces, kits, last
                                idle = size * (a * (1 - opened / stages) + ahead) / (a + ahead)      # unopened cores of a batch whose attempts have all been started
                                if fill is not None:
                                    kb = kits if first else whole(e, kits)      # nonces and a full pool fill whole rows of slots
                                    made, fresh, kn, tries = size * ("c" in fill), whole(e, size) * ("n" in fill), kb * ("k" in fill), size
                                    used = cores = last = calls = audits = a = void = 0
                                    nb = whole(e, size) / (1 if first else ceil(whole(e, size) / nonces))      # a whole number of batches of nonces
                                per, no = tries / size, nonce(e, 17)
                                no["stream"] += ((e.w8 == 8) - (e.show < 0.15)) * (4 * 0.35 + 2.2 * 0.71) * 1e-9 * e.keys * AES      # the field of points fixes eight or five coordinates for a ring value, where nonce() goes by the slots
                                fx = e.batch(1536 * (core["rows"] * made + att["rows"] * tries) / per, 1536 * core["leaves"] * made / per, (top == "ring") * 1536 * (3 * made + tries) / per)
                                stock, pool = batch(e, 1280 * no["rows"] * nb, 17, 1280 * (6 * nb + 1)), batch(e, KIT["gates"] * kb, 41, 41 * kb)
                                keys, three = (f + 1) * (33 + 37 + 33 + (130 if top == "ring" else 33)), ew + 32 + 37
                                wide = 8 * ew * e.wide * e.keys      # the blind of W is held in all slots
                                fast, slow, both = [calls * (keys + 3680), calls * 200, calls * (2 * keys * 8 * e.keys + (f + 1) * wide)], [0, 0, 0], [0, 0, 0]
                                audit = dispute = tested = (0, 0, 0)
                                if names:
                                    for y, rings in ((fx, 1 + (top == "ring") + (made > 0)), (stock, 2), (pool, 2)):      # tallies for Join and the check, with a label for words in each ring, the lock, and the coordinator's bytes
                                        v = y["verdict"]
                                        y["sent"] += tally(M, 32)[0] + tally(M, v)[0] + 96 - 32 * (M - 1) - v * (M - 1)
                                        y["down"] += tally(M, 32)[1] + tally(M, v)[1] + 96 * (M - 1) + 32 - 32 - v
                                        y["stream"] += (8 * (32 + v) * dims(N, f, M, 1) + (1 + rings) * LABEL) * e.keys - y["blinds"] * (1 - 1 / M)
                                    er = e.l * 17 / 8      # the values u open in a run of their own, under words and with a tally of their own
                                    fold = 0 if M > 3 * f else (SE["values"](SE["blocks"](1280)) + e.slots) * er
                                    stock["sent"] += tally(M, er)[0] + fold; stock["down"] += tally(M, er)[1] + fold
                                    stock["stream"] += e.keys * (8 * (nb * 544 / e.slots * dims(N, f, M, e.slots) + (er + fold) * (1 + dims(N, f, M, 1)) + er * (e.slots - 1)) + (3 + 5 * bool(fold)) * LABEL)
                                    audit, dispute = once(e, r, k, top, size)
                                    add = lambda to, n, y: [to.__setitem__(i, to[i] + n * y[i]) for i in range(3)]
                                    check3 = lambda listed, n=three, rings=3: (*tally(T, n, listed), (8 * 1.3 * n * (1 + dT) + (1 + rings) * LABEL) * e.keys + wide)      # one label for blinds
                                    refused, miss, tested = a - calls, calls * test * (1 - fit), check3(True)      # tested: the tally of the slow form
                                    add(both, tries, (32, 32 * (T - 1), 256 * (1 + (T - 1) * (N - 1 - f) / (N - 1)) * e.keys))      # hashes of tokens; keys for noise and pads
                                    add(both, used, (32, 32 * (T - 1), 0))
                                    add(both, per, (64, 64 * (T - 1), (MASKS * (1280 * 40 + LABEL) + 2 * LABEL) * e.keys))      # the root of the leaves, and the labels of a batch
                                    masked = (last - calls) / max(refused, 1e-9)      # share of refusals after Mask
                                    add(both, refused / join, check3(False, ew + 32 + 37 * (third := 1 - (1 - masked) ** join), 2 + third))
                                    add(both, audits + tries * void, audit); add(both, miss, dispute)
                                    add(fast, calls * (1 - test) + miss, check3(True)); add(fast, calls * (1 - test) + miss, (1, 0, 0)); add(fast, miss, (3680, f, 0))
                                    add(slow, calls, check3(True)); add(slow, calls, (1, 0, 0)); add(slow, calls * test, (3680, f, 0))
                                kit = (KIT["gates"] + KIT["lifts"]) / 8
                                every = fresh / nb * stock["sent"] + kn * (kit * e.show * e.win / M + pool["sent"] / kb)
                                got = fresh / nb * stock["down"] + kn * (kit + pool["down"] / kb) + used * 768 + 4416 * cores + both[1]
                                more = kn * (KIT["gates"] + KIT["drawn"]) * e.keys + fresh / nb * stock["stream"] + kn / kb * pool["stream"] + both[2]
                                online = used * 192 * e.opening(4) + 192 * e.opening(23) * cores + last * 7 + both[0]
                                res = []
                                for rel, late in ((fast, calls), (slow, calls * (3 + test))):
                                    y = busiest(e, [(core, made, 1536), (att, tries, 1536), (no, fresh, 1280)], online + rel[0], fx, per, every, 0)
                                    res.append(dict(kB=max(y[:2]), down=y[-2] + (got + rel[1]) / 1e3, secs=y[-1] + (more + rel[2]) / AES, after=(online + rel[0]) / 1e3, rounds=(1 + 0.015 * a if ahead else a) + a * opened + late))      # after a refused challenge the next top travels alone
                                out.append(dict(res[0], slow=res[1], form=form, layer=both[0] / 1e3, work=both[2] / AES, audit=audit, dispute=dispute, tested=tested, reach=calls * test / max(a, 1e-9), miss=1 - fit, idle=idle, taken=a + ahead + audits, tokens=32 * (T - 1) * (tries + used) / 1e3, each=opened + calls / max(a, 1e-9) * (3 + 4 * test), uses=(made, fresh, kn),
                                                opens=(audits + tries * void + calls * test * (1 - fit)) / per, at="%s, b %d, cells %d, %d, k %d" % (top, b, r, r2, k)))
    return out


pick = lambda res, rounds: min((x for x in res if x["rounds"] <= rounds), key=lambda x: x["kB"], default=None)
show = lambda x: "-" if x is None else "%.1f/%.0f at %.1f" % (x["kB"], x["down"], x["rounds"])
price = lambda e, x, fill, **k: rows(e, fill=fill, fixed=x["form"], tops=x["form"][:1], **k)[0]
tail = lambda mean, n: 1 - sum(exp(-mean) * mean ** i / factorial(i) for i in range(n))

print("1. Controls: with no names the model returns the rows of Serac")
for N, M, f, kB, dn, sec in ((25, 25, 8, 38, 188, 45), (13, 13, 4, 42, 151, 0.07), (17, 17, 8, 134, 188, 0.9)):
    x = pick(rows(Group(N, M, f), names=False), 8.2)
    check("%d prepare beside %d: %s, %.2g s (printed %d/%d, %.2g s)" % (M, f, show(x), x["secs"], kB, dn, sec), round(x["kB"]) == kB and abs(x["down"] - dn) < 1.5 and abs(x["secs"] / sec - 1) < 0.25)
x = pick(rows(robust(25, 0, 8), rho=1 / 2), 8.2)
check("control: an audit of every second attempt does not return 38 kB (%.0f)" % x["kB"], round(x["kB"]) > 60)
check("values of a word among 25 on one and on nine slots, as for the other signer: %.0f and %.0f; among 17 of 25: %.1f" % (dims(25, 8, 25, 1), dims(25, 8, 25, 9), dims(25, 8, 17, 1)), (dims(25, 8, 25, 1), dims(25, 8, 25, 9)) == (16, 8))
e = robust(10, 3, 3); e.batch(9000, 9000); miss = lambda *x: sum(not set(U) & set(x) for U in combinations(range(10), 3)); unit = e.last["masks"] / (6 * comb(5, 3) + comb(6, 3))
check("seven of ten prepare: a party holds %d seeds, %d under a value known to another, %d under a dealt value in the mean, and %d under the links, as a list of the sets gives" % (e.keys, e.bare, e.known + 0.5, e.link / unit + 0.5),
      (round(e.keys), e.bare, round(7 * e.known), round(e.link / unit)) == (miss(0), miss(0, 1), *[sum(miss(0, d) for d in range(7))] * 2))
check("control: the counts among seven, scaled as the seeds are, give %.0f and %.0f" % (comb(5, 3) * e.more, e.last["masks"] * e.more / unit), round(comb(5, 3) * e.more) != miss(0, 1) and round(e.last["masks"] * e.more / unit) != sum(miss(0, d) for d in range(7)))

SIZES = ((4, 1), (7, 2), (10, 3), (13, 4), (16, 5), (19, 6), (25, 8))
same = lambda e, x, **k: rows(e, fixed=x["form"], tops=x["form"][:1], **k)[0]      # a key has one profile, the best one in calm


def ladder(N, f, only=(2, 1), **k):
    x = pick(rows(robust(N, 0, f), only=only, **k), 99)
    return [x] + [same(robust(N, s, f), x, **k) for s in range(1, f + 1)]


print("\n2. One attempt in 64 audited, two stages with one attempt ahead: fast form | slow form | Serac on this form | form; core-seconds fast, slow, Serac | added kB sent, received and work; share of audits in the added kB sent, received")
keep = {}
for N, f in SIZES:
    for s, x in enumerate(ladder(N, f)):
        keep[N, s] = x
        if s in (0, f):
            e = robust(N, s, f); y, z = same(e, x, names=False), same(e, x, rho=1e-9)
            print("   N %d, %d out: %s | %s | %s | %s; %.2g, %.2g, %.2g | %.1f, %.0f, %.0f%%; %.0f%%, %.0f%%" % (N, s, show(x), show(x["slow"]), show(y), x["at"], x["secs"], x["slow"]["secs"], y["secs"], x["kB"] - y["kB"], x["down"] - y["down"],
                  100 * (x["secs"] / y["secs"] - 1), 100 * (x["kB"] - z["kB"]) / (x["kB"] - y["kB"]), 100 * (x["down"] - z["down"]) / (x["down"] - y["down"])), flush=True)
print("   by parties left out, kB sent:", {N: [round(keep[N, s]["kB"]) for s in range(f + 1)] for N, f in SIZES})
e, flat = robust(25, 0, 8), robust(25, 0, 8); flat.wide = 0
print("   among 25: %.0f s in calm, and %.0f with eight out, on one slot; in calm this model holds %.1f s with no names and %.1f with names for blinds in further slots, and it leaves out the products on ring values that serac_further_counts.py counts" % (
      *[keep[25, s]["secs"] for s in (0, 8)], *[same(e, keep[25, 0], names=n)["secs"] - same(flat, keep[25, 0], names=n)["secs"] for n in (False, True)]))
print("   Serac at its best form within 8.2 rounds:", {N: show(pick(rows(robust(N, 0, f), names=False), 8.2)) for N, f in SIZES})
for name, only in (("one stage, one ahead", (1, 1)), ("three stages, one ahead", (3, 1)), ("three stages, none ahead", (3, 0))):
    print("   %s: calm | f out:" % name, "; ".join("%s | %s" % (show(v[0]), show(v[-1])) for v in (ladder(N, f, only) for N, f in SIZES)), flush=True)
print("   attempts taken for a message %s; misses %s; tokens received, kB %s" % tuple(", ".join(form % fn(keep[N, 0]) for N, f in SIZES) for form, fn in (("%.2f", lambda x: x["taken"]), ("%.1f%%", lambda x: 100 * x["miss"]), ("%.1f", lambda x: x["tokens"]))))

print("\n3. Once: audit of an attempt and dispute on responses (kB sent, received, seconds) | MB sent for 128 attempts alone, with cores, with cores and nonces, and with a pool: calm; f out | a first signature from six or more attempts, MB sent, received")
for N, f in SIZES:
    x, e = keep[N, 0], robust(N, 0, f); first = price(e, x, "cnk", size=max(6, e.slots), kits=4, first=True)
    print("   N %d: %.1f, %.1f, %.2g | %.1f, %.0f, %.2g |" % (N, x["audit"][0] / 1e3, x["audit"][1] / 1e3, x["audit"][2] / AES, x["dispute"][0] / 1e3, x["dispute"][1] / 1e3, x["dispute"][2] / AES),
          "; ".join(", ".join("%.2f" % (price(robust(N, s, f), x, c)["kB"] / 1e3) for c in ("", "c", "cn", "cnk")) for s in (0, f)), "| %.2f, %.2f" % ((first["kB"] + x["after"]) / 1e3, (first["down"] + 20) / 1e3), flush=True)

stocked = {}
for N, f in SIZES:      # cores, nonces and kits made by all N, attempts made by 2f + 1
    x, e0, e1, y = keep[N, 0], robust(N, 0, f), robust(N, f, f), keep[N, f]
    p0, p1 = ([price(e, x, c)["kB"] for c in ("", "c", "cn", "cnk")] for e in (e0, e1))
    stocked[N] = round(y["kB"] - sum(n * ((p1[i + 1] - p1[i]) / d - (p0[i + 1] - p0[i]) / d0) for i, (n, d, d0) in enumerate(zip(y["uses"], (128, 128, 256), (128, whole(e0, 128), whole(e0, 256))))))
print("   cores, nonces and kits from calm, attempts by 2f + 1 alone, kB sent (about):", stocked)
print("   set-up, MB sent and kept:", {N: "%.3g, %.3g" % (comb(N, f) * (N - f - 2) * 32e-6 / N + (64 + 32 * (N - 1)) * 1e-6, comb(N - 1, f) * 32e-6) for N, f in SIZES}, "; public keys for claims, kB:", {N: round(2.592 * N) for N, f in SIZES})
held = [(2720 * w / 1e3, 256 * u / 8e3, 86 * 0.16) for w, u in ((5, 49), (8, 64))]      # points of x, points of the second form of u (256 values modulo P, packed or in words), description
print("   memory for a nonce, kB: points of x %.0f or %.0f, of u %.1f or %.1f, description %.0f, in all %.0f or %.0f; a term %.1f; for 128 of each, MB: %.1f or %.1f" % (
      held[0][0], held[1][0], held[0][1], held[1][1], held[0][2], *map(sum, held), 4.416, *[0.128 * (sum(h) + 4.416) for h in held]))

print("\n4. At 17 of 25: the rate of audits | released share of false attempts, releases lost to one cheater | openings in a batch, chance of 8 or more, indices for 1%")
e = robust(25, 0, 8)
for d in (16, 32, 64, 128, 256):
    x = same(e, keep[25, 0], rho=1 / d)
    print("   one in %d: %s, %.0f s | %.3f, %.1f | %.1f, %.3f, %d" % (d, show(x), x["secs"], x["reach"], (d - 1) * x["reach"], x["opens"], tail(x["opens"], MASKS), next(n for n in range(99) if tail(x["opens"], n) < 0.01)))
print("   one audit for each refusal: %s, %.0f s; ring top: %s, eight out %s" % (show(y := same(e, keep[25, 0], join=1)), y["secs"], show(v := pick(rows(e, tops=("ring",), only=(2, 1)), 99)), show(same(robust(25, 8, 8), v))))
print("   batches of 32 and pools of 64:", show(y := same(e, keep[25, 0], size=32, kits=64)), "%.0f s" % y["secs"])


def closed(d, size, reach=0.275, runs=20000):
    """Ready attempts and batches that are closed when the releases which one cheater spoils use up the indices of a batch."""
    rng, lost, count = random.Random(d), 0, 0
    for _ in range(runs):
        left, used = size, 0
        while rng.random() >= 1 / d:
            left, used = left - 1, used + (rng.random() < reach)
            if used == MASKS or left == 0: lost, count, left, used = lost + left, count + 1, size, 0
    return lost / runs, count / runs


veiled = lambda e: e.keys * e.f / (e.N - 1)      # seeds of a holder whose set holds a given prover


def account(e):
    """Linear accounts: kB sent, kB received, and seconds at a holder that rebuilds its points (residues of a core, its top, the mask of u, a kit) and draws a veil for each other prover, under a label in each of three rings."""
    dealers = min(m["dealers"] / m["k"] for m in e.matrices())
    rebuild = (1536 * 40 * dealers * (e.N - 1 - e.f) / (e.N - 1) + 1536 * 16 + 256 * 64 + 2000 + 2 * LABEL) * e.keys
    return (SIG + 3 * 37 * e.T) / 1e3, (e.T - 1) * (SIG + 1500) / 1e3, (rebuild + (e.T - 1) * 3 * (LABEL + 37 * 8) * veiled(e)) / AES


print("\n5. Until f cheaters are out, in the mean by Theorem 7 (e): MB sent, MB received, core-minutes | if they only lie or fall silent after the message, with no batch open, MB sent | calm row")
for size, kits, d in ((128, 256, 64), (32, 64, 16)):
    shut, new = closed(d, size)
    print("   batches of %d, one attempt in %d audited: a cheater closes %.0f ready attempts and uses up %.2f batches" % (size, d, shut, new))
    for N, f in SIZES:
        K = ladder(N, f, rho=1 / d, size=size, kits=kits); made = {(s, c): price(robust(N, s, f), K[0], c, size=size, kits=kits) for s in range(f + 1) for c in ("", "c")}; out = []
        bare = [same(robust(N, s, f), dict(form=K[0]["form"][:-1] + (0,)), rho=1 / d, size=size, kits=kits) for s in range(f)]      # the theorem charges the attempt ahead to signatures only
        spoilt = lambda key, X=bare: sum((d - 1) * K[s]["reach"] * X[s][key] for s in range(f))      # each spoiled release and each attempt in flight could have signed
        flight = lambda key: 8 * (sum(x[key] for x in bare) + max(x[key] for x in bare))      # eight at each event, and eight at the switch to the slow form
        for i, (key, unit) in enumerate((("kB", 1e3), ("down", 1e3), ("secs", 60))):
            spoil = spoilt(key) + sum((d - 1) * x["reach"] * (x["dispute"][i] / (1e3, 1e3, AES)[i] + (3.9, tally(2 * f + 1, 101)[1] / 1e3, x["tested"][2] / AES)[i]) for x in K[:-1])      # with the slow form
            dead = sum((40, (max((N - s) * (SIG + SUMMARY), 2 * SIG) + 1000) / 1e3, 0)[i] for s in range(f))      # the steps for a dead batch, received as in names_costs.py; their work is left out
            claims = f * (account(robust(N, 0, f))[i] + (0.1 + 0.6 + 3 * 81 * 0.032, tally(2 * f + 1, 32)[1] / 1e3, 0)[i])      # echo, words, points, cuts and accounts after a failed tally
            after = sum(max(made[s, ""][key], (made[s, "c"][key] - made[s, ""][key]) * K[s]["idle"] / size) for s in range(1, f + 1)) + flight(key) + claims
            out += [(spoil + dead + after + sum(made[s + 1, "c"][key] + shut / size * made[s, ""][key] for s in range(f))) / unit, after / unit]
        print("   N %d: %.1f, %.1f, %.3g | %.1f | %s" % (N, out[0], out[2], out[4], out[1], show(K[0])), flush=True)
    bound = (8 + f * (8 + max(x["reach"] for x in K[:-1]) * (d - 1))) / ((1 - 1 / d) * min(x["reach"] * (1 - x["miss"]) for x in K[:-1]))
    got, old = spoilt("taken") + flight("taken"), spoilt("taken", K) + sum(8 * x["reach"] * x["taken"] for x in K[:-1])
    check("among 25 these rows hold %.0f lost attempts, and the formula of the theorem %.0f" % (got, bound), abs(got / bound - 1) < 0.02)
    check("control: an attempt ahead for each spoiled release and eight plain attempts for each event give %.0f" % old, abs(old / bound - 1) > 0.02)
    print("   rounds after messages in which one steady cheater among 25 stops all signatures: %.0f, beside the new batches" % ((d - 1) * K[0]["each"]))

print("\n6. Accounts beside these, kB sent and received, and seconds at a holder that rebuilds its points and draws the veils")
e = robust(10, 0, 3); listed = sum(0 not in U and 1 in U for U in combinations(range(10), 3))
check("among ten a holder draws the veil of a prover from %d seeds, as a list of the sets gives; control: %d of its seeds miss the prover" % (veiled(e) + 0.5, e.bare), round(veiled(e)) == listed != e.bare)
for N, f in SIZES:
    e = robust(N, 0, f); T, er = e.T, e.l * 17 / 8
    n = 1280 * e.slots; lv = [SE["values"](SE["blocks"](n, None, most)) for most in (8, 2)]
    print("   N %d: linear accounts %.1f, %.0f, %.2g | on the run for u: %.0f (blocks of 8) or %.0f (of 2), %.0f received with the descriptions | certificates: a linear account %.0f, one on the run for u %.0f, a claim in an audit %.0f" % (
        N, *account(e), *[(v * er + 2 * er + SIG + N * er) / 1e3 for v in lv], (N - 1) * (SIG + 8 * er) / 1e3 + 13.8 * ceil(32 / e.slots) * e.slots,
        *[((2 * f + 2) * SIG + (2 * f + 1) * v) / 1e3 for v in (3 * 37, er)], (2 * f + 2) * SIG / 1e3 + 10 + points(e) * T / 1e3))
print("   after a failed tally on four attempts: echo 0.1, words and points 0.6, cuts into 81 parts %.1f (residues) or %.1f (bits), into 13 parts %.1f; a key dispute %.1f" % (2 * 81 * 0.032, 3 * 81 * 0.032, 4 * 13 * 0.032, (SIG + 64) / 1e3))

print("\n7. Both directions at 25, calm and eight out: %.0f and %.0f kB; at 4: %.0f and %.0f" % tuple(keep[N, s]["kB"] + keep[N, s]["down"] for N, s in ((25, 0), (25, 8), (4, 0), (4, 1))))
sys.exit(1 if bad else 0)
