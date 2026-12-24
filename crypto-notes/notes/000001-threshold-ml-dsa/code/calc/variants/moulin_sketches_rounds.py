"""Two forms of Moulin in three rounds, on messages (proofs/moulin-majority-sketches.md, Tables 1 to 3).

Run:  python3 moulin_sketches_rounds.py   (about two minutes)

Parties sign under an ML-DSA-65 key at the moduli, fields, widths, noise, window and Pick of majority Moulin. Real: the deposit, the three rounds with their pads, verdicts, locks, seeds
(drawn as the specification draws field elements) and streams, the hedge on the draw of round 3, the erasure with this round, and the verifier of the package cryptography. Ideal: the key with its shares, pair keys and hedges, and the batch
with its check and the entry of the key, so a source that repeats touches the draw of round 3 alone. Contexts hold replies, attempts, c and cc*, and all parties compute alike.
The rows run at 3 of 3 and 5 of 5 on seeds (C), and at 2 of 3 and 3 of 5 with helpers (D). Party 1 is their one honest sender, and party 2 is a second one in the play on equal bytes.
The last two checks have corrupt helpers and two or three honest senders, at 3 of 5 and 4 of 5, and the last one hands the play one honest point beyond the bound f.
All other plays read messages and the state of corrupt parties. A judge compares what a play opens with the true response, bit or Delta of the batch, or asks the verifier.
A search over P values is cut to 32 values that hold the true one, and the play picks among them by a public test.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _moulin_sketch_rounds import *

bad, count = [], dict(tested=0, accepted=0, signed=0)
SIZES = dict(seeds=((3, 3, 1, (2,)), (5, 5, 2, (2, 3))), helped=((2, 3, 1, (2,)), (3, 5, 2, (2, 3))))
ERR = np.arange(1536) * 7919 % Q
at = lambda pts, x, m: red(sum(big(v) * lagrange(j, list(pts), m, x) for j, v in pts.items()), m)
over = lambda x, y, m=P: emul(x % m, einv(y % m, m), m)
each = lambda W, bid, how, test, I=range(8): any(test(W.ask(bid, (a,), how)) for a in I)
only = lambda name, f: lambda k, x, R: f(x, R) if k == name else x
false_w = only("w", lambda x, R: (x - fill(ERR, x.shape[1])) % Q)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def ready(W, form, seed): return W.start(form, *SIZES[form][seed % 2]).prepare()
def mine(W, bid, name, a=None): return {c: W.p[c].batches[bid][name] if a is None else W.p[c].batches[bid][name][a] for c in W.bad}
def repeat(W): W.p[1].fresh = lambda size=32: bytes(size)          # the hedge keeps the draw secret
def left(W, R): return (R["x"][0, 1] - W.own(R, 0)[0]) % P          # the first lock of corrupt sender 2 without its seed; on true replies it is 0 exactly if the attempt is accepted


def honest(form, T, N, f, size):
    def run(W):
        bid, good = W.start(form, T, N, f, ()).prepare(), True
        for a in range(0, 8, size):
            R = W.ask(bid, tuple(range(a, min(8, a + size))))
            for i in range(len(R["c"])):
                b, sig = W.b(R, i), W.sign(R, i)
                good &= W.shown(R, i) == bool(b) and (b or not sig)
                count.update(tested=count["tested"] + 1, accepted=count["accepted"] + b, signed=count["signed"] + bool(sig))
        return good and not W.refused
    return run


def stripped(W, seed, form, lock):
    """A corrupt sender strips its seed, and subtracts the rest from the lock of the honest sender."""
    bid = ready(W, form, seed)

    def test(R):
        seeds = W.read(R, 0, 1)
        seeds[lock] = (seeds[lock] - W.read(R, 0, 2)[lock] + W.own(R, 0)[lock]) % (P, Q)[lock]
        return (W.steered if lock else W.rejected)(R, 0, {1: seeds})
    return each(W, bid, false_w if lock else None, test)


def searched(W, seed, form, place):
    """One coordinate of the seed is searched, and the others are read from the sum. A guess stays if the response that it gives is short."""
    bid = ready(W, form, seed)

    def test(R):
        tries = W.rng.permutation(np.r_[W.truth[R["ctx"], 1, list(R["c"])[0]][0][place], W.rng.integers(0, P, 31)])
        guess = lambda t: {1: [np.where(np.arange(8) == place, t, W.read(R, 0, 1)[0])]}
        kept = [t for t in tries if W.small(R, 0, guess(t))]
        return len(kept) == 1 and W.rejected(R, 0, guess(kept[0]))
    return each(W, bid, None, test)


def reused(W, seed, form, how):
    """The seed of an accepted attempt is tried on a rejected one: in one list, or in the next batch under a source that repeats."""
    bid = ready(W, form, seed)
    if how == "list":
        R = W.ask(bid, tuple(range(8)))
        return any(W.rejected(R, i, {1: W.read(R, k, 1)}) for i in range(len(R["c"])) for k in range(len(R["c"])))
    repeat(W)
    two = W.prepare()
    return any(W.rejected(W.ask(two, (a,)), 0, {1: W.read(W.ask(bid, (a,)), 0, 1)}) for a in range(8))


def shared(W, seed, form, hedge=True):
    """Honest senders 1 and 2 draw the same secret bytes in each round, which takes one source and one hedge. Equal streams cancel, and the points of the corrupt parties give the rest."""
    T, N, f, _ = SIZES[form][seed % 2]
    bid, key = W.start(form, T, N, f, tuple(range(3, 3 + f))).prepare(), W.rng.bytes(32)
    W.p[1].fresh = W.p[2].fresh = lambda size=32: flow(size, key, W.count)
    if hedge:
        W.p[2].store["hedge"] = W.p[1].store["hedge"]

    def test(R):
        a, c = list(R["c"].items())[0]
        pts = {j: (x[:1280] + times(c[3], W.p[j].store["s1"])) % Q for j, x in mine(W, bid, "hat", a).items()}
        gap = R["got"][2]["z"][0] - R["got"][1]["z"][0]
        one = red(big(at(pts | {1: 0 * gap}, 2, Q) - gap) * pow(1 - lagrange(1, [1, *pts], Q, 2), -1, Q), Q)
        return not W.b(R, 0) and np.array_equal(at(pts | {1: one}, 0, Q), R["e"].z(a, c))
    return each(W, bid, None, test)


def known(W, seed, form):
    """The source of party 1 gives bytes that the adversary knows. With the rule dropped they pass no hedge."""
    bid, source = ready(W, form, seed), lambda size=64: flow(size, "known", W.count)
    W.p[1].fresh = source
    return each(W, bid, None, lambda R: W.rejected(R, 0, {1: seeds(W, form, 1, source(), R["ctx"], list(R["c"])[0])}))


def unpadded(W, seed, how):
    """One term of an honest signer that is no sender gives its point of the honest key. A trace opens the pad of a round of eight attempts."""
    bid = ready(W, "seeds", seed)
    h, Z = W.W[-1], gen_z(W, "seeds")

    def test(R, i=0, pad=None):
        a, c = list(R["c"].items())[i]
        B = {j: W.p[j].batches[bid] for j in W.bad}
        delta = at({0: -Z % P} | {j: (unit(0, 8) * (x["V"][a] @ weights(c) - R["told"][i]) + Z * (x["cells"][a] @ admitted(R["told"][i]) - 1)) % P for j, x in B.items()}, h, P)
        x, scale = R["got"][h]["x"][i], red(big(delta) * lagrange(h, W.W, P), P)
        if how == "trace":
            point = over(x[0] - pad[i, 0], scale)
        else:
            point = over(x[0] - x[1], scale) + at({0: over(-left(W, R), Z)} | {j: y["k"][a, 1] for j, y in B.items()}, h, P)
        key = at({h: point % P} | {j: y["k"][a, 0] for j, y in B.items()}, 0, P)
        return W.rejected(R, i, {1: [(R["x"][i, 0] + emul(key, Z, P)) % P]})
    if how == "place":
        return each(W, bid, None, test)
    R = W.ask(bid, tuple(range(8)))
    got = W.p[h].trace(th=R["th"])
    return bool(got) and any(test(R, i, got["pad"]) for i in range(len(R["c"])))


def lied(W, seed, form, how):
    bid = ready(W, form, seed)
    if how == "w":
        return each(W, bid, false_w, lambda R: W.steered(R, 0))
    lie = dict(none=None, v=only("v", lambda x, R: x - 1), six=only("o", lambda x, R: fill(x, 6) + unit(4, 6)), inside=only("o", lambda x, R: x + unit(1, 4)))[how]
    return each(W, bid, lie, lambda R: W.rejected(R, 0))


def twice(W, seed, form):
    """Two answers to round 3 under a source that repeats, on the reports v + 1 and v + 2, or o + 1 and o + 2."""
    bid, n = ready(W, form, seed), 8 if form == "seeds" else 6
    repeat(W)
    name, step_ = ("v", 1) if form == "seeds" else ("o", unit(0, 4))
    for a in range(8):
        got = W.ask(bid, (a,), only(name, lambda x, R: x + step_), only(name, lambda x, R: x + 2 * step_))
        if len(got) == 2:
            key = (got[0]["x"][0, 0] - got[1]["x"][0, 0]) * (1 if form == "seeds" else -1) % P
            delta = (unit(0, n) * (-1 if form == "seeds" else 1) - gen_z(W, form)) % P
            if W.rejected(got[0], 0, {1: [(got[0]["x"][0, 0] - emul(key, delta, P)) % P] + W.read(got[0], 0, 1)[1:]}):
                return True


def bits(W, seed, how):
    """C: a corrupt sender reads the bit on a false v, by a key that serves two attempts or two answers. It counts if all bits are right and both values occur."""
    bid, Z, far = W.start("seeds", *SIZES["seeds"][seed % 2]).prepare(16), gen_z(W, "seeds"), P // (2 if how == "key" else 5)
    lock = lambda n, b: (-n * far * unit(0, 8) + Z * (b - 1)) % P
    true, up = lambda R: R["e"].b(list(R["c"])[0], int(R["told"][0])), lambda n: only("v", lambda x, R: x + n * far)
    if how == "key":
        key = over(-next(x for a in range(8) for x in [left(W, W.ask(bid, (a,)))] if x.any()), Z)
        got = [W.ask(bid, (a,), up(1)) for a in range(8, 16)]
        return all([b for b in (0, 1) if np.array_equal(emul(key, lock(1, b), P), left(W, R))] == [true(R)] for R in got) and len({true(R) for R in got}) == 2
    got = [W.ask(bid, (a,), up(1), up(2)) for a in range(16)]
    return (all(len(x) == 2 and [(b, c) for b in (0, 1) for c in (0, 1) if np.array_equal(emul(left(W, x[0]), lock(2, c), P), emul(left(W, x[1]), lock(1, b), P))] == [(true(x[0]), true(x[1]))] for x in got)
            and len({true(R) for x in got for R in x}) == 2)


def helpers(size, how, more=()):
    """D with corrupt helpers and two or more honest signers: a false reply, alone or beside a false term of the deposit. The error of the term reaches the signers in o or o_w.
    It is to cancel a false v or w, and comes from the points of Delta or Delta_w that corrupt parties keep. more names honest signers whose points the play is handed, which is outside the model.
    It gives the kinds of response that opened."""
    W = World(3)
    bid, far = W.start("helped", *size).prepare(), P // 3
    guess, own = lambda k, m: at(mine(W, bid, k) | {j: W.p[j].batches[bid][k] for j in more}, 0, m), W.C[bid]["own"]
    if how == "DV":
        own["DV"][:, 0] = (own["DV"][:, 0] + red(big(guess("D", P)) * far, P)) % P
    if how == "Dw":
        own["Dw"] = (own["Dw"] - inner(guess("Dw", Q), ERR)) % Q
    lie = dict(v=only("v", lambda x, R: x - 1), w=false_w, o=only("o", lambda x, R: x + unit(1, 4)), DV=only("v", lambda x, R: x + far), Dw=false_w)[how]
    return {kind for a in range(8) for R in [W.ask(bid, (a,), lie)] for kind in ("rejected", "steered") if getattr(W, kind)(R, 0)}


def named(W, seed, form):
    """The request names the honest sender at two places, or corrupt senders only. A rejected response counts, and so does a first seed of party 1 that shows on a rejected attempt."""
    bid = ready(W, form, seed)
    for a, who in zip(range(8), [(1,) * (W.f + 1), (1, 1, 2)[:W.f + 1], (2,) * (W.f + 1), (2, 1, 1)[:W.f + 1]] * 2):
        R = W.ask(bid, (a,), senders=who)
        if R and 1 in R["senders"] and not W.b(R, 0) and (W.shown(R, 0) or any(np.array_equal(x, W.truth[R["ctx"], 1, a][0]) for x in R["x"][0])):
            return True


def shifted(W, bid, D, I):
    """With Delta, a false v passes the first lock, so the bit is read on another window. The judge asks for the true Delta and a rejected response."""
    far = P // 3
    lie = lambda k, x, R: x + far if k == "v" else x + red(big(D) * far, P) if k == "o" else x
    return each(W, bid, lie, lambda R: W.rejected(R, 0), I) and np.array_equal(D, W.engines[bid].true["D"])


def delta(W, seed, how):
    W.start("helped", *SIZES["helped"][seed % 2])
    bid = W.prepare(16)
    Z = gen_z(W, "helped")
    if how == "mask":
        A, B = W.ask(bid, (0,)), W.ask(bid, (1,))
        D = red(big(A["o"][0] - B["o"][0]) * pow(int(A["v"][0] - B["v"][0]), -1, P), P)
    elif how == "key":
        A = next(x for a in range(8) for x in [left(W, W.ask(bid, (a,)))] if x.any())
        D = -over(left(W, W.ask(bid, (8,), only("v", lambda x, R: x + 1))), over(-A, Z))[:4] % P
    elif how == "twice":
        up = only("v", lambda x, R: x + 1)
        got = W.ask(bid, (0,), up, lambda k, x, R: x + unit(0, 4) if k == "o" else up(k, x, R))
        if len(got) < 2:
            return False
        A, B = (left(W, R) for R in got)
        D = -over(A, B - A)[:4] % P
    else:
        h = W.who[-1]
        x = W.C[bid]["terms"][h]["kP"][0]
        x, cells = (x[0] - x[1]) % P, at({0: [1]} | {j: [c.sum() % P] for j, c in mine(W, bid, "cells", 0).items()}, h, P)[0]
        D = at({h: over(x[1], red(big(x[2:].sum(0) % P) * pow(int(cells), -1, P), P))[:4]} | mine(W, bid, "D"), 0, P)
    return shifted(W, bid, D, range(9, 16))


def second_key(W, seed):
    """The second key of a corrupt sender serves twice, and shows a value of Delta_w."""
    bid = ready(W, "helped", seed)
    rest = lambda R: (R["y"][0, 1] - W.own(R, 0)[1]) % Q
    key = rest(W.ask(bid, (0,), only("y", lambda x, R: x + unit(0, 8))))
    value = over(rest(W.ask(bid, (1,), false_w)), key, Q)[::2]
    return each(W, bid, lambda k, x, R: x - value if k == "y" else false_w(k, x, R), lambda R: W.steered(R, 0), range(2, 8))


def either(W, seed):
    """Both seeds under one label: on a true commitment the second lock opens, and its values give the bytes of the first seed but for one bit in each value. The play tries these bits, about 64 cases."""
    bid = ready(W, "helped", seed)

    def test(R):
        y = [int(x) for x in R["y"][0, 0]]
        reads = ([(y[2 * i] | (t >> i & 1) << 23 | y[2 * i + 1] << 24) % 2**44 for i in range(8)] for t in range(256))
        tries = {tuple([x for x in r if x < P][:6]) for r in reads}
        kept = [g for t in tries if len(t) == 6 for g in [{1: [np.array(t), R["y"][0, 0]]}] if W.small(R, 0, g)]
        return len(kept) == 1 and W.rejected(R, 0, kept[0])
    return each(W, bid, None, test)


def spoiled(W, seed, form):
    """Corrupt sender 2 adds 1 to each coefficient of its point. The response of an accepted attempt stays short and has over 55 hints."""
    bid, W.spoil = ready(W, form, seed), {2: 1}
    return each(W, bid, None, lambda R: W.b(R, 0) and (sig := W.sign(R, 0)) and R["hints"] > 55 and not KEY.verifies(R["m"], sig))


on = lambda f, *a: [lambda W, s=s: f(W, s, *a) for s in range(2)]
two = lambda f, *a: on(f, "seeds", *a) + on(f, "helped", *a)
TABLE = (("key for each sender", "C, a key for each sender: a rejected response", on(stripped, "seeds", 0)),
         ("key in the extension", "C, the key has eight values: the same, by a search on one coordinate", on(searched, "seeds", 1)),
         ("secret bytes", "C and D, the bytes are secret, under a known source: the same", two(known)), ("seed reads the attempt", "C and D, the seed reads the attempt: the same", two(reused, "list")),
         ("seed reads the context", "C and D, it reads the context, under a source that repeats: the same", two(reused, "batch")),
         ("one answer, erasure, seed reads the context", "C and D, that rule, one answer and the erasure with round 3, under a source that repeats: the same", two(twice)),
         ("seed reads the index, names in the stream", "C and D, the index in the seed and the names in the stream, where two honest senders draw the same bytes: the same", two(shared)),
         ("place for each value", "C, a place for each value of the pad: the same", on(unpadded, "place")), ("no pad opens", "C, no pad opens: the same", on(unpadded, "trace")),
         ("whole seed", "C, the stream reads the whole seed: the same, by a search on one coordinate", on(searched, "seeds", 0)),
         ("Z outside", "C and D, Z lies outside: the same", on(lied, "seeds", "v") + on(lied, "helped", "inside")),
         ("zeros", "C, zeros after a failed Verdict: a response on a steered challenge", on(lied, "seeds", "w")),
         ("key for each attempt", "C, a key for each attempt: the bit on a false v", on(bits, "key")), ("one answer, erasure", "C, one answer to round 3 and the erasure with it: the same", on(bits, "twice")),
         ("mask for each attempt", "D, a mask for each attempt: Delta, then a rejected response", on(delta, "mask")),
         ("key for each attempt; first lock", "D, a first key for each attempt: the same", on(delta, "key")),
         ("one answer, erasure", "D, one answer to round 3 and the erasure with it: the same", on(delta, "twice")),
         ("place in the deposit", "D, a place for each value of the deposit: the same", on(delta, "place")),
         ("key for each sender; first lock", "D, a first key for each sender: a rejected response", on(stripped, "helped", 0)),
         ("four values", "D, four values in the reply: the same", on(lied, "helped", "six")), ("second seed of its own", "D, a second seed of its own: the same, by a search on about 64 cases", on(either)),
         ("stream reads the first seed", "D, the stream reads the first seed: the same", on(lied, "helped", "none")),
         ("stream reads the second seed", "D, it reads the second seed: a response on a steered challenge", on(lied, "helped", "w")),
         ("key for each sender; second lock", "D, a second key for each sender: the same", on(stripped, "helped", 1)),
         ("key for each attempt; second lock", "D, a second key for each attempt: the same", on(second_key)),
         ("tests of Assemble", "C and D, the tests of Assemble, the bound on hints among them: a false signature goes out on the first 55 hints", two(spoiled)))
IDLE = (("senders formed", "senders from the batch", two(named)), ("seed reads the index", "the index in the seed, alone", two(shared)), ("names in the stream", "the names in the stream, alone", two(shared)),
        ("one answer", "one answer, alone", on(bits, "twice") + on(delta, "twice")), ("erasure", "the erasure with round 3, alone", on(bits, "twice") + on(delta, "twice")))
HONEST = [honest("seeds", 3, 3, 1, 1), honest("seeds", 3, 4, 1, 3), honest("seeds", 5, 5, 2, 2), honest("seeds", 7, 7, 3, 8),
          honest("helped", 2, 3, 1, 1), honest("helped", 3, 3, 1, 2), honest("helped", 3, 5, 2, 3), honest("helped", 4, 7, 3, 8)]

controls(check, TABLE, IDLE, HONEST, World)
check("in honest runs %(tested)d attempts were tested, %(accepted)d were accepted, and the stock verifier took %(signed)d signatures" % count, count["signed"] > 0)
worked = lambda plays, *drop: sum(bool(play(World(i, drop))) for i, play in enumerate(plays))
three = ("one answer", "erasure", "seed reads the context")
n = sum(worked(two(twice), *(set(three) - {rule})) for rule in three)
check("C and D, two answers under a source that repeats, with one of the three rules kept: %d of 12" % n, n == 0)
n = worked(two(shared, False), "seed reads the index", "names in the stream")
check("C and D, equal sources under two hedges, with the index and the names dropped: %d of 4" % n, n == 0)
HELPED = ((3, 5, 2, (2, 4)), (3, 5, 2, (4, 5)), (4, 5, 2, (2, 5)))
check("D with corrupt helpers, at 3 of 5 and 4 of 5: false replies in 9 batches, and false terms from f points in 6, open no rejected or steered response", not any(helpers(size, how) for size in HELPED for how in ("v", "w", "o", "DV", "Dw")))
check("false terms from f + 1 points open a rejected response in 3 of these batches and a steered one in the other 3", all(helpers(size, how, (1,)) == {kind} for size in HELPED for how, kind in (("DV", "rejected"), ("Dw", "steered"))))
sys.exit(bool(bad))
