"""Products by carries on the toy of the engine over modules (proofs/engine-carries-forms.md, Lemma 3, on Table 1 of proofs/engine-carries.md).

Run:  python3 engine_carries_others_toy.py   (about four minutes)

Only Multiply, Decode and the reply to round 3 differ from _modules_engine.py, whose first lines say what has its true size and what is scaled.
Real: uploads, the joint key, products, pads, tosses, echoes and the whole final check. Ideal: pair keys are dealt, and Gaussian values are rounded normal values.
Digits travel one to a value, and all parties take carries with no name for the form in the task.
A play reads messages and the state of corrupt parties. The judge reads true values from the escrow, and the phases and shares of honest parties.
In the play on one mask it also draws the honest coins and reads the masks, to skip sessions in which the digits cannot differ.
"""
import os
import sys
from fractions import Fraction

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from _modules_plays import *
from _modules_engine import turn


def held(lay, rank, m):
    """The uncut pairs whose carries go to this rank."""
    return [u for u in range(len(lay.pairs)) if u % m == rank and len(np.setdiff1d(np.arange(N0) + (lay.cts + u) * N0, lay.opened))]


class Carrier(Member):
    def places(s): return [0, int(s.on("places of pm"))]

    @turn
    def multiply(s, common, private):
        s.send = lambda due, **m: m
        out = Member.multiply.__wrapped__.__wrapped__(s, common, private)     # steps 1 and 2, ow, ds and dp; its pf is dropped
        del s.send
        pm = s.pm = np.concatenate([chain((45,), N0, s.dk(3), "pm", u).reshape(2, D)[s.places()] for u in range(len(s.lay.pairs))]) * int(s.on("mask"))
        off, at = (Q1 // (2 * s.m) if s.rank == 0 else 0), s.lay.opened
        x = (s.dsown - s.ow + pm + (s.dp if s.rank == 0 else 0) + off) % Q1 - off
        s.sh = np.concatenate([s.sh[:s.lay.cts * N0], slots(x - pm + s.ow).reshape(-1)])
        ps = (s.sh[at] + s.zs(3, len(at), P)) % P
        s.sh[at] = 0
        return s.send("begin", cy=enc(s.m * (x + off) // Q1), ps=enc(ps), **{k: v for k, v in out.items() if k != "pf"})

    @turn
    def begin(s, common, private):
        mine = held(s.lay, s.rank, s.m)
        kappa = s.read(private, carries=((2 * len(mine), D), P))["carries"]
        s.need(range_of_a_carry=not kappa.size or kappa.max() < s.m)
        back = np.zeros(s.lay.size, object)
        for k, u in enumerate(mine):
            back[(s.lay.cts + u) * N0:(s.lay.cts + u + 1) * N0] = -Q1 * slots(kappa[2 * k:2 * k + 2]).reshape(-1) % P
        return Member.begin.__wrapped__.__wrapped__(s, common, dict(private, hidden=enc(back[s.lay.hidden(s.rank, s.m)])))


class Carried(Session):
    def gather(s, msgs):
        if "cy" not in msgs[s.ms[0].i]:
            return super().gather(msgs)
        common, private = super().gather({i: {k: v for k, v in m.items() if k not in ("cy", "ps")} for i, m in msgs.items()})
        m, lay = len(s.ms), s.lay
        cy, ps = ([dec(x[k], (-1,)) for x in msgs.values()] for k in ("cy", "ps"))
        if not all(x.size == size and x.min() >= 0 and x.max() < q for xs, size, q in ((cy, len(lay.pairs) * N0, m), (ps, len(lay.opened), P)) for x in xs):      # lengths and ranges
            return None, None
        kappa = -(-sum(cy).reshape(-1, D) // (s.cells or m))
        back = np.concatenate([np.zeros(lay.cts * N0, object), slots(kappa).reshape(-1)])
        common["sq"] = enc((sum(ps) - Q1 * back[lay.opened]) % P)
        for x in s.ms:
            private[x.i]["carries"] = enc(np.concatenate([kappa[2 * u:2 * u + 2] for u in held(lay, x.rank, m)] + [zeros(0)]))
        return common, private


def members(net, S=(1, 2), corrupt=(2,), form="short", count=256, n=3):
    keys = pair_keys(net, S)
    return [Carrier(net, i, dict(task="batch", S=S, count=count, n=n, constants=form, seed=SEED, keys=own_keys(keys, i, S)), i in corrupt) for i in S]


def run(net, adv, S=(1, 2), corrupt=(2,), form="short", count=256, n=3, cells=None, ms=None):
    net.adv = adv
    net.write(SEED, corrupt)
    s = adv.s = Carried(net, ms or members(net, S, corrupt, form, count, n))
    s.cells, s.c = cells, next((x for x in s.ms if x.corrupt), None)
    s.ok = s.run()
    return s


def gap(s):
    """The hidden slots where the sum of all shares is not the true value, and the differences."""
    at = np.setdiff1d(np.arange(s.lay.cts * N0, s.lay.size), s.lay.opened)
    g = (sum(x.sh for x in s.ms)[at] - s.reader(False)["val"][at]) % P
    return list(at[g != 0]), set(g[g != 0])


def true(s): r = s.ok and s.reader(); return bool(r) and r["true"]
def shifted_on(s, at): return true(s) and gap(s) in ((list(at), {Q1 % P}), (list(at), {-Q1 % P}))


def end(s):
    """How a session ends: the test that an honest party fails, or what the judge reads after a pass."""
    return s.net.refused[-1][2] if s.net.refused else "false" if false(s) else "exact" if true(s) and not gap(s)[0] else "other"


def honest_run(S, form, count):
    s = run(World(len(S)), Adv(), S, (), form, count)
    return end(s) == "exact" and set(values(s)) <= {0, 1, 2, 3}


def flip(pair, to=1, by=None, mend=False, piece=0):
    """The coordinator changes the first carry of a pair on its way to an honest party. With mend it takes the change out of each opening of the program, whose formulas it reads at the corrupt party."""
    def reply_begin(a, s, common, private):
        k = dec(private[to]["carries"], (-1, D))
        row = 2 * held(s.lay, s.c.S.index(to), s.c.m).index(pair) + piece
        a.delta = by or (1 if k[row, 0] == 0 else -1)
        k[row, 0] += a.delta
        private[to]["carries"] = enc(k)

    def reply_program(a, s, common, private):
        if mend:
            move, at = np.zeros(s.lay.size, object), (s.lay.cts + pair) * N0 + piece * D
            move[at:at + D] = Q1 * a.delta % P
            common["op"] = enc((dec(common["op"], (-1,)) + s.c.prog.next().on(move, 0)) % P)
    return Adv(reply_begin=reply_begin, reply_program=reply_program)


def four_times(a, s, common, private): common["sq"] = enc(4 * dec(common["sq"], (-1,)) % P)
def digit(a, c): x = dec(c.sent["cy"], (-1, D)); x[4, 0] = 1 - x[4, 0]; c.sent["cy"] = enc(x)
def share(a, c): x = dec(c.sent["ps"], (-1,)); x[0] = (x[0] + 1) % P; c.sent["ps"] = enc(x)


LONG = p0 * (2**62 // p0)      # two phases of this size pass E2 on the sums of two parties, if the cheater sends no mask ym
CUT = ((4, 6), (5, 7))      # the two pieces of pair 2, which are the cut pairs 4 and 5


@functools.cache
def at_the_edge():
    """Four constant terms of lk, from the vectors A alone, that put the first coefficient of A_j^T lk A_j' near Q1/4 on both pieces."""
    A, w = World().mat("ct3", range(10), K, Q1)[0], 2**66
    sq = [(ew(A[j][IA], A[l][IB]) + ew(A[j][IB], A[l][IA]) * (IA != IB)[:, None])[:4, 0] % Q1 for j, l in CUT]
    b = [[w * (i == k) for k in range(4)] + [int(sq[0][i]), int(sq[1][i])] for i in range(4)] + [[0, 0, 0, 0, Q1, 0], [0, 0, 0, 0, 0, Q1]]
    dot = lambda x, y: sum(u * v for u, v in zip(x, y))

    def ortho():
        o = []
        for x in b:
            o.append([Fraction(u) - sum(dot(x, y) / dot(y, y) * y[i] for y in o) for i, u in enumerate(x)])
        return o
    k, o = 1, ortho()
    while k < 6:      # textbook LLL
        for y, z in reversed(list(zip(b[:k], o))):
            q = round(dot(b[k], z) / dot(z, z))
            b[k] = [u - q * v for u, v in zip(b[k], y)]
        if dot(o[k], o[k]) >= (Fraction(3, 4) - (dot(b[k], o[k - 1]) / dot(o[k - 1], o[k - 1])) ** 2) * dot(o[k - 1], o[k - 1]):
            k += 1
        else:
            b[k - 1], b[k], k = b[k], b[k - 1], max(k - 1, 1)
            o = ortho()
    rest = [0, 0, 0, 0, Q1 // 4, Q1 // 4]
    for x, y in reversed(list(zip(b, o))):
        q = round(dot(rest, y) / dot(y, y))
        rest = [u - q * v for u, v in zip(rest, x)]
    return [-x // w for x in rest[:4]]


def edge(net, wait=False, ms=None):
    """Party 1 has rank 0. The cheater takes sk = 0 and phases that are zero but for LONG in the right factor of both pieces, so the honest term is LONG times the honest phase, plus the mask,
    plus A_j^T lk A_j' on the cheater's lk, which puts the edge of a cell at zero. Gives the session and the two digits. With wait the coordinator ends a session whose digits agree."""
    def draws(a, c):
        c.v["sk"][:], c.nz[:], c.ym[0] = 0, 0, 0 * c.ym[0]
        c.nz[6, 0] = c.nz[7, 0] = LONG

    def key(a, c):
        c.v["lk"][:] = 0
        c.v["lk"][:4, 0] = at_the_edge()

    def reply_begin(a, s, common, private):
        a.got = [int(x) for x in a.msg("multiply", "cy", (-1, D))[4:6, 0]]
        if wait and a.got[0] == a.got[1]:
            common.clear()
    s = run(net, Adv(draws=draws, key=key, reply_begin=reply_begin), ms=ms)
    return s, s.net.adv.got


def signs(drop):
    """Twenty sessions. Each digit is the guess for the sign of one coefficient of an honest phase. Gives right guesses and guesses, in sessions that pass with exact products."""
    seen = []
    for k in range(20):
        s, got = edge(World(100 + k, drop))
        seen += [(got[i] == 1) == (s.ms[0].v["ph"][CUT[i][0]][0] > 0) for i in (0, 1)] if end(s) == "exact" else []
    return sum(seen), len(seen)


def orders(drop, want):
    """Where the two digits differ, the guess is that the piece with the digit 1 has the larger honest phase. The judge skips a session if the masks of both pieces lie beyond 2^112 on one side.
    Gives right guesses, guesses in sessions that pass with exact products, sessions run, sessions in all, the mean distance of the two cross terms over the width of a mask,
    and whether the skip is sound in the sessions run: it read the masks that the party formed, and all cross terms lie within 2^112."""
    net, a, seen, ran, tried, far, sound = World(200, drop), 2.0**-112 * np.array(weights(45), float), [], 0, 0, [], True
    while len(seen) < want:
        ms = members(net)
        h = ms[0]
        row = D * h.places()[1]
        while True:
            tried += 1
            h.st = h.fresh(64)
            h.nonce = Hs("nonce", h.st, "batch")
            h.sid = Hs("sid", "batch", [x.nonce for x in ms])
            x, y = np.rint(13.2 * normals(row + 1, 45, h.dk(3), "pm", 2)[[0, row]]) @ a
            if min(x, y) < 1 and max(x, y) > -1:
                break
        net.refused.clear(), net.memo.clear()
        s, got = edge(net, True, ms)
        ran += 1
        if got:
            far += [LONG * abs(z) * 2.0**-112 for z in h.v["ph"][4] - h.v["ph"][5]]
            sound &= abs(h.pm[4, 0] * 2.0**-112 - x) + abs(h.pm[5, 0] * 2.0**-112 - y) < 1e-6 and LONG * top(h.v["ph"][4:6]) < 2**112
        if end(s) == "exact":
            seen.append((got[0] == 1) == (h.v["ph"][4][0] > h.v["ph"][5][0]))
    return sum(seen), len(seen), ran, tried, np.mean(far) / (13.2 * np.linalg.norm(a)), sound


if __name__ == "__main__":
    results = []

    def check(name, ok):
        results.append(bool(ok))
        print("ok  " if ok else "FAIL", name, flush=True)

    check("honest runs among 2, 3 and 5 parties, on both sets of constants, pass the final check with exact products",
          all(honest_run(*x) for x in (((1, 2), "short", 256), ((1, 2, 3), "long", 256), ((1, 2, 4, 5, 7), "short", 200))))
    for text, adv, tries, rest, also in (
            ("a false carry from the coordinator, on a product that an opening reads", lambda: flip(2), 2, None, ""),
            ("a false digit from a cheater beside a true Decode", lambda: Adv(leaves_begin=digit), 8, "exact", "; the others move no carry and end with exact products"),
            ("a false share of an opened slot from a cheater beside a true Decode", lambda: Adv(leaves_begin=share), 8, "C7", "; C7 refuses the others, whose square has no root"),
            ("false squares in the reply, four times the true ones", lambda: Adv(reply_begin=four_times), 2, None, "")):
        ends = [tuple(end(run(World(k, drop), adv())) for drop in ((), ["E7 sum"])) for k in range(1, tries + 1)]
        hits = ends.count(("E7 sum", "false"))
        check("%s: a false value passes without the sum of E7 in %d of %d sessions, and the sum refuses each of these%s" % (text, hits, tries, also), hits and hits + ends.count((rest, rest)) == tries)
    check("the same false carry to the second of two honest parties: a false value passes without the sum of E7, and the sum refuses it",
          [end(run(World(2, drop), flip(2, 3), (1, 2, 3), (2,))) for drop in ((), ["E7 sum"])] == ["E7 sum", "false"])
    s = run(World(2), flip(2, mend=True))
    check("under all rules a false carry that the coordinator takes out of each opening passes, all opened values are true, and the shares of one piece stay shifted by Q1", shifted_on(s, (s.lay.cts + 2) * N0 + np.arange(D)))
    s = run(World(2), flip(2, 3, mend=True), (1, 2, 3), (2,))
    check("the same at the second of two honest parties", shifted_on(s, (s.lay.cts + 2) * N0 + np.arange(D)))
    s = run(World(3), flip(0))
    check("under all rules a false carry on the pair of a MAC, which no opening reads, passes and shifts 256 kept products by Q1", shifted_on(s, s.lay.mac))
    s = run(World(4), flip(1, 2), (1, 2, 3), (3,), "long", 768, 1)
    check("the same at the second of two honest parties, on the second pair of MACs", shifted_on(s, s.lay.mac[N0:]))
    s = run(World(4), flip(1, 2, piece=1), (1, 2, 3), (3,), count=200)
    check("a false carry on a piece of a square with 144 opened slots passes too, and shifts only its 112 empty slots", shifted_on(s, (s.lay.cts + 1) * N0 + np.arange(400, N0)))
    check("a carry out of range is refused by the range, by the sum of E7 if the range is dropped, and passes as a false value only if both are dropped",
          [end(run(World(5, drop), flip(2, by=9))) for drop in ((), ["E7 sum"], ["range of a carry"], ["range of a carry", "E7 sum"])] == ["range of a carry"] * 2 + ["E7 sum", "false"])
    even = lambda right, n: n >= 36 and 0.3 * n <= right <= 0.7 * n
    gone, kept = signs(["mask"]), signs(())
    check("with no mask pm a digit shows the sign of an honest phase in a run that passes: right in %d of %d guesses, and in %d of %d under all rules" % (gone + kept), gone[0] == gone[1] >= 36 and even(*kept))
    gone, kept = orders(["places of pm"], 12), orders((), 40)
    check("with one mask for both pieces two digits that differ show for certain which honest phase is larger, in a run that passes: right in %d of %d guesses, and in %d of %d under all rules" % (gone[:2] + kept[:2]),
          gone[0] == gone[1] and even(*kept[:2]) and gone[5] and kept[5])
    print("     by the widths a mask falls between the two edges with chance 2^%.1f; with one mask the digits differ only then, and under all rules they differ in about half of the sessions, where the guess keeps a bias of this size"
          % math.log2(gone[4] / math.sqrt(2 * math.pi)))
    print("     in this draw the guesses took %d sessions with one mask, of which %d ran, and %d under all rules, of which %d ran" % (gone[3], gone[2], kept[3], kept[2]))
    check("control: a coordinator that divides by 2 among three parties ends the run at the range of a carry", end(run(World(7), Adv(), (1, 2, 3), (), cells=2)) == "range of a carry")
    print("%d of %d checks hold" % (sum(results), len(results)))
    sys.exit(0 if all(results) else 1)
