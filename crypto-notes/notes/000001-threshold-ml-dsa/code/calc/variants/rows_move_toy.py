"""The least move of a key of Frazil: rows, set-ups that open whole, and loads (proofs/key-moves-by-rows.md).

Run:  python3 rows_move_toy.py   (under ten minutes)

Part 1 moves a key at full size and signs for a stock verifier. Part 2 plays cheaters beside an honest coordinator. Part 3 searches orders of events.
Part 4 plays 78 moves that must fail under all rules. 64 work with one rule dropped, and 14 with two or three rules dropped together, which must fail while any one of these is kept. It has twelve more checks: eight drops with no play found, one on the choice of the places that open a set-up, two on copies under all rules, and one on padded loads.
The KEM, links, key generation and batches of the signer are ideal, and so are signatures outside part 1. SHAKE256 stands for all hashes, and those of the move read an array of small values through its SHA-256 digest. Where a judge asks whether the key shows, values are linear forms, Verdict is ideal and the key has one value unless the play names more.
"""
import sys
from itertools import product

import _moulin_tables_points as FP
import _rows_move_inputs as IN
import _rows_move_plays as PL
import _rows_move_search as SE
from _rows_move_lead import *

bad, KEY = [], FP.Key(np.random.default_rng(77))
VALUES = dict(s1r=KEY.s[:1280] % 2 ** 18, s2r=KEY.s[1280:] % 2 ** 17, s1q=KEY.s[:1280] % Q, gam=KEY.gam.astype(object) % P)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Loaded(FP.World):
    """The world of the Frazil toy on a working key. The values e_u and e_Gamma come from its points."""

    def __init__(W, form, K, kid):
        who = tuple(j for j in K.all if kid in K.p[j].work)
        x = {j: K.p[j].sets[K.p[j].work[kid]["su"]] for j in who}
        d = x[who[0]]["y"]["d"]
        W.rng, W.form, W.M, W.f, W.T, W.drop, W.j, W.all = K.net.rng, form, len(who), d, 2 * d + 1, set(), None, who
        W.C, W.K, W.lanes, W.truth, W.rid, W.count, W.off = FP.Consts(form, d, d + 2, 2 * d + 1, len(x[who[0]]["y"]["fam"])), KEY, lanes(K.p[who[0]], x[who[0]]), {}, W.rng.bytes(16), 0, 0
        W.seeds, W.pair = {U: k for j in who for U, k in x[j]["keys"].items()}, {(j, l): x[j]["pair"][l] for j, l in combinations(who, 2)}
        W.lanes_p, W.p, W.ring = [FP.ceil(256 / FP.log2(p)) for p in getattr(W.C, "primes", ())], {}, {}
        for j in who:
            pts = K.p[j].work[kid]["pts"]
            W.p[j] = FP.Party(W, j, False, [v[:, 0] for v in pts["s1q"]], pts["gam"][0][:, 0] * W.C.g % P)
            W.p[j].seeds, W.p[j].pair = dict(x[j]["keys"]), dict(x[j]["pair"])
            W.ring[j] = pts["s1r"][0] % 2 ** W.C.n, pts["s2r"][0] % 2 ** W.C.n2

    def panel(W, name, place, size): return tuple(sorted(W.all[(name[2] + place + i) % W.M] for i in range(size)))

    def new(W, kind):
        name = super().new(kind)
        if kind == "attempt":
            n, S, u, g = W.C.n, W.panel(name, 0, W.T), 0, 0
            for j in S:
                it, t = W.p[j].items[name], np.zeros((5, 256), np.int64)
                for x, s, c in ((it["x1"], W.ring[j][0], 1), (it["x2"], W.ring[j][1], 2)):
                    for a, b in product(range(3), repeat=2):
                        t[a + b] += c * (FP.star(x[:, a], s[:, b] & 511) + (FP.star(x[:, a], s[:, b] >> 9) % 2 ** n << 9)) % 2 ** n
                u = u + FP.gmul(np.stack([t[0] - t[3], t[1] - t[3] - t[4], t[2] - t[4]], -1) % 2 ** n, FP.gweight(j, S, n), n)[:, 0]
                g = g + FP.lagrange(j, S, P) * W.p[j].gam
            e = (u - W.src(("r", name), 256, 2 ** n)) % 2 ** n
            W.off += int((e != W.p[S[0]].items[name]["eu"]).any()) + int(((g - W.C.g * KEY.gam.astype(object)) % P).any())
            for j in W.all:
                W.p[j].items[name].update(eu=e, eg=(g - W.src(("gamma", name), 128, P)) % P if W.form == 2 else None)
        return name


def signs(K, kid, form=3, count=2):
    """Signs on a working key. Gives False if its points miss e_u or Gamma at a panel."""
    W = Loaded(form, K, kid)
    c, sets = FP.Coordinator(W), list(combinations(W.all, W.T))
    pool = c.prepare(10)
    for i in range(count if W.off == 0 else 0):
        msg = b"block %d of term %d" % (i, K.epoch)
        for p in W.p.values():
            p.approved.add(msg)
        _, _, pool, _, _ = c.sign(sets[(3 * i + 1) % len(sets)], msg, pool, 3)
    return W.off == 0


def bent(K, kid, form, name, who):
    """The same test on a working key with one form shifted at these places."""
    true = {j: K.p[j].work[kid]["pts"][name] for j in who}
    for j in who:
        K.p[j].work[kid]["pts"][name] = [(v + K.S.ring[name].unit(len(v))) % K.S.ring[name].m for v in true[j]]
    out = signs(K, kid, form)
    for j in who:
        K.p[j].work[kid]["pts"][name] = true[j]
    return out


def alone(K, R, j, peers, drop):
    """Place j, which stores nothing, asks these peers only. Gives what it stores then, and keeps none of it."""
    rows, K.net.drop = dict(K.p[j].rows), drop
    repair(K.p[j], peers)
    out = "nothing" if not K.p[j].rows else "a true point" if list(K.p[j].rows) == [R] and PL.true(K, R, VALUES) else "a false point"
    K.p[j].rows, K.p[j].cells, K.p[j].sheets, K.net.drop = rows, {}, {}, set()
    return out


def part1():
    print("1. One key at full size, with ML-DSA-87 signatures")
    net = Net(Shape((1280, 1536, 1280, 128)), np.random.default_rng(1), real=True)
    true, turn = lambda K, R: PL.true(K, R, VALUES), PL.turn
    A = Com(net, 0, 4, 1, {2})
    kid = generate(A, setup(A)[0], VALUES)
    check("four places make a whole set-up and hold a generated key; two signatures", signs(A, kid))
    check("this test fails on a shift of Gamma or of s1, at all places or at one, in both forms", not any(bent(A, kid, form, name, who) for form in (3, 2) for name in ("gam", "s1r") for who in (A.all, (3,))))
    B = Com(net, 1, 7, 2, {1, 5})
    A.p[2].lie, B.p[5].lie = {"deal": {131}}, {"comb": True}
    R, n, out = reshare(A, B, kid, absent={128 + 6})
    check("rows go to seven, beside a false deal and a false sum and with one place absent: %d runs, out %s" % (n, sorted(out)), R and out == {2, 133} and true(B, R))
    for lie, rule, first in (("cell", "cell test", "nothing"), ("sheet", "sheet name", "a true point")):      # the false sheet comes with a true cell
        B.p[1].lie = {lie: True}
        got = [alone(B, R, 6, peers, drop) for peers, drop in (((1, 2, 3), set()), ((1, 2, 3, 4), set()), ((1, 2, 3), {rule}))]
        check("the absent place beside a false %s stores %s from the cheater and two honest places, %s with three, and %s with two and without the rule" % (lie, *got), got == [first, "a true point", "a false point"])
    B.p[1].lie = {"cell": True}
    turn(A, B)
    check("old places erase on claims after the turn, and the absent place repairs beside a false cell", all(A.p[j].gone for j in A.good) and R in B.p[6].rows and true(B, R))
    B.p[1].lie, B.p[5].lie = {"part": {3}, "bare": True}, {"entry": {4}}
    su, n, out = setup(B)
    kid = load(B, R, su)
    check("a whole set-up ends after %d runs without %s, the bare load follows, and five sign in three rounds" % (n, sorted(out)), out == {1, 5} and signs(B, kid))
    B.p[5].lie = {}
    repair(B.p[5])
    B.p[1].lie = {"bare": True}
    kid = load(B, R, setup(B)[0])
    check("a second whole set-up among all seven, a bare load beside a false point; two signatures in two rounds", signs(B, kid, 2))
    L = (2, 3, 4, 6, 7)
    kid = load_padded(B, R, setup(B, "own", L)[0], L)
    check("five of the seven on all their pairs, by the padded load; two signatures", signs(B, kid))
    C = Com(net, 2, 7, 2, {3, 6}, cover=PL.FANO)
    C.p[3].lie, B.p[1].lie = {"dispute": {2}}, {"offset": True}
    R2, n, out = reshare(B, C, R)
    turn(B, C)
    check("rows go on to seven new places, beside a false dispute and a false share of the offset: %d runs, out %s" % (n, sorted(out)), out == {1, 131} and true(C, R2) and all(R2 in C.p[j].rows for j in C.good) and all(B.p[j].gone for j in B.good))
    C.p[3].lie = {}
    repair(C.p[3])
    su = setup(C, "cover")[0]
    C.p[6].lie = {"term": True}
    none = load_padded(C, R2, su, C.all)
    C.p[6].lie = {}
    kid = load_padded(C, R2, su, C.all)
    check("on the lines of the Fano plane (d = 3) a false term fails the padded load, the next one passes, and all seven sign twice", none is None and signs(C, kid))
    D = Com(net, 3, 4, 1, {4})
    R3 = reshare(C, D, R2, to=(129, 130))[0]
    first = {j for j in D.all if R3 in D.p[j].rows}
    for p in C.p.values():
        p.restart()
    turn(C, D)
    kid = load(D, R3, setup(D)[0])
    check("back to four, of which two get the confirmations and the others repair; two signatures", first == {1, 2} and all(R3 in D.p[j].rows for j in D.good) and true(D, R3) and all(C.p[j].gone for j in C.good) and signs(D, kid))


if __name__ == "__main__":
    parts = sys.argv[1:] or "1234"
    if not set(parts) <= set("1234"):
        sys.exit("the parts are 1, 2, 3 and 4")
    for name, part in (("1", part1), ("2", lambda: PL.beside(check)), ("3", lambda: SE.run(check)), ("4", lambda: PL.controls(check, IN.table, IN.idle))):
        if name in parts:
            part()
    sys.exit(1 if bad else 0)
