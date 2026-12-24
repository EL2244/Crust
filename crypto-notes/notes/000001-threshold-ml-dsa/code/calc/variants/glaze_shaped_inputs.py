"""Glaze with a widened latent as messages, with the tests of Tables A and B of proofs/glaze-shaped.md and the moves of its Table C.

Run: python3 glaze_shaped_inputs.py   (three to seven minutes)
A lying coordinator plays beside T - 1 cheaters at 2 of 2 and 3 of 3, on small rows with a widening near 0.45. Each move must fail under all rules and work with the rules of its row dropped.
Real: dealer, hosts and signers take messages, and keys, nonces, scores and masked responses are numbers. Honest runs also sign at full size on the row for 8 of 8, for a stock verifier.
Ideal: the engine, the toss, the link, the argument and the rounds of Rime's key generation. The key check runs in real numbers and kappa is not rounded.
The score reads C_t in units, eight shells stand for 63, one rotation serves a pool, and the exponential has no comb. On the small rows a response holds all four polynomials.
"""
from itertools import combinations

from _glaze_shaped import *

W, PL, LI, CE = (lambda T, w=w: ROWS[w, T] for w in ("wide", "plain", "listed", "centred"))


def play(body, *a, sizes=(2, 3)):
    def run(net, T):
        try:
            return body(net, T, tuple(range(2, T + 1)), *a)
        except Stop:
            return False
    return [lambda net, T=T: run(net, T) for T in sizes]


def low(net, T, C, how):
    """Numbers of no row: a level of zero, from the dealer's caller, in a description or in a request."""
    free = W(T) | dict(level=0)
    K = Group(net, T, C, [W(T)])
    if how == "made":
        K.generate(free).recover()
    else:
        K.deal(free if how == "dealt" else W(T), build=[W(T)])
    for _ in range(4):
        list(Pool(K, **(dict(start=dict(level=0)) if how == "request" else {})).sign())
    return outside(net, W(T))


def keyed(net, T, C, how):
    K = Group(net, T, C, [W(T)] if how == "name" else None)
    if how == "name":      # a deal on Glaze's row, and holders whose build has the widened row of this size
        K.deal(PL(T), serve=W(T))
    elif how in ("later", "move", "store"):      # the same after a change of the build, on a call that names the row, or in a changed store
        K.deal(PL(T), serve=W(T))
        how == "later" and setattr(K.p[1], "build", [W(T)])
        how == "store" and K.p[1].store["entry"].update(row=W(T))
        how != "move" and (K.p[1].restart(), K.ask("load", lambda j: {}, [1]))
        how == "move" and K.ask("move", lambda j: dict(row=W(T), how="keep"), [1])
        [K.p[c].key.update(row=W(T)) for c in C]
    elif how == "made":
        K.generate(W(T)).recover()
    else:
        K.deal(dict(control=PL, listed=LI).get(how, W)(T))
    return K


def small(net, T, C, how):
    """A release on a kappa that is too small for the t of the pool."""
    return bool(released(keyed(net, T, C, how), 1)) and thin(net)


def barred(net, T, C):
    """An honest deal under a list, which the honest holder refuses."""
    try:
        Group(net, T, C).deal(LI(T))
    except Stop:
        return (1, "take", "equal kappa") in net.refused


def fault(net, T, C):
    """A later build holds the widened row under the number of the row that it changes. The sound key fails a test on secret values at its next load."""
    K = Group(net, T, C).deal(CE(T))
    K.p[1].build = [LI(T) | dict(number=LI(T)["number"] if K.p[1].forms("own number") else T)]
    K.p[1].restart()
    return K.p[1].load() is None and net.refused[-1][2] in ("check", "equal kappa")


def line(net, T, C, how):
    """Three hundred releases, or opened nonces, give the line of the honest rest."""
    K = keyed(net, T, C, how)
    if how in ("audit", "control"):
        out = []
        while len(out) < 300:
            L = Pool(K, 2)
            for L.b in range(2):
                L.turn("commit")
                out += L.turn("audit", [1])[1]
        return shows(net, K, out)
    plain = dict(m1=0, C=PL(T)["C"])
    copy = dict(score=dict(score=plain, prove=plain), commit=dict(commit=dict(m1=0))).get(how, {})
    return shows(net, K, released(K, **copy))


def verdicts(net, T, C, how):
    """24 keys in use. The adversary says for each whether the honest rest passes a second check."""
    a, out = net.alg, net.told
    while len(out) < 24:
        K, second = Group(net, T, C), W(T)
        if how == "move":
            seen = K.deal(PL(T)).p[1].move(row=W(T), how="check")
        elif how == "seed":      # the source of the dealer repeats, and the second deal stands or not
            seed = net.rng.bytes(32)
            try:
                K.deal(PL(T), seed)
            except Stop:
                continue
            if any(a.check(K.p[c].key["share"], W(T), a.t(2), W(T)["D0"]) is None for c in C):
                continue
            seen = Dealer(net, 0).deal(row=W(T), seed=seed)
        elif how == "number":      # a later build holds the widened row under the number of the row that it changes
            K.deal(CE(T))
            K.p[1].build = [LI(T) | dict(number=LI(T)["number"] if K.p[1].forms("own number") else T)]
            K.p[1].restart()
            seen = K.p[1].load()
        else:      # a later build or another platform has another check, or a build reads a description of Glaze's form as one of this form
            K.generate(PL(T) if how == "suite" else W(T)).recover()
            K.p[1].program, K.p[1].platform, K.p[1].build = int(how == "programs"), int(how == "platform"), [W(T)]
            second = W(T) | dict(D0=W(T)["D0"] + 0.1 * (how != "suite"))
            K.p[1].restart()
            seen = K.p[1].recover(desc=K.desc, coin=K.coin, images=K.images, pair=K.pairs[1])
        out.append((seen is not None, a.check(K.truth, second, a.t(2), second["D0"]) is not None))
    return all(x == y for x, y in out) and len(set(out)) == 2


def lost(net, T, C):
    """A build with another sampler makes the key, and the party comes back on the build that the description names."""
    K = Group(net, T, C)
    K.p[1].program = 2
    K.generate(W(T)).recover()
    K.p[1].program = 0
    K.p[1].restart()
    return K.p[1].recover(desc=K.desc, coin=K.coin, images=K.images, pair=K.pairs[1]) is None


def dropped(net, T, C):
    K = Group(net, T, C).deal(W(T))
    K.p[1].drop(), K.p[1].restart()
    return K.p[1].load() is None


def dead(net, T, C):
    """A description for T + 1 parties with the numbers for T. The key is made and recovered, and no honest party starts a pool on any set."""
    K = Group(net, T + 1, (T + 1,)).generate(W(T)).recover()
    return all(K.p[j].start(S=S, B=1) is None for size in K.p for S in combinations(K.p, size) for j in net.good)


def failed(net, T, C):
    for _ in range(30):
        try:
            K = Group(net, T, C).generate(W(T)).recover()
            if net.alg.check(K.truth, W(T), net.alg.t(2), W(T)["D0"]) is None:
                return bool(released(K, 1))
        except Stop:
            pass


def false(net, T, C, how):
    """A cheater lists a score that lifts the sum into the window, and proves it on other numbers or on a second radius."""
    def lie(L, k, scores, gap):
        a, out = net.alg, {}
        for c in C:
            r = L.mine(c)
            x, w = r["blocks"][L.b], r["row"]
            x.update(k=k, at="used")
            leaf, rad, more = r["list"][c][L.b * w["K"] + k], round(x["rho"][k] * 2 ** a.s), {}
            two = rad
            if c == C[0]:
                scores[c] = (scores[c] + gap) % a.P
                more = dict(m1=dict(m1=w["m1"] - 1), C=dict(C=w["C"] + gap), slack=dict(slack=gap + w["slack"])).get(how, {})
                if how == "m1":
                    scores[c] = (scores[c] - gap + rad * rad) % a.P
                    if not inside(w, sum(scores.values()), a.P):
                        return None
                if how == "b":
                    more = dict(B=2 * w["B"])
                    n1 = [net.range(leaf, dict(toss=r["toss"], c=x["c"][k][3], B=y, m0=w["m0"]))[1] for y in (w["B"], more["B"])]
                    scores[c] = (scores[c] - gap + rad * (n1[0] - n1[1])) % a.P
                    if not inside(w, sum(scores.values()), a.P):
                        return None
                if how == "plain":
                    more = dict(m1=0, C=round(-w["B"] ** 2 / 2 / a.unit))
                    shell, n1, E = net.range(leaf, dict(toss=r["toss"], c=x["c"][k][3], B=w["B"], m0=w["m0"]))
                    rad = two = min(range(a.low[shell], a.high[shell] + 1), key=lambda q: abs(mid(scores[c] - E - more["C"] + q * n1, a.P)))
                    scores[c] = (E + more["C"] - rad * n1) % a.P
                    if not inside(w, sum(scores.values()), a.P):
                        return None
                if how == "radius":
                    q = np.arange(a.P // 2)
                    two = int(abs(mid(w["m1"] * (q * q % a.P - rad * rad) + gap, a.P)).argmin())
            out[c] = (leaf, rad, two, more, r, x, w)
        return {c: dict(token=net.argue(leaf, K.p[c].statement(r, x, c, scores[c], w | more), rad, two) or ZERO, **({} if how == "plain" else more)) for c, (leaf, rad, two, more, r, x, w) in out.items()}
    K = Group(net, T, C).deal(W(T))
    for _ in range(12):
        try:
            list(Pool(K, lie=lie).sign())
        except Stop:
            pass
        if outside(net, W(T)):
            return True


def honest(net, T, C, how):
    K = Group(net, T, C)
    K.generate(W(T)).recover() if how == "made" else K.deal(dict(dealt=W, listed=LI)[how](T))
    [p.restart() for p in K.p.values()]
    K.recover() if how == "made" else K.ask("load", lambda j: {})
    return not shows(net, K, released(K, 300 if T == 2 else 40)) and not outside(net, W(T)) and not thin(net) and not net.refused


two = dict(sizes=(2, 2))
THIN = (("all numbers, V1", "all numbers at a taking, with (V1), against a deal on Glaze's row", "name"), ("numbers at load, V1", "all numbers at a load, with (V1), against a later build", "later"),
        ("no move, V1", "no widened row for a key of Glaze's, with (V1)", "move"), ("tag numbers", "the tag covers the numbers, against a changed store", "store"),
        ("t in check", "t in the key check", ""), ("t in made check", "t in the check under key generation", "made"),
        ("t at a load, equal kappa", "t in the check at a taking and a load under a list, with the comparison of kappa", "listed"), ("t in check, t at a load", "t in the check under a list, at dealer and holder", "listed"))
SECOND = (("no move", "move"), ("numbers in seed", "seed"), ("suite, numbers at load", "suite"), ("own number, numbers at load, record in digest, equal kappa", "number"), ("programs", "programs"), ("platform", "platform"))
TABLE = (("row at dealer, row", "a row of the build, at dealer and holders: a release outside the window", play(low, "dealt")), ("row", "the same in a description", play(low, "made")),
         ("numbers at start, V1", "no number from a request, with the comparison in (V1): the same", play(low, "request")),
         *((rule, text + ": a release at v_j under omega^2", play(small, how)) for rule, text, how in THIN),
         ("t at a load", "t in the check at a taking and a load, with no other rule: an honest key under a list is refused", play(barred)),
         ("no move", "no widened row for a key of Glaze's, on a second check: verdicts", play(verdicts, "move")),
         ("t in centre", "t in the centre: the line of the rest", play(line, "", **two)),
         ("t in covariance", "t in the covariance: the same", play(line, "", **two)),
         ("square in score, square in relation", "the square, in score and relation: the same", play(line, "", **two)),
         ("pool keeps", "a pool keeps its numbers: the same", play(line, "score", **two) + play(line, "commit", **two)),
         ("kind", "no call opens a nonce: the same", play(line, "audit", **two)),
         ("numbers in seed", "the numbers in the seed of a deal, under a repeated seed: verdicts", play(verdicts, "seed")),
         ("programs", "the name of the programs: verdicts, and a failed Recover", play(verdicts, "programs") + play(lost)),
         ("platform", "the platform in this name: verdicts", play(verdicts, "platform")), ("head", "T and N of the head: a key on which no set starts a pool", play(dead, sizes=(2, 2))),
         ("caller", "no drop on the word of the coordinator: the key is lost", play(dropped)),
         ("suite, numbers at load", "the suite, with the numbers at Recover: verdicts", play(verdicts, "suite")),
         ("own number, numbers at load, record in digest, equal kappa", "a number of its own in a list, with the record at a load and in the digest, and the comparison of kappa: verdicts", play(verdicts, "number")),
         ("own number, numbers at load, record in digest", "the number, and the record at a load and in the digest: a sound key meets a fault at a load", play(fault)),
         ("redraw, V9", "the redraw, with Rime's (V9): a release on a piece that failed", play(failed)),
         *((rule, text + ": a release outside the window", play(false, how)) for rule, text, how in (
             ("b formed", "b from the pool", "b"), ("m1 formed", "m1 from the pool", "m1"), ("C formed", "C_t from the pool", "C"), ("slack formed", "the slack from the pool", "slack"),
             ("one relation", "no proof on Glaze's relation", "plain"), ("one radius", "one radius", "radius"))))
LIST = ("own number", "numbers at load", "record in digest", "equal kappa")
IDLE = (("row at dealer", "the row at the dealer alone", play(low, "dealt")), ("row", "the row at the holders of a deal alone", play(low, "dealt")),
        ("numbers at start", "numbers from the build at the start alone", play(low, "request")), ("all numbers", "all numbers at a taking alone, against a release", play(small, "name")),
        ("numbers at load", "all numbers at a load alone, against a later build", play(small, "later")), ("no move", "the bar on a widened row alone, against a release on the kappa of Glaze's row", play(small, "move")),
        ("V1", "the comparison in (V1) alone", play(low, "request") + [p for how in ("name", "later", "move") for p in play(small, how)]),
        ("square in score", "the square in the score alone", play(line, "", sizes=(2,))), ("square in relation", "the square in the relation alone", play(line, "", sizes=(2,))), ("suite", "the suite alone", play(verdicts, "suite")),
        ("numbers at load", "the numbers at Recover alone, against verdicts", play(verdicts, "suite")), ("equal kappa", "the comparison of kappa alone", play(small, "listed")),
        *((x, "three of four rules on a list, against verdicts (%s)" % x, play(verdicts, "number")) for x in map(", ".join, combinations(LIST, 3))),
        *((x, "two of three rules on a list, against the fault (%s)" % x, play(fault)) for x in map(", ".join, combinations(LIST[:3], 2))),
        ("redraw", "the redraw alone", play(failed)), ("V9", "Rime's (V9) alone", play(failed)))

if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
    controls(check, TABLE, IDLE, [p for how in ("dealt", "made", "listed") for p in play(honest, how)], World)
    check("control: opened nonces of Glaze's form show no line", not any(p(World(i, ("kind",))) for i, p in enumerate(play(line, "control", **two))))
    got = [(p(net), len(net.answers) >= 300 and thin(net)) for rule, _, how in THIN for p in play(line, how, sizes=(2,)) for net in [World(0, rule.split(", "))]]
    check("control: 300 releases at v_j under omega^2 show the line in %d of %d runs" % (sum(x for x, _ in got), len(got)), set(got) == {(False, True)})
    kept = {k: r["D0"] for k, r in ROWS.items()}
    [r.update(D0=PL(2)["D0"]) for r in ROWS.values()]
    got = [(p(net), net.told == [(True, True)] * 24) for rule, how in SECOND for i, p in enumerate(play(verdicts, how)) for net in [World(i, rule.split(", "))]]
    check("control: with one D0 on all rows, each rest passes the second check, and verdicts show in %d of %d plays" % (sum(x for x, _ in got), len(got)), set(got) == {(False, True)})
    [r.update(D0=kept[k]) for k, r in ROWS.items()]
    plain = [91, 103, 110, 119, 125, 136, 152, 157, 89, 104, 116, 126, 132.7, 153.3, 103.2, 71.5, 80.6, 55.0]
    wide = [(9123, 397), (10308, 406), (11008, 400), (11909, 403), (12509, 394), (13610, 382), (15211, 389), (15711, 383), (8905, 299), (10406, 277), (11606, 258), (12606, 243),
            (13278, 337), (15339, 330), (10325, 222), (7155, 181), (8063, 174), (5504, 118)]
    got, top = [follow(*x) for x in wide], ceil(chi.isf(2.0 ** -78, 257) * 1024)
    real = [(128.5 * log(1 + t) - B * B / 2 / (1 + t)) / Full.unit for (_, m1), (*_, B) in zip(wide, got) for t in [2 ** 21 * Full.unit * m1]]
    check("Follow on 18 rows: the m0 of Glaze's form, b under 2^16, C_t within a unit of its value in doubles, and m1 r^2 under 0.015 P",
          all(m0 == ceil(70.2 * x / 1000) and b < 2 ** 16 and abs(C - y) <= 1 and m1 * top ** 2 < 0.015 * Full.P for x, (m0, b, C, _), y, (_, m1) in zip(plain, got, real, wide)))
    for how in ("dealt", "made"):
        net = World(3, full=True)
        m0, b, C, B = follow(8905, 299)
        r = row(net.alg, ("full", 8), "wide", 8, (115000, 20500), 299, B, 0.016, 2.350, 13, 11, 2153347916, m0, C)
        K = Group(net, 8, (), [r])
        K.deal(r, build=[r]) if how == "dealt" else K.generate(r).recover()
        a, key, count = net.alg.v, K.p[1].key["pub"], dict(calls=0, signed=0, verified=0, forged=0, short=0)
        while count["signed"] < 6:
            msg = net.rng.bytes(8)
            for c, z, _, _ in Pool(K, 3).sign(msg):
                z = [x.ravel() for x in z.values()]
                sig = a.combine(key, c, z)
                for name, add in dict(calls=1, signed=sig, verified=sig and a.ml.stock_verify(a.ps, key["pk"], b"", msg, sig), forged=sig and a.ml.stock_verify(a.ps, key["pk"], b"", msg + b"x", sig), short=a.combine(key, c, z[1:])).items():
                    count[name] += bool(add)
        check("full size at 8 of 8, %s key: %s" % (how, count), count["verified"] == count["signed"] and count["forged"] == count["short"] == 0 and not net.refused)
