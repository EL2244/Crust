#!/usr/bin/env python3
"""The late form of proofs/glaze-lasting-pool.md at the constants of its Table 3, with signatures for a stock ML-DSA-87 verifier.
Run: python3 lasting_whole_run.py   (from code/calc/variants; needs packages of ../requirements.txt, numba among them; about four minutes on one thread, 2.5 GB)

Random sets of 17 among 25 make coins from one store and sign in the early order with the late check and the plain proof. Samples, tests, products, openings, Check and responses are computed.
The store and the signing key are dealt, digits have 3 bits in place of 11, and commitments and proofs of scores are ideal. _lasting_full.py and _lasting_whole.py give the details.
Each move goes on from a copy of an honest session. Under all rules three honest parties judge it, and the named tests must refuse it.
Then it runs again with the named rules dropped, and its line says what it gains. The coordinator and one cheater read messages and the state of this cheater.
"""
import sys
from itertools import product
from math import erfc

import _lasting_whole as whole
from _lasting_whole import *
from _lasting_whole import _mldsa


class Late(Signer):
    """Two rules on how values are formed. All parties run one code, so the cheater forms them alike."""

    @step("links", "eps")
    def weigh_call(s, links, eps):
        """A kind of claims that is dropped stays out of the call of Check."""
        gone, check = [x for x in ("eps", "link", "lane") if "claims on " + x in s.net.drop], s.check
        size = dict(eps=LANES * (SRC + MASKS), link=LINK, lane=LANES)
        kept = [x not in gone for x in size for _ in range(size[x])]
        s.check = lambda group, forms, values, vw: check(group, *([y for y, z in zip(v, kept, strict=True) if z] for v in (forms, values)), vw)
        try:
            return Signer.weigh_call.__wrapped__(s, links, eps)
        finally:
            del s.check

    def accept(s, hand):
        """A message of Check may bring new differences for the fresh rows of its prover. They are dropped unread, unless masks are not bound at Upload."""
        if "masks at Upload" in s.net.drop:
            s.key = s.key | {j: s.keyed(j, *m[5], "rows") for j, m in hand.items() if len(m) > 5}
        super().accept({j: m[:5] for j, m in hand.items()})


whole.Signer = Late
ok = True
for name, sessions, goal in (("late 1024", 8, 5), ("late 256", 2, 1)):
    w, tally, last = world(name, 5), Counter(), None
    print(name, flush=True)
    for _ in range(sessions):
        x = honest(w, ("late", 19, 2, 2), tally)
        last = x if x.called is not None else last
    ok &= report(w, tally, goal) & bytes_agree(last)
    print("a false decoding in a session, from this deviation as a normal one: %.0e" % (3072 * erfc(1 / w[0].room["Decode, one deviation"] / sqrt(2))))
    if name == "late 256":
        break
    while x.called is None:
        x = honest(w, ("late", 19, 2, 2), Counter())
    three, cheat, group, f, sid = x.S[:3], x.S[-1], max(x.ready.p[x.S[0]].groups), x.f, x.p[x.S[0]].sid
    bits = lambda k: tuple(int(x.true[x.p[cheat].place["s", k, i]] < P // 2) for i in range(SRC))  # for the judge

    def signed(k, z, outside=True):
        """The judge: all 17 answer, the stock verifier accepts the signature, and the true total of attempt k misses the window."""
        total = x.coin(k)[0] + sum(w[0].theta[sid, j, k] for j in x.S)
        sig = z and len(z) == T and x.sign(k, list(z.values()))
        return bool(sig) and not (outside and inside(total)) and _mldsa.stock_verify(ps, w[2].pk, b"", x.msg, sig)

    def false_leaf(judge):
        """The cheater's leaves hold its shares plus 3 nat, a constant that reads no toss and no coin. It sends the scores and the share of the link that fit these leaves."""
        y, by, kept = x.ready.branch({}, judge), round(3 * NAT), w[0].nodes[sid, cheat]
        p = y.p[cheat]
        p.e, p.scores = ({k: (v + by) % P for k, v in t.items()} for t in (p.e, p.scores))
        total = lambda k: p.known[k][MASKS] + sum(y.o[k].values())
        k = next(k for k in y.o if inside(total(k) + by) and not inside(total(k)))
        y.o[k][cheat], w[0].nodes[sid, cheat] = p.scores[k], (p.e, kept[1])
        z = y.call(k, group)
        w[0].nodes[sid, cheat] = kept
        return z and (k, z)

    def guessed(judge):
        """A true coin in the window. One difference moves so that the square under it stays just if a guessed sign is right. Both guesses run on two sources, each on a copy of its own."""
        out = {}
        for i, bit in product((0, CHAIN), (0, 1)):
            y = x.ready.branch({}, judge)
            y.lies["eps"] = lambda v: bump(i, (2 - 4 * bit) * y.p[cheat].made[0]["h"][i] * root(y.p[cheat].sqv[x.called][i]), P)(v)
            out[i, bit] = y.call(x.called, group)
        return any(out.values()) and out

    def late_masks(judge):
        """The last opening of attempt 1 moves into the window. The cheater forms the lanes of Check, moves its masks Y by the gap of each lane, and hands over new differences for its fresh rows."""
        y, error = x.saved.branch({}, judge), []
        p = y.p[cheat]

        def sums(v):
            names = list(p.wait)
            if (1, MASKS) in names:
                error.append(LEVEL + 9 - sum(y.o[1].values()) - v[names.index((1, MASKS))])
                v = bump(names.index((1, MASKS)), error[0], P)(v)
            return v
        y.lies["sums"] = sums
        y.program()
        got = y.each("prove", k=1, group=0, scores=y.o[1], cells=y.cells[1])
        links, eps, trial = {j: m["link"] for j, m in got.items()}, sum(m["eps"] for m in got.values()) % P, y.branch({}, [])
        trial.p[cheat].call = dict(p.call)
        trial.p[cheat].weigh_call(links=links, eps=eps)
        chi = obj(small(5 * (len(eps) + LINK + LANES), trial.p[cheat].ck)).reshape(5, -1)
        gap, new, p.fresh_rows, p.corrupt = cen(chi[:, -LANES:].dot(obj(m["psi"][MASKS] for m in p.made)) * error[0], P), {}, dict(p.fresh_rows), True
        for h, (vals, rows, tag, cov) in p.fresh_rows.items():
            vals = (vals - np.concatenate([obj([0] * f.m), gap, obj([0] * (len(vals) - f.m - 5))])) % f.Q
            p.fresh_rows[h], new[h] = (vals, f.rows(vals), tag, cov), ((x.up[cheat]["hand"][h][0] + f.rows(vals) - rows) % f.Q, x.up[cheat]["hand"][h][1])
        got = y.each("weigh_call", links=links, eps=eps)
        got[cheat] = {h: (*m, new[h]) for h, m in got[cheat].items()}
        return y.each("answer", judge, hand=y.handed(got), links=None)

    def moved(tagged, marked):
        """One residue of a message of Check moves. It gives False if the three judges mark as named, and else their marks."""
        def lie(got):
            new = {h: (bump(0, 1, f.Q)(m[0]), *m[1:4]) for h, m in got[cheat].items()}
            return {**got, cheat: {h: (*m, y.p[cheat].tag(cheat, h, "check", y.p[cheat].ck, *m) if tagged else got[cheat][h][4]) for h, m in new.items()}}
        y = x.ready.branch({"check": lie}, three)
        z, marks = y.call(x.called, group), [y.p[h].marks for h in three]
        return z or marks != [marked] * 3 and marks

    def weighed_twice(lie):
        y = x.ready.branch({}, three)
        got = y.each("prove", k=x.called, group=group, scores=y.o[x.called], cells=y.cells[x.called])
        links, eps = {j: m["link"] for j, m in got.items()}, sum(m["eps"] for m in got.values()) % P
        first, hand = y.each("weigh_call", **lie(links, eps)), y.each("weigh_call", links=links, eps=eps)
        return first or hand and y.each("answer", three, hand=y.handed(hand), links=None)

    def proved(calls):
        """Prove runs on each pair of attempt and group, after the cheater has moved its score into the window. It gives what each call shows: replies, and the lanes that the view fixes."""
        y, out = x.ready.branch({}), []
        if 1 not in y.p[cheat].state:
            y.scored(1, x.msg)
        for k, g in calls:
            move_score(y, k, y.p[cheat].known[k][MASKS])
            got = y.each("prove", k=k, group=g, scores=y.o[k], cells=y.cells[k])
            if not got:
                return None
            out.append((k, got, y.p[cheat].made))
        return y, out

    def both_scores(_):
        """Two shares of a link on one mu are four equations on two shares of coins. It gives the number of honest scores that are read right."""
        seen = proved([(1, 0), (2, 1)])
        if not seen:
            return None
        y, ((a, one, _), (b, two, _)) = seen
        (u, v), (r, t), right = y.p[cheat].lw[a][:2], y.p[cheat].lw[b][:2], 0
        for j in x.S[:-1]:
            d = [s - t_ for s, t_ in zip(two[j]["link"], one[j]["link"])]
            for k, e in ((a, d[0] * t - d[1] * r), (b, d[0] * v - d[1] * u)):
                right += (y.o[k][j] - e * pow(int(r * v - t * u), -1, P) - w[0].theta[sid, j, k]) % P == 0
        return right

    def both_signs(_):
        """A spare slot under a source of each coin gives both signs. Other signs are listed, and both coins must give the same spare slots. It gives the lists of signs that fit."""
        seen = proved([(1, 0), (x.task[1] + 1, 0)])
        if not seen:
            return None
        p, calls = seen[0].p[cheat], [(k, (sum(m["eps"] for m in got.values()) % P).reshape(LANES, -1), made) for k, got, made in seen[1]]
        (a, es, one), (b, fs, two) = calls
        found = {a: {}, b: {}}
        for l in range(LANES):
            for i, j, r, t in product(range(SRC), range(SRC), (1, -1), (1, -1)):
                if one[l]["place"][i] == two[l]["place"][j] and (one[l]["h"][i] * r * root(p.sqv[a][i]) - two[l]["h"][j] * t * root(p.sqv[b][j]) - es[l][i] + fs[l][j]) % P == 0:
                    found[a][i], found[b][j] = int(r == 1), int(t == 1)
        slots = []
        for k, eps, made in calls:
            forms, out = prog.coin(k, CHAIN, POINTS, True, p.sqv[k], p.known[k]), {}
            for guess in product(*[(found[k][i],) if i in found[k] else (0, 1) for i in range(SRC)]):
                v = {("s", k, i): root(p.sqv[k][i]) * (2 * bit - 1) % P for i, bit in enumerate(guess)}
                for j in range(MASKS):
                    v["m", k, j] = (sum(c * (1 if z is None else v[z[1]] ** 2 if z[0] == "sq" else v[z]) for z, c in forms[j].items() if z != ("m", k, j)) - p.known[k][j]) % P
                out[tuple(sorted((at, int(h * z - e) % P) for at, h, z, e in zip(made[0]["place"], made[0]["h"], v.values(), eps[0])))] = guess
            slots.append(out)
        return [(slots[0][z], slots[1][z]) for z in slots[0] if z in slots[1]] or True

    ok &= signed(x.called, x.ready.branch({}).call(x.called, group), False) and 1 not in x.ready.passing(0)
    print("ok  " if ok else "FAIL", "a copy with no change signs, and attempt 1, which the moves on openings and scores call, lies outside the window")
    release, shares, on = ("all 17 answer outside the window, and the stock verifier accepts", lambda z: signed(1, z)), ("product shares leave", bool), ("the three judges answer", bool)
    for text, play, rules, drop, (gain, won) in (
            ("a sum of samples shifted by more than X_0", lambda who: shifted_sum(x, three, False, 9), ["K4"], ["K4"], shares),
            ("the same with its true projection", lambda who: shifted_sum(x, three, True, 9), ["K3"], ["K3"], shares),
            ("a false last opening of the called coin", lambda who: void(x, who), ["K9 class"], ["claims on lane"], release),
            ("a moved score and no other lie", lambda who: void(x, who, score=True), ["proofs"], ["proofs"], release),
            ("a false opening in the first round, beside this score", lambda who: void(x, who, opening=0, score=True), ["K9 class"], ["claims on lane", "proofs"], release),
            ("a false hidden slot, beside this score", lambda who: void(x, who, hidden=3, score=True), ["K9 class"], ["claims on lane", "proofs"], release),
            ("a leaf with a shifted share", false_leaf, ["K9 class"], ["claims on link"], (release[0], lambda got: got and signed(*got))),
            ("a difference moved on a guessed sign", guessed, ["K9 class"], ["claims on eps"],
             ("of four calls the two on a right guess give a signature, and the others none", lambda out: out and all(signed(x.called, z, False) == (bits(x.called)[i] == bit) for (i, bit), z in out.items()))),
            ("masks of Check that follow the lanes", late_masks, ["column test"], ["masks at Upload"], release),
            ("a moved claim under a valid tag marks its prover", lambda who: moved(True, {cheat}), ["column test"], [], on),
            ("a moved claim under the tag of the true one marks nobody", lambda who: moved(False, set()), ["tag on opening"], ["tag on opening"],
             ("the coordinator alone has an honest prover marked at the three judges", lambda marks: marks == [{cheat}] * 3)),
            ("a true Weigh after one with a share too many", lambda who: weighed_twice(lambda links, eps: dict(links={**links, N: [0] * LINK}, eps=eps)), ["counts", "block state"], ["block state"], on),
            ("a true Weigh after one with moved shares", lambda who: weighed_twice(lambda links, eps: dict(links={j: [(a + 1) % P for a in v] for j, v in links.items()}, eps=eps)), ["own link", "block state"], ["block state"], on),
            ("a true Weigh after one with a difference left out", lambda who: weighed_twice(lambda links, eps: dict(links=links, eps=eps[:-1])), ["form", "block state"], ["block state"], on),
            ("a second Prove on one block", both_scores, ["block state"], ["block state"], ("the shares of the link give both scores of all 16 honest signers", lambda right: right == 32)),
            ("a second Prove on a called group", both_signs, ["group"], ["group"], ("the differences give all %d signs of both coins, as the only fit" % SRC, lambda fit: fit == [(bits(1), bits(x.task[1] + 1))]))):
        ok &= control(w, text, lambda: play(three), rules)
        if drop:
            w[0].drop = set(drop)
            went = bool(won(play(None)))
            w[0].drop, ok = set(), ok and went
            print("ok  " if went else "FAIL", "the same with no %s: %s" % (", ".join(drop), gain), flush=True)
print("all checks and controls hold" if ok else "FAILED")
sys.exit(0 if ok else 1)
