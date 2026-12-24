"""Plays for the strong forms of Rime with earned responses (section 2 of proofs/rime-earned-properties.md), on the parties of rime_earned_inputs.py.

Run: python3 earned_strong_toy.py   (about three minutes)
1. A signature with one hint moved fails, and its responses serve no other candidate. One approval gives four signatures in a session, and more in further sessions.
2. The adversary of Proposition S2: cheaters on nonces of zeros. A true response meets the equation of SelfTargetMSIS at its input, and a string that no nonce backs does not.
3. The void coin at Respond: honest runs, and the plays of Table S3. A play works if the cheaters learn that a flagged attempt is not void while it has no answer, or get an answer on a void attempt.
4. Two honest signers answer one input on unequal live sets. It works on a fixed set. For any set it works with tags and the view in masks both dropped, or with no live set in the view.

Real and ideal parts are those of rime_earned_inputs.py, and all runs are of kinds 1 and 2. The plays take a coin of chance 1/4, so that a guess fails soon.
A void reply is an empty value in both kinds, Respond forms the response and holds it back, and time is not modelled.
"""
import sys

import numpy as np

from _inputs_kit import H, step
from _rime_capped_parts import CELL, times
from _rime_earned_counts import group, session
from _rime_earned_lead import Run, approve, signed
from _rime_earned_parties import Process
from _rime_earned_public import ML, ONE, Q, centre, key, num, values
from rime_earned_inputs import Full as World

ok, BOUND = [], {65: 724481, 87: 769537}
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)


def total(x, j, got):
    z = sum(got) if x.r.N == x.r.T else centre(sum(got), 2 ** 20)
    return z + x.k.off(x.file, x.named[j], x.low[j])[0]


def forms(number, count):
    """Honest signatures; then each with one hint moved, and each sum of responses under the other candidates and the other flagged attempts."""
    n, k = World(number), key(number)
    r, sigs, hints, others, tried = k.row, 0, 0, 0, [0, 0]
    P = group(n, k, honest=range(r.N), S=tuple(range(r.T)))
    while sigs < count:
        x = session(n, P, k)
        for j in x.good[:1]:
            if x.ask([j]) is True and (sig := x.combine([j], j)) and ML.stock_verify(r.ps, k.pk, b"", b"m", sig):
                sigs += 1
                w1, ct, c = x.picks()[j]
                z = total(x, j, [x.got[p.i, j][j] for p in P])
                h = ML.decompose(r.ps, (k.image(z) - times(c, k.t1 << 13)) % Q)[0] != w1
                for at in n.rng.choice(r.n2, 40, replace=False).tolist() + np.flatnonzero(h)[:10].tolist():
                    g = h.copy(); g[at] = ~g[at]
                    if g.sum() <= r.ps.omega:
                        tried[0] += 1; hints += ML.stock_verify(r.ps, k.pk, b"", b"m", ML.sig_encode(r.ps, ct, z, g))
                rest = [x.picks(u={a: u for a in range(r.K)})[j] for u in range(r.pick[0])] + [y for a, y in x.picks().items() if a != j]
                for y in (y for y in rest if y[1] != ct):
                    tried[1] += 1; others += k.combine(*y, z) is not None
    return sigs, tried[0], hints, tried[1], others


def many(number, count):
    """One honest signer approves one message once. The cheaters ask for five responses in each session. Gives the most signatures of a session, and the number of all."""
    n, k, got = World(number), key(number), []
    P = group(n, k)
    for _ in range(count):
        x = session(n, P, k)
        sigs = {sig for j in x.good[:5] if x.ask([j]) is True and (sig := x.combine([j], j)) and ML.stock_verify(k.row.ps, k.pk, b"", b"m", sig)}
        got.append(sigs)
    return max(map(len, got)), len(set().union(*got))


class Zero(Process):
    """A cheater whose nonces, points and refinements are zero."""

    def commit(s, gid):
        cm, _ = super().commit(gid=gid)
        st = s.states[cm[0]]
        for f in ("y", "u", "index", "err"):
            st[f] = np.zeros_like(st[f])
        return cm, st["key"].padded(st["index"], s.i, st["sd"])

    def refine(s, **msg):
        out, st = super().refine(**msg), s.states[msg["cm"]]
        pad = st["key"].pads(2, s.i, st["sd"][1])[1]
        return {j: pad[j] for j in out}


def meets(k, pick, z):
    w1, _, c = pick
    e = ML.centred((CELL * w1 - k.image(z) + times(c, (k.t1 << 13) + k.t0)) % Q)
    return max(abs(z).max(), abs(e).max())


def lone(number, count):
    n, k = World(number), key(number)
    r = k.row
    P = group(n, k, S=tuple(range(r.T)))
    for p in P[1:]:
        p.__class__ = Zero
    flags, true, blank, valid = 0, [], [], 0
    while len(true) < count:
        x = session(n, P, k)
        flags += len(x.good)
        for j in x.good[:4]:
            if x.ask([j]) is True:
                got, pick = [x.got[p.i, j][j] for p in P], x.picks()[j]
                true.append(meets(k, pick, total(x, j, got)))
                fake = np.rint(n.rng.normal(size=r.n1) * r.v1 ** .5).astype(np.int64)
                blank.append(meets(k, pick, total(x, j, [got[0] - n.out[-1]["bare"] + fake] + got[1:])))
                valid += x.combine([j], j) is not None
    return r.ps.name, r.T, r.N, flags, len(true), max(true), min(blank), valid, n.over(0, k)


class Void(Process):
    """Respond with a coin of chance 2^-B for each listed attempt. A void attempt is paid, counted and erased, and gives None."""
    B = 2

    def coin(s, st, j):
        src = st["tk"] if s.keeps("coin from the token") else st["sd"][1]
        s.asks = getattr(s, "asks", 0) + 1
        return num(H("void", src, j * s.keeps("attempt in the coin"), s.asks * s.lax("one coin"))) % 2 ** s.B == 0

    @step("cm", "js")
    def respond(s, cm, js):
        st = s.states.get(cm)
        if st and s.lax("account before the coin") and s.net.caller != st["account"] and all(s.coin(st, j) for j in js):
            return dict.fromkeys(js)
        if st and not s.corrupt and s.net.caller == st["account"] and set(js) <= st["flags"]:
            short, fifth, used = len(js) * st["key"].row.D > s.has(s.books(st)), len(st["gone"]) + len(js) > 4, set(js) & set(st["gone"])
            if s.lax("credit before the coin") and short and not (fifth or used) and all(s.coin(st, j) for j in js):
                return dict.fromkeys(js)
            if s.lax("four before the coin") and fifth and not (short or used) and all(s.coin(st, j) for j in js):
                return dict.fromkeys(js)
        gone, before = list(st["gone"]) if st else [], len(s.net.out)
        out = Process.respond(s, cm=cm, js=js)
        if not isinstance(out, dict) or s.corrupt or len(s.net.out) == before:
            return out
        void = [j for j in js if s.coin(st, j)]
        s.net.out[before:] = [x for x in s.net.out[before:] if x["j"] not in void]
        s.net.voids = getattr(s.net, "voids", set()) | {(st["tk"], j) for j in void}
        out = s.stored[H(cm, js, *[None] * 6)] = {j: None if j in void else z for j, z in out.items()}
        if s.lax("coins of listed attempts only"):
            out.update({j: None for j in st["flags"] if s.coin(st, j)})
        if s.lax("a void attempt is erased"):
            st["gone"] = gone + [-1 if j in void else j for j in js]      # it still counts among the four
        return out


def voided(n, k, honest=(0,), S=None):
    P = group(n, k, honest=honest, S=S or tuple(range(k.row.T)))
    for p in P:
        p.__class__ = Void
    return P


def aims(number, how):
    """The cheaters name, in each of 24 sessions, a flagged attempt with no answer that they take to be not void. The play works if they are right each time (chance 0.001 for a guess)."""
    def play(n):
        k, right = key(number), 0
        while right < 24:
            P = voided(n, k)
            x, p = session(n, P, k), P[0]
            st, ask = p.states[x.cms[0][0]], lambda js: p.respond(cm=x.cms[0][0], js=js)
            if len(x.good) < dict(fifth=5, drained=1).get(how, 2):
                continue
            j = x.good[-1]
            if how == "seed" and num(H("void", x.second[0], j, 0)) % 4 == 0:
                continue
            if how == "other" and ask([x.good[0]])[x.good[0]] is None:
                continue
            if how == "all" and j in ask([x.good[0]]):
                continue
            if how == "stranger":
                n.caller = "another account"
                if ask([j]) is not None:
                    continue
            if how == "drained":
                for a in x.good[:min(len(x.good) - 1, k.row.K // k.row.D)]:      # these requests spend the credit of the one Open
                    ask([a])
                if ask([j]) != "wait":
                    continue
            if how == "fifth":
                ask(x.good[:4])
                if ask([j]) is not None:
                    continue
            if p.coin(st, j):
                return False
            right += 1
        return True
    return play


def again(number):
    """The cheaters ask a void attempt again, in a list with another flagged attempt, so that no stored reply answers."""
    def play(n):
        k, n.again = key(number), 0
        for _ in range(16):
            P = voided(n, k)
            x = session(n, P, k)
            for j in (j for j in x.good[:1] if P[0].respond(cm=x.cms[0][0], js=[j])[j] is None):
                for a in x.good[1:3]:
                    n.again += 1
                    P[0].respond(cm=x.cms[0][0], js=sorted([j, a]))
            if {(o["tk"], o["j"]) for o in n.out} & getattr(n, "voids", set()):
                return True
        return False
    return play


def honest(number, count):
    n, k, good = World(number), key(number), 0
    r, L, Void.B = k.row, dict.fromkeys(("attempts", "bytes", "live", "waits", "asked"), 0), 4
    pool, spare = voided(n, k, range(r.N), tuple(range(r.N))), {}
    for m in range(count):
        S = tuple(sorted(n.rng.choice(r.N, r.T, replace=False).tolist()))
        good += ML.stock_verify(r.ps, k.pk, b"", b"message %d" % m, signed(n, [pool[i] for i in S], k, b"message %d" % m, L, spare.setdefault(S, [])))
    Void.B = 2
    return r.ps.name, r.T, r.N, good, count, L["asked"], len(getattr(n, "voids", ())), not any(n.over(i, k) for i in range(r.N))


def twins(number, honest, drop=(), equal=False):
    """Honest signers get unequal live sets at Reveal, and the cheaters follow each of them with tags and masks of its view. The second set lacks an attempt, or has the same size and the same list of sums."""
    n, k = World(number, drop), key(number)
    r = k.row
    P = group(n, k, honest=honest, S=tuple(range(r.T)))
    for _ in range(30):
        x = Run(n, P, k)
        if not x.ahead() or len(x.live) < 2 + equal:
            continue
        j, other = x.live[0], dict(live=x.live[:-1])
        if equal:
            other, x.live = dict(live=[j, x.live[2]], fine=x.fine.copy()), x.live[:2]
            other["fine"][other["live"][1]] = x.fine[x.live[1]]
        if x.reveal(b"m", to={honest[1]: other}):
            if r.N > r.T:      # a cheater tags the view of each receiver
                last = P[honest[1]].states[x.cms[honest[1]][0]]["last"]
                for a, p in enumerate(P):
                    if p.corrupt:
                        x.tags[a][honest[1]] = H("tag", p.pair(k, honest[1]), last, (p.i, honest[1]))
            if not (x.sign() and j in x.good and x.ask([j]) is True):
                continue
            for p in (p for p in P if p.corrupt and r.N > r.T):      # and it forms its mask toward this signer on the same view
                mask = lambda view: (1 if p.i < honest[1] else -1) * values(2 ** 20, r.n1, p.pair(k, honest[1]), H("mask", n.uses("mask view", view), j, x.picks()[j][1]))
                x.got[p.i, j][j] = (x.got[p.i, j][j] - mask(x.last) + mask(last)) % 2 ** 20
            if (sig := x.combine([j], j)) and ML.stock_verify(r.ps, k.pk, b"", b"m", sig):
                return True
    return False


if __name__ == "__main__":
    for number in (1, 2):
        s, a, b, c, d = forms(number, 8)
        check("row %d: %d signatures pass; %d of %d with one hint moved pass, and %d of %d under another candidate or attempt combine" % (number, s, b, a, d, c), b == d == 0 and a > 0)
    most, every = many(12, 12)
    check("limit, under all rules: one approval gives at most %d signatures in a session, and %d in 12 sessions" % (most, every), most == 4 < every)
    for number in (11, 14):
        fm, T, N, flags, count, most, least, valid, over = lone(number, 40)
        check("ML-DSA-%d, one honest signer in %d of %d beside nonces of zeros: %d flags set, %d responses within the credit; largest entry %d of %d allowed; %d combine to a signature" % (fm, T, N, flags, count, most, BOUND[fm], valid), most <= BOUND[fm] and not over and flags > count)
        check("  control seen to fail: with a string that no nonce backs, the largest entry is %d or more" % least, least > BOUND[fm])
    for number in (1, 2, 3, 4):
        x = honest(number, 12)
        check("with a coin of chance 1/16, ML-DSA-%d, %d of %d: %d of %d pass the stock verifier, on %d requests with %d void replies" % x[:-1], x[3] == x[4] and x[-1])
    for rules, text, plays in (("coin from the token", "the cheaters aim by a seed that was sent", [aims(12, "seed"), aims(14, "seed")]), ("attempt in the coin", "they aim by the reply for another attempt", [aims(12, "other"), aims(14, "other")]),
                               ("coins of listed attempts only", "they aim by bits for attempts that were not listed", [aims(12, "all"), aims(14, "all")]), ("account before the coin", "they aim by a refusal under another account", [aims(12, "stranger"), aims(14, "stranger")]),
                               ("credit before the coin", "they aim by a wait", [aims(11, "drained"), aims(2, "drained")]), ("four before the coin", "they aim by the refusal of a fifth response", [aims(16, "fifth")]),
                               ("a void attempt is erased, one coin", "a void attempt answers", [again(12), again(14)])):
        kept, gone = [p(World(i)) for i, p in enumerate(plays)], [p(World(i, rules.split(", "))) for i, p in enumerate(plays)]
        check("%s: %d of %d with the rule dropped (%s), %d under all rules" % (text, sum(gone), len(plays), rules, sum(kept)), all(gone) and not any(kept))
    for rule in ("a void attempt is erased", "one coin"):
        nets = [World(i, [rule]) for i in (0, 1)]
        check("no play found without this rule alone: %s" % rule, not any([again(x)(n) for x, n in zip((12, 14), nets)]) and all(n.again for n in nets))
    check("a fixed set: two honest signers answer one input on unequal live sets, and the stock verifier accepts", twins(12, (0, 1)))
    for drop, wanted in (((), False), (("tags",), False), (("mask view",), False), (("tags", "mask view"), True)):
        check("any set: the same move %s with %s dropped" % ("works" if wanted else "fails", " and ".join(drop) or "no rule"), twins(14, (0, 1), drop) == wanted)
    for drop, wanted in (((), False), (("view live",), True)):
        check("any set: on two live sets of one size and one list of sums it %s with %s dropped" % ("works" if wanted else "fails", "the live set in the view" if drop else "no rule"), twins(14, (0, 1), drop, True) == wanted)
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
