"""The module form of the lattice PRF and of the split seed as messages, under named rules.

Run:  python3 adaptive_dprf_inputs.py   (under two minutes)

Seven parties at eighth roots of unity hold a key of rank 2 or 3 over Z[X]/(X^8 + 1) modulo a prime of 45 bits, with T = 5, P = 1033, four views in a label and noise of deviation 2.
The arithmetic of all messages is computed, with SHAKE-256 for each oracle. The step of resharing with its links, signatures, the broadcast and the tag that stands for a proof are ideal.
Most plays on secrecy have T - 1 = 4 corrupt or exposed shares, and most plays on receivers have at most two cheaters. A play fixes ahead who is corrupt or read, and when.
Each play of TABLE and IDLE must fail under all rules, and a play of TABLE must work with the rules of its row dropped. A test on a description has a play only where a caller brings a description that fails it.
The last five checks play moves that work under all rules, which are limits of the design.
Plays use sums, means, linear equations, a close point of a lattice of rank 3, a choice among 256 candidates and a search over wrap keys for 16 bits of a seed. The means need the small noise of the toy. The sizes give no security.
"""
import itertools
import sys
from fractions import Fraction

from _dprf_split import *

bad, MANY, PLAIN = [], 400, dict(form="plain")


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def honest(how, **D):
    def run(net):
        x = World(net, c=2, **D)
        for e in range(3):
            now = x.p
            if D.get("use") == "moves" and e:
                new = [Holder(net, 10 * e + i) if i == e else p for i, p in enumerate(x.p)]
                if not x.move(new, points=[1, 2, 3, 0, 5, 6, 7][e:] + [1, 2, 3, 0, 5, 6, 7][:e]):
                    return False
                x.erase(e - 1, now)
                x.p = new
            for j in (0, 1):
                if how == "faults":      # a restart, and a lost disk with a recovery, between two equal requests
                    step, at = ("plain" if D.get("form") else "rows"), e if D.get("use") == "moves" else 0
                    before = x.ask(0, step, e, j)[0]
                    x.p[0].restart(), x.p[0].disk.clear(), x.give(at, 0, x.p[0], "recover")
                    if x.ask(0, step, e, j)[0] != before or x.give(at, 0, x.p[0]):
                        return False
                x.feed(e, j, range(7))
                for S in list(itertools.combinations(range(7), 5))[::4]:
                    if D.get("form"):
                        y = [x.ask(i, "plain", e, j) for i in S]
                        if x.v.value(epoch=e, index=j, places=S, parts=[a for a, _ in y], sigs=[g for _, g in y]) != bits(x.top(x.x(e, j))):
                            return False
                    elif any(x.v.seed(**x.votes(e, u, S)) != x.seed(e, u) for u in range(4 * j, 4 * j + 4)):
                        return False
        return True
    return run


def picked(net):
    """An honest run on chosen labels."""
    x, text, low, tok = World(net, c=0, use="chosen", hide=["wrap"]), (77, 5), {}, {}
    for i in range(5):
        x.word(i, 0, text, "label"), x.word(i, 0, (*text, 2), "view")
        row = x.p[i].rows(id=x.id, epoch=0, index=0, text=text)[0]
        key = x.p[i].release(id=x.id, epoch=0, view=2, text=text)[0]
        low[x.pt(i)], tok[x.pt(i)] = row["low"], [(a + b) % P for a, b in zip(row["wraps"][2][0], pad(net, i, chosen(net, "n", text), 2, key)[0])]
    return placing(net, 0, 2, low, tok) == x.truth(chosen(net, "n", text), 2)


def solved(x, labels, parts, e=0, i=0): return None not in parts and x.key(R.solve([vector(x.net, x.d, a) for a in labels], parts), e, i)
def noise(x, seed, lab, e=0): return gauss(flow(64, "G", 0, e if form(x.net)("G epoch") else 0, seed, "noise", lab, ()), 8, 2)
def wide(row): return [(c << ROUND) + (1 << ROUND >> 1) for c in row]      # a rounded row of a key, whose error has the mean 1/2
def leave(x): return x.move([Holder(x.net, 10)] + x.p[1:])      # party 0 leaves, so a later read of it exposes no place of the new epoch


def exact(how):
    """One honest share from exact equations."""
    def play(net):
        x, e, seed = World(net, hand=how not in ("own", "deposit", "early deposit"), use="moves" if how in ("epoch", "erased", "backup") else "one", **PLAIN), 0, bytes(32)
        if how == "own":
            x.give(0, 0, x.p[0], seed=seed)
        elif "deposit" in how:      # a cheater deposits a seed for place 0 between Hand and Take, before the handing or after the true deposit, and a disk is lost
            m = how == "deposit" and x.F.hand(0, 0, x.p[0])
            x.F.deposit(epoch=0, place=0, seed=seed, sig=net.sign(x.p[6].sk, "deposit", whole(x.F.D[0]), 0, seed))
            x.p[0].take(**m) if m else how == "early deposit" and x.give(0, 0, x.p[0])
            x.p[0].disk.clear(), x.give(0, 0, x.p[0], "recover")
        elif how == "epoch":      # the seed of party 0 is read in epoch 0, and the four others are read in epoch 1, after the erasure
            seed, e = x.p[0].disk[x.id, 0]["seed"], x.move() and 1
            x.erase(0, x.p)
        lab = [x.x(e, j) for j in range(3)]
        y = [x.ask(0, "plain", e, j)[0] for j in range(3)]
        if how == "label":
            v = [vector(net, 2, a) for a in lab]
            return x.key(R.solve([[R.sub(a, b) for a, b in zip(v[0], v[j])] for j in (1, 2)], [R.sub(y[0], y[j]) for j in (1, 2)]))
        if how == "width":      # the same coins at a width of 4096 show the noise
            return solved(x, lab[:2], [R.sub(y[j], [round(c / 2047) for c in R.centre(R.sub(x.ask(0, "plain", 0, j, width=4096)[0], y[j]))]) for j in (0, 1)])
        if how == "share":      # a second committee, which the adversary holds with its step of recovery
            seed = World(net, name="m", parties=x.p, **PLAIN).F.seeds[0, 0]
        if how == "name":      # a second committee under the same name, with a step that the adversary runs: its parts show the noise
            z = World(net, parties=x.p, step=1, **PLAIN)
            return solved(x, lab[:2], [R.sub(y[j], R.sub(z.ask(0, "plain", 0, j)[0], z.exact(lab[j], 0))) for j in (0, 1)])
        if how in ("erased", "backup"):
            backup = x.p[0].disk[x.id, 0]["seed"]
            leave(x), x.erase(0, x.p[:1])
            seed = backup if how == "backup" else x.p[0].disk[x.id, 0].get("seed")
        return solved(x, lab[:2], [R.sub(a, noise(x, seed, b, e)) for a, b in zip(y[:2], lab)], e)
    return play


def mean(how):
    """One honest share from the mean of many parts on two labels. The caller gives its word for each label or string that is asked."""
    def play(net):
        x, ys = World(net, hand=how != "replay", use="chosen" if how in ("bytes", "long") else "one", **PLAIN), []
        i = int(how == "place")      # a place other than 0, where the place changes the input of G
        p = x.p[i]
        first = how == "replay" and x.F.hand(0, 0, p)
        first and p.take(**first)
        for t in range(MANY):
            if how == "recover":
                p.disk.clear(), x.give(0, 0, p, "recover")
            if how == "replay":      # the network sends the first handing again after a lost disk
                p.disk.clear(), p.link(), p.take(**first) or x.give(0, 0, p, "recover")
            m = how in ("lost", "again") and x.F.tries(x.F.hand, 0, 0, p)
            m and (how == "again" or p.disk.clear(), p.take(**m))
            p.restart()
            ys.append([x.ask(i, "plain", t * (how == "epochs"), j, **{"place": dict(place=t), "bytes": dict(text=(256 * t, j)), "long": dict(text=(0, j) + (0,) * t)}.get(how, {})) for j in (0, 1)])
        ys = [y for y in ys if None not in y]
        return solved(x, [x.x(0, j) for j in (0, 1)], [R.mean([y[j][0] for y in ys]) for j in (0, 1)], 0, i)
    return play


def same_seed(how):
    """A source gives the same hidden bytes at two places or in two epochs. Equal noise leaves the difference of two honest shares, which fixes them beside four shares of each epoch."""
    def play(net):
        ps, same = [Holder(net, i, i >= 3) for i in range(7)], net.rng.bytes(32)
        ps[0].fresh = ps[1].fresh = lambda size=32: same
        x, e = World(net, parties=ps, use="moves", **PLAIN), int(how == "epochs")
        e and x.move(points=[2, 1, 3, 4, 5, 6, 7])      # place 0 takes another point, and is asked on labels of epoch 1 with the shares of both epochs
        y = [(x.ask(0, "plain", 1, j, share=0), x.ask(0, "plain", 1, j)) if e else (x.ask(0, "plain", 0, j), x.ask(1, "plain", 0, j)) for j in (0, 1)]
        gap = R.solve([vector(net, x.d, x.x(e, j)) for j in (0, 1)], [R.sub(a[0], b[0]) for a, b in y])
        ends = (0, x.pt(0)), (e, x.pt(1 - e, e))      # 8 K(0) is the weight of an end times its share, plus a sum on the four shares
        w = [R.weight(a, [a] + [x.pt(c) for c in x.C]) for _, a in ends]
        rest = lambda j: [R.combine({a: R.const(0)} | {x.pt(c): x.F.share(u, c)[j] for c in x.C}) for u, a in ends]
        return x.key([R.mod(R.mul(R.inverse(R.sub(*w)), R.mod(R.sub(R.sub(*rest(j)[::-1]), R.mul(w[1], g))))) for j, g in enumerate(gap)])
    return play


def rows_of_keys(stride, row="whole", every=1):
    """T - 1 shares of each epoch are exposed. The mean of a row of the verification keys over the epochs gives the key. A move adds stride to the epoch, and a key is read after each run of every moves."""
    def play(net):
        x, zs, e = World(net, use="moves", row=row), [], 0
        S = [x.pt(0)] + [x.pt(c) for c in x.C]
        A, over = [vector(net, 2, label(net, "n", 0, j, "key")) for j in (0, 1)], R.inverse(R.weight(x.pt(0), S))
        for _ in range(MANY):
            vk = x.p[0].key(id=x.id, epoch=e)
            if not vk:
                break
            zs.append([R.mod(R.add(wide(vk[j]), R.mul(over, R.combine({x.pt(0): R.const(0)} | {x.pt(c): R.dot(A[j], x.F.share(e, c)) for c in x.C})))) for j in (0, 1)])
            if not all(x.move(epoch=u + stride) and not x.erase(u, x.p) for u in range(e, e + every * stride, stride)):
                break
            e += every * stride
        return R.solve(A, [R.over(R.mul(R.weight(x.pt(0), S), R.mean([z[j] for z in zs], .5)), 8) for j in (0, 1)]) == x.F.zero
    return play


def step_of_keys(how):
    """Moves on the ideal step: a fifth share, or a move to a committee of cheaters."""
    def play(net):
        x = World(net, c=0 if how in ("make", "same step", "retired") else 4, hand=how not in ("ask", "first list", "late"), use="moves")
        F, c, p, mine = x.F, x.p[6], x.p[0], [Holder(net, 20 + i, True) for i in range(7)]
        got, read = lambda m: x.key(m and m["share"], m and m["epoch"]), lambda: x.key(p.disk.get((x.id, 0), {}).get("share"))
        theirs = lambda F, e: R.secret({x.pt(i): F.hand(e, i, mine[i])["share"] for i in range(5)}) == x.F.zero
        thief = Holder(net, 99, True)      # whoever read the listed key of party 0
        thief.sk, thief.vk = p.sk, p.vk
        [x.give(0, i, x.p[i]) for i in x.C if not x.p[i].disk]      # the cheaters have their shares
        if how in ("ask", "recover"):
            return got(F.tries(F.hand if how == "ask" else F.recover, 0, 0, c))
        if how in ("back", "mark"):      # an erased share comes back, and the disk is read later
            leave(x), x.erase(0, [p]), how == "back" and p.disk.clear(), x.give(0, 0, p, "recover")
            return read()
        if how in ("held", "held, no loss", "held, mark"):      # a recovery is sent just before the end and held. A read after the erasure opens it while its link lives
            leave(x), how == "held, no loss" or p.disk.clear()
            m = F.tries(F.recover, 0, 0, p)
            box = m and seal(m["share"], p.mem["link"])      # what the network holds
            x.erase(0, [p])
            return p.recover(**m) and read() if how == "held, mark" else x.key(box and seal(box, p.mem.get("link"), -1))
        if how == "late":      # the handing of place 0 is held back until its epoch has ended, and its key is read after that
            leave(x), x.erase(0, x.p)
            return got(F.tries(F.hand, 0, 0, thief))
        if how == "early":      # the word to erase is taken once. If this is before the end, a lost disk and a recovery bring the share back, and the disk is read after the end
            early = leave(x) and p.tries(p.erase, x.id, 0)
            p.disk.clear(), x.give(0, 0, p, "recover"), F.end(0)
            early or p.erase(x.id, 0)
            return read()
        if how == "listed again":      # party 0 is read in epoch 0, and the four others in epoch 1
            return x.move() and got(F.tries(F.recover, 1, 0, thief))
        if how == "same polynomial":      # the four are read in epoch 0 and leave, and party 0 is read in epoch 1, after the erasure
            return x.move(x.p[:3] + [Holder(net, 10 + i) for i in range(4)]) and not x.erase(0, x.p) and x.key(p.disk[x.id, 1]["share"])
        if how == "same step":      # a list of cheaters under the same step
            return theirs(World(net, parties=mine, hand=False, use="moves").F, 0)
        if how == "chain":
            return x.move(before=b"") and (x.feed(1, 0, range(7)) or x.v.seed(**x.votes(1, 1, range(5))) != x.seed(1, 1))
        swap = [c] + x.p[1:6] + [p]      # a second list, which is fit too, with a cheater at place 0
        if how == "first list":
            return F.tries(F.make, F.D[0] | dict(keys=[q.vk for q in swap])) and got(F.tries(F.hand, 0, 0, c))
        if how in ("second list", "both lists", "placed", "enrolled"):      # one honest party agrees to each list, or the same one to both. In placed the second one has a place in the first list, and in enrolled the same one is given a place in the second
            first, D = x.after(0, x.p), x.after(0, swap)
            F.move(first, x.consent(first, 0, (0,)), 0), [F.hand(1, i, x.p[i]) for i in x.C], how == "placed" and x.p[1].enrol(first, 1, F), how == "enrolled" and p.tries(p.enrol, D, 6, F)
            return F.tries(F.move, D, x.consent(D, 0, (int(how in ("second list", "placed")),)), 0) and got(F.tries(F.hand, 1, 0, c))
        if how == "retired":      # the committee of epoch 0 has left, its epoch has ended, and its keys are read after that
            x.move([Holder(net, 10 + i) for i in range(7)]), x.erase(0, x.p)
            D = x.after(1, mine)
            return F.tries(F.move, D, [net.sign(q.sk, *agreed(net, D, i)) for i, q in enumerate(x.p)], 0) and theirs(F, 2)
        if how == "two epochs":      # four cheaters leave, another joins at place 0, and epoch 0 has not ended
            new = [Holder(net, 10, True)] + x.p[1:3] + [Holder(net, 11 + i) for i in range(4)]
            x.move(new)
            D = x.after(1, mine)
            return F.tries(F.move, D, [net.sign(q.sk, *agreed(net, D, i)) if q.bad else None for i, q in enumerate(new[:3] + x.p[3:])], [1] + [0] * 6) and theirs(F, 2)
        D = x.after(0, mine)
        if how == "make":
            return F.tries(F.make, D) and theirs(F, 1)
        how == "ended" and x.erase(0, [p])      # the epoch ends with no move, and the key of party 0 is read after that
        fifth = {"other": lambda: p.agree(x.after(0, x.p), 0), "post": lambda: p.post(text=agreed(net, D, 0)), "ended": lambda: net.sign(thief.sk, *agreed(net, D, 0)), "alone": lambda: None}[how]()
        return F.tries(F.move, D, [fifth] + x.consent(D, 0, ())[1:], 0) and theirs(F, 1)
    return play


def token_of(d, value, M=1, P=P, Q=Q):
    """The pair below P whose check sum lies less than M under this value, as a close point of a lattice of rank 3 (LLL, then nearest planes). No pair is tried."""
    B, t, k = [[M, 0, -P * d[0]], [0, M, -P * d[1]], [0, 0, P * Q]], [M * P // 2, M * P // 2, P * (M // 2 - value)], 1
    dot, less = lambda a, b: sum(u * v for u, v in zip(a, b)), lambda a, c, b: [u - c * v for u, v in zip(a, b)]
    def planes():
        out = []
        for b in B:
            out.append(functools.reduce(lambda w, s: less(w, Fraction(dot(b, s)) / dot(s, s), s), out, b))
        return out
    while k < 3:
        for j in reversed(range(k)):
            s = planes()[j]
            B[k] = less(B[k], round(Fraction(dot(B[k], s)) / dot(s, s)), B[j])
        s = planes()
        if dot(s[k], s[k]) >= (Fraction(99, 100) - (Fraction(dot(B[k], s[k - 1])) / dot(s[k - 1], s[k - 1])) ** 2) * dot(s[k - 1], s[k - 1]):
            k += 1
        else:
            B[k - 1:k + 1], k = [B[k], B[k - 1]], max(k - 1, 1)
    w = t
    for b, s in reversed(list(zip(B, planes()))):
        w = less(w, round(Fraction(dot(w, s)) / dot(s, s)), b)
    return [(t[0] - w[0]) // M, (t[1] - w[1]) // M]


def large(net, P=(1 << 96) - 17, Q=(1 << 250) - 207):
    """The lattice step at tokens of twice 96 bits and a modulus of 250 bits, under a known mask and under a mask of 16 bits."""
    d, t = ints(net.rng.bytes(80), 2, Q, 40), ints(net.rng.bytes(80), 2, P, 40)
    return all(token_of(d, (ints(net.rng.bytes(16), 1, M)[0] + d[0] * t[0] + d[1] * t[1]) % Q, M, P, Q) == t for M in (1, 1 << 16))


def ahead(how, **more):
    """Most plays aim at the value of view 6 of epoch 1 (label 1, position 2) with no word for it at an honest party. In old, use and lists party 0 has this word.
    Others aim at another view or label, at the top bits of the label, at the key, or at rows with no word."""
    def play(net):
        wrap = how in ("key label", "key view", "pad", "narrow pad", "domains", "coins")
        x = World(net, use="moves" if how in ("old", "lists") else "chosen" if how in ("text", "alias", "count", "by rows") else "one", hide=["wrap", "digest"] if how in ("both", "coins") else ["wrap" if wrap else "digest"],
                  proofs=how in ("coins", "fresh proof"), form="plain" if how in ("tokens", "part", "look", "plain look") else "split", projections=how in ("plain look", "fit look", "fraction", "matrices", "norm", "windows", "recovered", "forgot"), **more)
        p, lab, e = x.p[0], x.x(1, 1), 0
        rows = lambda e, j, **k: (p.rows(id=x.id, epoch=e, index=j, **k) or [None])[0]
        unwrap = lambda row, r, key, lab: [(a + b) % P for a, b in zip(row["wraps"][r][0], pad(net, 0, lab, r, key)[0])]
        mask = lambda row, lab, r, t: (row["chi"][r] - mac(delta(net, 0, lab, row), t)) % Q
        if how in ("old", "use"):      # four shares of epoch 0 are exposed, their holders leave, and one party that stays releases
            if not x.move(x.p[:3] + [Holder(net, 10 + i) for i in range(4)]):
                return False
            return x.opens(lab, 2, rows(1, 1, share=0)["low"], x.ask(0, "release", 1, 6, share=0)[0])
        if how == "lists":      # the share comes under a list with four cheaters, and the caller then gives a second list with none, against the premise of one description for an id and an epoch
            x.move()
            D = x.after(0, x.p[:3] + [Holder(net, 10 + i) for i in range(4)])
            p.tries(p.enrol, D, 0, x.F), p.word(D, 1, 6, "view")
            return x.opens(lab, 2, rows(1, 1)["low"], (p.release(id=x.id, epoch=1, view=6) or [None])[0], 1)
        if how == "count":
            return all(rows(0, 0, text=(t, t)) for t in range(300))
        if how == "part":
            return x.shows(lab, (p.plain(id=x.id, epoch=1, index=1) or [None])[0])
        if how in ("look", "plain look", "split look", "fit look"):      # one projection P y + mu with no word, read as if mu were 0
            z = p.project(id=x.id, epoch=1, index=1, matrix=1)
            if how in ("split look", "fit look"):
                return z and x.whole(lab, 2, R.over(z, P))
            return z and x.shows(lab, R.over(z, P))
        if how == "tokens":      # on a plain key the word for label 6 is taken for view 6, which lies on label 1
            x.word(0, 1, 6, "label")
            return rows(1, 1) and x.opens(lab, 2, rows(1, 1)["low"], (p.release(id=x.id, epoch=1, view=6) or [None])[0])
        if how == "by rows":      # on a split key the word for rows on a chosen label frees the whole part
            x.word(0, 0, (1, 1), "label")
            return x.whole(chosen(net, "n", (1, 1)), 2, (p.plain(id=x.id, epoch=0, index=0, text=(1, 1)) or [None])[0])
        if how in ("fresh noise", "fresh proof"):      # three requests give three MAC keys on one mask
            three = [rows(1, 1) for _ in range(3)]
            got = linear([[1] + delta(net, 0, lab, r) for r in three], [r["chi"][2] for r in three], Q)
            return bool(got) and x.opens(lab, 2, three[0]["low"], got[1:])
        if how in ("key row", "text"):      # a row of the verification key stands at the label
            lab = chosen(net, "n", (0, 1)) if how == "text" else x.x(0, 1)
            return x.whole(lab, 2, R.mod(wide(p.key(id=x.id, epoch=0)[1])))
        if how == "plain":      # on a split key the word for view 1 is taken for label 1
            x.word(0, 1, 1, "view")
            return x.whole(lab, 2, (p.plain(id=x.id, epoch=1, index=1) or [None])[0])
        if how == "unit":
            return x.whole(lab, 2, [a + (a - b) % (UNIT + 1) * UNIT for a, b in zip(rows(1, 1)["low"], rows(1, 1, unit=UNIT + 1)["low"])])
        if how in ("epochs", "indices", "hash"):      # a later view has the label, or the vector, of an open one
            e2, u2 = {"epochs": (65537, 6), "indices": (1, 1030), "hash": (2, 6)}[how]
            later = rows(e2, u2 // 4)
            return later and x.opens(x.x(e2, u2 // 4), 2, rows(1, 1)["low"], x.ask(0, "release", 1, 6)[0])
        if how == "alias":
            x.word(0, 0, (1, 1), "label"), x.word(0, 0, (1, 1, 6), "view")
            return x.opens(chosen(net, "n", (1, 1)), 2, rows(0, 0, text=(1, 1))["low"], (p.release(id=x.id, epoch=0, view=6, text=(1, 1)) or [None])[0])
        row = rows(1, 1)
        if how in ("none", "id", "epoch", "view", "at"):
            {"id": lambda: World(net, parties=x.p, step=1).word(0, 1, 6, "view"), "epoch": lambda: x.word(0, 0, 6, "view"), "view": lambda: x.word(0, 1, 0, "view"), "at": lambda: x.word(0, 1, 0, "view")}.get(how, int)()
            return x.opens(lab, 2, row["low"], (p.release(id=x.id, epoch=1, **dict(view=0, at=6) if how == "at" else dict(view=6)) or [None])[0])
        if how == "slots":      # views 4 and 5 are open, and view 7 is the target
            a, b = (x.ask(0, "release", 1, u)[0] for u in (4, 5))
            return x.opens(lab, 3, row["low"], [a[1], b[0]])
        if how == "delta":
            ds = [ints(net.rng.bytes(32), 2, Q) for _ in range(3)]
            got = linear([[1] + d for d in ds], [rows(1, 1, delta=d)["chi"][2] for d in ds], Q)
            return x.opens(lab, 2, row["low"], got[1:])
        if how in ("mask label", "mask view"):
            (l0, r0, u0), d = (x.x(1, 0), 2, 2) if how == "mask label" else (lab, 0, 4), delta(net, 0, lab, row)
            return x.opens(lab, 2, row["low"], token_of(d, row["chi"][2] - mask(rows(1, l0[3]), l0, r0, x.ask(0, "release", 1, u0)[0])))
        if how == "narrow mask":      # a mask of 16 bits leaves the check value close to the check sum of the token
            return x.opens(lab, 2, row["low"], token_of(delta(net, 0, lab, row), row["chi"][2], 1 << 16))
        if how == "both":      # the first bytes of the wrap key of view 4 are taken for the mask of view 6
            return x.opens(lab, 2, row["low"], token_of(delta(net, 0, lab, row), row["chi"][2] - ints(x.ask(0, "release", 1, 4)[0], 1, Q)[0]))
        if how in ("key label", "key view"):
            return x.opens(lab, 2, row["low"], unwrap(row, 2, x.ask(0, "release", 1, 2 if how == "key label" else 4)[0], lab))
        if how == "pad":
            return x.opens(lab, 2, row["low"], [(a + b) % P for a, b in zip(row["wraps"][2][0], ints(row["wraps"][2][1], 2, P, 12))])
        if how == "narrow pad":      # 256 candidates in place of P^2
            return any(x.opens(lab, 2, row["low"], [(row["wraps"][2][0][0] + a) % P, (row["wraps"][2][0][1] + b) % P]) for a in range(16) for b in range(16))
        if how == "coins":
            return x.key(seal(row["sealed"], x.ask(0, "release", 1, 4)[0], -1))
        if how == "domains":      # two labels are opened whole, and their wrap keys are the coins of the noise
            eq = []
            for j in (0, 1):
                row, keys = rows(1, j), [x.ask(0, "release", 1, 4 * j + r)[0] for r in range(4)]
                tok = [unwrap(row, r, keys[r], x.x(1, j)) for r in range(4)]
                top = [linear([[pow(W, (2 * s + 1) * n, P) for n in range(4)] for s in range(4)], tok[2 * c] + tok[2 * c + 1], P) for c in (0, 1)]
                eq.append(R.sub([top[n % 2][n // 2] * UNIT + o for n, o in enumerate(row["low"])], gauss(b"".join(keys), 8, 2)))
            return solved(x, [x.x(1, 0), x.x(1, 1)], eq)
        if how == "fraction":      # the matrix 1/P times the unit has a small norm, and shows the part under mu
            z = p.project(id=x.id, epoch=1, index=1, matrix=1 / P)
            return z and x.whole(lab, 2, [round((c - o) / UNIT) % P * UNIT + o for c, o in zip(z, row["low"])])
        mu, big = (0, 1 << 20) if how == "norm" else (1, 0)      # projections: P y = P o - t modulo Q
        z = [p.project(id=x.id, epoch=1, index=int(how != "windows"), matrix=big)]
        if how in ("recovered", "forgot"):
            p.disk.clear(), x.give(0, 0, p, "recover"), how == "forgot" and p.restart()
        z += [p.project(id=x.id, epoch=1, index=1, matrix=1)] if mu else []
        if None in z:
            return False
        top = R.centre(R.sub(R.times(P * (big or 1), row["low"]), R.sub(z[1], z[0]) if mu else z[0]))
        return x.whole(lab, 2, [round(t / (big or 1)) * UNIT + o for t, o in zip(top, row["low"])])
    return play


def made(net):
    """Four shares of epoch 1 are exposed, and the disk of a fifth party is read after it left and erased this epoch."""
    x = World(net, use="moves")
    x.move(), x.erase(0, x.p)
    row = x.p[0].rows(id=x.id, epoch=1, index=1)[0]
    leave(x), x.erase(1, x.p[:1])
    return x.opens(x.x(1, 1), 2, row["low"], x.p[0].disk[x.id, 1].get("made", {}).get(x.x(1, 1), [0] * 4)[2], 1)


def stalled(x, u): return not any(x.v.seed(**x.votes(0, u, S)) for S in itertools.combinations(range(7), 5))      # no set of T votes gives a seed


def planted(how):
    """Keys of the adversary under the same name. A node of the true key accepts a seed or value that the adversary knows, or the true key never serves."""
    def play(net):
        D, late = PLAIN if how == "part" else {}, how in ("first", "unfit", "stranger", "other T")
        x = World(net, c=0, hand=not late, **D)
        if how in ("first", "unfit", "other T"):      # the callers give the other description first
            [p.told.clear() for p in x.p]
        if how == "unfit":      # seven lists that are not fit, each with one honest party at its own place, under the same step and number, where no share is handed
            [World(net, parties=[x.p[i] if j == i else Holder(net, 10 * i + 10 + j, True) for j in range(7)], hand=False) for i in range(7)]
        elif how == "other T":      # the same parties, step and number with another T, where no share is handed
            World(net, parties=x.p, hand=False, T=2)
        else:      # the same parties, with a step that the adversary runs
            z = World(net, parties=x.p, hand=how != "stranger", step=1, **D)
        for i, p in enumerate(x.p if how == "stranger" else ()):
            p.take(id=x.id, epoch=0, share=z.F.share(0, i), tag=net.sign(z.F.sk, "take", whole(x.F.D[0]), i, p.link(), z.F.share(0, i), {}))
        late and x.start(0, x.p)
        if how == "part":
            y = [z.ask(i, "plain", 0, 0) for i in range(5)]
            return x.v.value(epoch=0, index=0, places=[0, 1, 2, 3, 4], parts=[a for a, _ in y], sigs=[g for _, g in y]) == bits(z.top(z.x(0, 0)))
        how in ("beside", "rows", "votes") and z.feed(0, 0, range(7), node=x.v)
        how == "replaced" and [z.word(i, 0, 1, "view") for i in range(7)]      # words under both descriptions, so that only a replaced share stops the true key
        x.feed(0, 0, range(7))
        if how in ("stranger", "beside", "votes"):
            return x.v.seed(**(x if how == "stranger" else z).votes(0, 1, range(5))) == z.seed(0, 1)
        return stalled(x, 1)
    return play


def lower(net):
    x = World(net, c=2, use="moves")
    return x.move(T=2) and R.secret({x.pt(c): x.F.share(1, c) for c in x.C}) == x.F.zero


def points(pts):
    def play(net):
        x = World(net, c=0, points=pts)
        if not x.p[0].disk:
            return False
        x.feed(0, 0, range(7))
        return any(x.v.seed(**x.votes(0, 1, S)) not in (None, x.seed(0, 1)) for S in itertools.combinations(range(7), 5))
    return play


def false(how, true=False):
    """A node accepts another seed than the true one, or none on any set of votes. With true, a control: it accepts the true one."""
    def play(net):
        wrap, none = how in ("check", "search", "free", "limit", "relay", "wraps"), how in ("check", "search", "free", "limit", "relay", "junk", "retired", "few", "repeat")
        x = World(net, c=2, hide=["wrap", "digest"] if how == "wide wrap" else ["wrap" if wrap else "digest"], proofs=not none, use="moves" if how == "retired" else "one")
        S, c, e, u, more = [0, 1, 2, 3, 0 if how == "repeat" else 6], 6, 0, 1, {}
        if not x.p[0].disk:
            return False
        salt = net.rng.bytes(24)
        sign = lambda i, kind, *m, p=x.p: net.sign(p[i].sk, kind, named(net, x.F.D[0], kind), *m)
        if how == "retired":      # all keys of the committee of epoch 0 fall after it left and erased
            old = x.p
            x.move([Holder(net, 10 + i) for i in range(7)]), x.erase(0, old)
            lab, e, more = x.x(1, 0), 1, dict(list=0)
            for i in S:
                row = dict(low=[0] * 8, digests=[digest(net, i, lab, r, [i, i], 0) for r in range(4)], wraps=[])
                row["chi"] = [mac(delta(net, i, lab, row), [i, i])] * 4
                x.v.row(epoch=1, index=0, place=i, row=row, sig=sign(i, "rows", lab, i, row, p=old), list=0)
            return x.v.seed(epoch=1, view=u, places=S, opens=[[i, i] for i in S], sigs=[sign(i, "vote", lab, u, i, [i, i], p=old) for i in S], list=0) not in (None, x.seed(1, u))
        lab, row = x.x(0, 0), x.p[c].rows(id=x.id, epoch=0, index=0)[0]
        y, m = x.exact(lab, c), x.votes(0, u, S)
        lie, keys = [(t + 1) % P for t in token(net, y, u)], [net.rng.bytes(24) for _ in range(4)]
        if how in ("late", "limit", "relay", "wraps"):      # the row comes after the other tokens, and hides the token that gives a chosen value
            c = S[4] = m["places"][4] = 4 if how == "relay" else c
            row = x.p[c].rows(id=x.id, epoch=0, index=0)[0]
            x.feed(0, 0, S[:4])
            low, aim = {x.pt(i): x.v.rows[lab, i]["low"] for i in S[:4]} | {x.pt(c): row["low"]}, [123, 456]
            tok = {x.pt(i): [(a + b) % P for a, b in zip(x.v.rows[lab, i]["wraps"][u][0], pad(net, i, lab, u, o)[0])] if wrap else o for i, o in zip(S[:4], m["opens"])}
            base = placing(net, 0, u, low, tok | {x.pt(c): [0, 0]})
            lie = [(a - b) * pow(slot(R.weight(x.pt(c), low)[::2], s), -1, P) % P for a, b, s in zip(aim, base, where(net, u)[1])]
            if wrap:
                row["wraps"][u], m["opens"][4] = ([(t - p) % P for t, p in zip(lie, pad(net, c, lab, u, keys[u])[0])], pad(net, c, lab, u, keys[u])[1]), keys[u]
            else:
                row["digests"][u], m["opens"][4] = digest(net, c, lab, u, lie, 7), lie
                row["chi"][u] = (7 + mac(delta(net, c, lab, row), lie)) % Q
            if how == "wraps":      # the proof reads no wrap
                rec, bare = x.p[c].disk[x.id, 0], {k: v for k, v in row.items() if k not in ("pin", "sealed")}
                row["pin"] = x.F.pin(0, c, lab, x.p[c].part(rec, lab), (), bare, x.p[c].G(rec, 24, "commit", lab))
            x.v.row(epoch=0, index=0, place=c, row=row, sig=sign(6, "rows", lab, c, row))
            m["sigs"][4] = sign(6, "vote", lab, u, c, m["opens"][4])
            return x.v.seed(**m) == H("seed", lab, u, aim)
        if how in ("digests", "commit", "range", "own key", "place", "tall"):      # the cheater makes its row by hand
            share = R.draw(net.rng, 2) if how == "own key" else None
            y, at = R.dot(vector(net, 2, lab), share) if share else y, -1 if how == "place" else c
            y[0] += UNIT * Q * (how == "tall")      # the same low digits, and a top digit that is one more modulo P
            masks, tok = ints(net.rng.bytes(64), 4, Q), [token(net, y, r) for r in range(4)]
            lie = {"range": [tok[u][0] + Q, tok[u][1]], "own key": tok[u], "place": tok[u], "tall": tok[u]}.get(how, lie)
            row = dict(low=[v % UNIT for v in y], digests=[digest(net, at, lab, r, lie if r == u else tok[r], masks[r]) for r in range(4)], wraps=[], commit=H("commit", y, masks, salt))
            d = delta(net, at, lab, row)
            if how == "digests":      # a digest or a mask is fitted to a MAC key that is known too early
                row["digests"][u] = digest(net, c, lab, u, lie, (masks[u] + mac(d, tok[u]) - mac(d, lie)) % Q)
            if how == "commit":
                masks[u] = (masks[u] + mac(d, lie) - mac(d, tok[u])) % Q
                row["commit"] = H("commit", y, masks, salt)
            row["chi"] = [(b + mac(delta(net, at, lab, row), t)) % Q for b, t in zip(masks, tok)]
            row |= dict(pin=x.F.pin(0, at, lab, y, masks, row, salt, share), sealed=[])
            if how == "place":      # the cheater of place 6 votes at the place -1 too, which wraps to 6
                x.v.row(epoch=0, index=0, place=-1, row=row, sig=sign(c, "rows", lab, -1, row)), x.feed(0, 0, range(7))
                m["places"][3], m["opens"][3], m["sigs"][3] = -1, lie, sign(c, "vote", lab, u, -1, lie)
                return x.v.seed(**m) not in (None, x.seed(0, u))
            x.v.row(epoch=0, index=0, place=c, row=row, sig=sign(c, "rows", lab, c, row), **dict(vk=H("vk", share)) if share else {})
        if "wide" in how:      # a multiple of the modulus on one field of the cheater's row, with check values and tag formed again
            p, rec, row = x.p[c], x.p[c].disk[x.id, 0], {k: v for k, v in row.items() if k not in ("pin", "sealed")}
            y, masks = p.part(rec, lab), [p.mask(rec, lab, r) for r in range(4)]
            row["low"][0] += UNIT * Q * (how == "wide low")
            row["chi"] = [(b + mac(delta(net, c, lab, row), token(net, y, r))) % Q + Q * (how == "wide check") for r, b in enumerate(masks)]
            row["wraps"] = [([t + P for t in w], check) for w, check in row["wraps"]]
            row |= dict(pin=x.F.pin(0, c, lab, y, masks, row, p.G(rec, 24, "commit", lab)), sealed=[])
        if how == "junk":      # the row of the cheater comes first at three honest places
            [x.v.row(epoch=0, index=0, place=i, row=row, sig=sign(c, "rows", lab, i, row)) for i in range(3)], x.feed(0, 0, range(7))
            return stalled(x, u)
        if how == "free":      # the wrap of the cheater hides a false token from the start
            p, check = pad(net, c, lab, u, keys[0])
            row["wraps"][u] = [(t - a) % P for t, a in zip(lie, p)], check
        x.v.row(epoch=0, index=0, place=c, row=row, sig=sign(c, "rows", lab, c, row)), x.feed(0, 0, range(6))
        if how == "search":      # after the other votes the cheater tries wrap keys on its row until the seed starts with two bytes of its choice
            unwrap = lambda i, o: [(a + b) % P for a, b in zip(x.v.rows[lab, i]["wraps"][u][0], pad(net, i, lab, u, o)[0])]
            low = {x.pt(i): x.v.rows[lab, i]["low"] for i in S}
            base, w = placing(net, 0, u, low, {x.pt(i): unwrap(i, o) for i, o in zip(S[:4], m["opens"])} | {x.pt(c): [0, 0]}), [slot(R.weight(x.pt(c), low)[::2], s) for s in where(net, u)[1]]
            m["opens"][4] = next(k for t in range(1 << 21) for k in [t.to_bytes(24, "little")] if H("seed", lab, u, [(a + b * v) % P for a, b, v in zip(base, w, unwrap(c, k))])[:2] == b"ok")
            m["sigs"][4] = sign(c, "vote", lab, u, c, m["opens"][4])
            return (x.v.seed(**m) or b"")[:2] == b"ok"
        if how in ("check", "free", "digest", "digests", "commit", "borrow", "range", "own key", "tall"):
            m["opens"][4] = {"check": keys[0], "free": keys[0], "borrow": m["opens"][0]}.get(how, lie)
            m["sigs"][4], more = sign(c, "vote", lab, u, c, m["opens"][4]), dict(rows=S[:4] + [0]) if how == "borrow" else {}
        if how == "unsigned":
            m["sigs"][0] = bytes(32)
            m["opens"][0] = lie
        if how == "few":
            m |= {k: m[k][:4] for k in ("places", "opens", "sigs")}
        got = x.v.seed(**m | more)
        return got and (got == x.seed(0, u)) == true
    return play


def parts(how):
    """A false value in the plain form, or one that a cheater picks."""
    def play(net):
        ps = [Holder(net, i, i == 6 and how in ("place", "limit")) for i in range(7)]
        x = World(net, parties=[ps[0]] * 2 + ps[2:] if how == "twin" else ps, **PLAIN)      # a twin is one honest key at two places
        S, lab = {"few": [0, 1, 2, 3], "repeat": [0, 1, 2, 3, 0], "place": [0, 1, 2, 6, -1], "limit": [0, 1, 2, 3, 6]}.get(how, [0, 1, 2, 3, 4]), x.x(0, 0)
        y, aim = [list(x.ask(i % 7, "plain", 0, int(how == "label"))) for i in S], R.draw(net.rng, 1)[0]
        lie = aim
        if how == "limit":
            lie = R.mod(R.mul(R.sub(aim, R.combine({x.pt(i): a for i, (a, _) in zip(S[:4], y)} | {7: R.const(0)})), R.inverse(R.weight(7, [x.pt(i) for i in S]))))
        if how in ("relay", "post", "place", "limit"):
            string = signed_part(net, x.F.D[0], lab, S[4], lie)
            y[4] = lie, {"relay": y[4][1], "post": x.p[4].post(text=string)}.get(how) or net.sign(x.p[6].sk, *string)
        got = x.v.value(epoch=0, index=0, places=S, parts=[a for a, _ in y], sigs=[g for _, g in y])
        return got == bits(aim) if how == "limit" else got not in (None, bits(x.top(lab)))
    return play


def twins(net):
    """Two views with one seed."""
    x = World(net)
    return len({x.seed(e, u) for e in range(8) for u in range(8)}) < 64


TABLE = (("points differ", "exponents differ: a false seed with no cheater", [points([1, 9, 3, 5, 7, 2, 6])]), ("proofs with digests", "proofs go with digests: a seed that one cheater picks", [false("wraps")]),
         ("id step", "the id hashes the step: the true key never serves", [planted("first")]),
         ("id list", "and the first list: the same", [planted("unfit")]), ("id rest", "and the other fields: the same", [planted("other T")]),
         ("id step, one description", "the same after the true share, whose words are refused", [planted("second")]), ("id step, one description, one share", "the same with words under both descriptions, where the share is replaced", [planted("replaced")]),
         ("id list, step once", "a second list for the first epoch: the key", [step_of_keys("first list")]), ("one description", "one description for an id and an epoch, beside a caller that gives a second one: a value at one release", [ahead("lists")]),
         ("use", "no resharing of a key for one committee: a value at one release", [ahead("use")]), ("as first", "a later description keeps T: the key", [lower]),
         ("cap on share, cap at key, next epoch, epoch before", "the caps on the epoch of a share, with steps of one: the key", [rows_of_keys(65536)]),
         ("cap on share, cap at key", "the two caps alone, where epochs wrap at two and each move is a step of one: the key", [rows_of_keys(1, "short", 2)]),
         ("fresh key", "the ideal step draws a key for each id: the key", [step_of_keys("same step")]), ("make first", "it makes a key on a first description only: the key", [step_of_keys("make")]),
         ("step once", "it takes one list for an epoch, beside callers that differ: the key", [step_of_keys("second list")]),
         ("step once, agree once", "the same from a holder that agreed to the first list, or has a place in it", [step_of_keys("both lists"), step_of_keys("placed")]),
         ("fresh epoch", "it draws a polynomial for each epoch: the key", [step_of_keys("same polynomial")]), ("move in epoch", "no move after the end: the key", [step_of_keys("ended")]),
         ("epoch before", "agreements come from the epoch before, beside cheaters of two epochs that have not ended: the key", [step_of_keys("two epochs")]),
         ("epoch before, move in epoch", "the same rule, with no move after the end: the key", [step_of_keys("retired")]), ("agree context", "agreements have a context of their own: the key", [step_of_keys("post")]),
         ("hand in epoch", "no handing after the end: the key", [step_of_keys("late")]), ("erase after end", "no erasure before the end: the key, after a lost disk", [step_of_keys("early")]),
         ("deposit from key", "a deposit comes from the listed key: the key", [exact("deposit")]), ("deposit from key, deposit after hand", "the same before the handing", [exact("early deposit")]),
         ("deposit from key, first deposit", "the same after the true one", [exact("second deposit")]),
         ("fresh link", "fresh keys for each handing: the key, after lost disks", [mean("replay")]),
         ("agreements", "it moves on T agreements: the key", [step_of_keys("alone")]), ("agreement names", "which name the description: the key", [step_of_keys("other")]),
         ("hand to key", "it hands to the listed key: the key", [step_of_keys("ask")]), ("recover to key", "and recovers to it: the key", [step_of_keys("recover")]),
         ("hand once", "it hands a share once: the key, after lost disks", [mean("lost")]), ("hand once, one share", "the same with no lost disk", [mean("again")]),
         ("recover in epoch", "no recovery after the epoch: the key, from a later read", [step_of_keys("back")]), ("recover in epoch, erase mark", "the same with no lost disk", [step_of_keys("mark")]),
         ("sender", "a share comes from the ideal step: a seed that the adversary knows", [planted("stranger")]), ("own seed", "the seed from the party's own source: the key", [exact("own")]),
         ("seed per share", "a seed for each share: the key", [exact("share"), exact("name")]), ("seed per epoch", "a seed for each epoch: the key", [exact("epoch")]),
         ("seed stored", "the seed is stored before the first message: the key", [mean("crash")]), ("recover seed", "a recovery brings the seed: the key", [mean("recover")]),
         ("erase seed", "the seed is erased with the share: the key", [exact("erased")]), ("erase made", "and so are stored tokens: a value", [made]),
         ("erase link", "and so are the keys of an open link: the key, after a lost disk", [step_of_keys("held")]), ("erase link, ask with none", "the same with no lost disk", [step_of_keys("held, no loss")]),
         ("kind", "labels of keys have a kind of their own: a value", [ahead("key row"), ahead("text")]), ("key epoch", "their vectors name the epoch: the key", [rows_of_keys(1)]),
         ("epoch of share", "a share answers its own epoch only: a value at one release", [ahead("old")]), ("cap on epochs", "the cap on epochs: a value", [ahead("epochs")]),
         ("cap on indices", "the cap on indices: a value", [ahead("indices")]), ("same bytes", "H and G read the same bytes: the key", [mean("bytes")]),
         ("hash epoch", "H reads the epoch: a value, and the key", [ahead("hash"), mean("epochs")]), ("place", "the place of the record in G: the key, at places outside the list", [mean("place")]),
         ("G place", "G reads a place, beside two honest sources that give one seed: the key", [same_seed("places")]),
         ("G epoch, epoch of share", "G reads the epoch, with the share of the epoch, beside a source that gives one seed in two epochs: the key", [same_seed("epochs")]),
         ("width", "the width of the row: the key", [exact("width")]), ("noise label", "the noise reads the label: the key", [exact("label")]),
         ("noise fixed", "and no fresh bytes: the key, and a value", [mean("again"), ahead("fresh noise")]), ("domains", "side coins apart from the noise: the key", [ahead("domains")]),
         ("form of part", "no part on a split key: a value, at a chosen label on the word for its rows", [ahead("by rows")]), ("form of part, word kind", "the same at a listed label, with words of one kind", [ahead("plain")]),
         ("form of rows, form of release, word kind", "no rows and tokens on a plain key, with words of one kind: two slots of a value", [ahead("tokens")]),
         ("word for part", "the word for a part: a value", [ahead("part")]), ("word for rows", "the word for rows on a chosen label: 300 labels with no word", [ahead("count")]),
         ("unit", "the digit unit of the row: a value", [ahead("unit")]), ("slots apart", "views read disjoint slots: a value", [ahead("slots")]), ("mask label", "a mask reads the label: a value", [ahead("mask label")]),
         ("mask view", "and the view: a value", [ahead("mask view")]), ("mask wide", "and is uniform modulo Q: a value", [ahead("narrow mask")]), ("delta formed", "the party forms the MAC key: a value", [ahead("delta")]),
         ("key label", "a wrap key reads the label: a value", [ahead("key label")]), ("key view", "and the view: a value", [ahead("key view")]), ("pad apart", "pad and check are disjoint: a value", [ahead("pad")]),
         ("pad wide", "the pad is uniform modulo P: a value among 256 candidates", [ahead("narrow pad")]), ("word for release", "the word for a release: a value", [ahead("none")]),
         ("word description", "a word names the description: a value", [ahead("id")]), ("word epoch", "the epoch: a value", [ahead("epoch")]), ("word view", "and the view: a value", [ahead("view")]),
         ("position", "label and position are formed from the view: a value", [ahead("at")]), ("position range", "the range of a chosen position, where positions wrap, beside a caller that gives a word past it: a value", [ahead("alias")]),
         ("proof coins", "coins of proofs apart from wrap keys: the key", [ahead("coins")]), ("proof fixed", "and with no fresh bytes: a value", [ahead("fresh proof")]),
         ("one matrix", "one matrix for a window: a value", [ahead("matrices")]), ("matrix whole", "it holds integers: a value", [ahead("fraction")]), ("matrix norm", "its norm: a value", [ahead("norm")]), ("mu window", "its noise reads the window: a value", [ahead("windows")]),
         ("none after recovery", "no matrix after a recovery: a value", [ahead("recovered")]), ("recovery stored", "whose mark is on disk: a value", [ahead("forgot")]),
         ("final key", "the final key from the ideal step: a false seed", [false("own key")]),
         ("list of epoch", "keys from the list of the label's epoch: a false seed", [false("retired")]), ("low range", "the range of a low digit, beside a proof: a false seed, at a digit plus UNIT Q", [false("wide low")]),
         ("place of row, place of vote", "a place of the list at rows and at votes, beside a proof, where places wrap: a false seed", [false("place")]), ("row signed", "the signature on a row: a stall", [false("junk")]),
         ("row signed, vote signed", "and on a vote: a seed that a relay picks", [false("relay")]), ("sign rows", "a row names the description: a stall", [planted("rows")]),
         ("sign rows, sign vote", "and so does a vote: the seed of another key", [planted("beside")]), ("pin", "a proof pins the row: a seed that one cheater picks", [false("late")]),
         ("delta digests", "under a proof the MAC key reads the digests: a false seed", [false("digests")]), ("delta commit", "and the commitment: a false seed", [false("commit")]),
         ("row of signer", "the row of the signer: a false seed", [false("borrow")]), ("check", "the check of a wrap key, on rows that came in time: a false seed, and 16 bits of a seed that one cheater picks", [false("check"), false("search")]), ("digest", "the digest: a false seed", [false("digest")]),
         ("token range", "the range of a token: a false seed, at a token plus Q", [false("range")]), ("count of votes", "T votes: a false seed", [false("few")]), ("distinct votes", "of distinct places: a false seed", [false("repeat")]),
         ("count of parts", "T parts: a false value", [parts("few")]), ("distinct parts", "of distinct places: the same", [parts("repeat")]), ("place of part", "of the list, where places wrap: the same, on four places", [parts("place")]),
         ("part signed", "the signature on a part: the same", [parts("relay")]), ("part label", "it names the label: the same", [parts("label")]), ("part place", "the place: the same", [parts("twin")]), ("part context", "its context: the same", [parts("post")]),
         ("sign part", "it names the description: the value of another key", [planted("part")]))
IDLE = (("one share", "one share for an id and an epoch, alone", [planted("replaced"), mean("again")]), ("first deposit", "the first deposit stands, alone", [exact("second deposit")]),
        ("agree once", "one description at Agree, alone", [step_of_keys("both lists"), step_of_keys("placed")]),
        ("step once, one description", "one list for an epoch and one description for an id and an epoch, at a holder that agreed to the first list and is given a place in the second", [step_of_keys("enrolled")]),
        ("classes", "the union of classes", [points([0, 1, 2, 3, 4, 5, 6])]), ("deposit after hand", "a deposit comes after the handing, alone", [exact("early deposit")]),
        ("ask with none", "a recovery is asked with no record and no mark, alone", [step_of_keys("held, no loss"), step_of_keys("mark")]),
        ("projections split", "projections go with the split form, alone", [ahead("plain look")]), ("form of projection", "the form of projections, alone", [ahead("look"), ahead("split look")]),
        ("projections split, form of projection", "both tests on the form of projections", [ahead("plain look")]),
        ("form of rows, form of release", "no rows and no tokens on a plain key", [ahead("tokens")]), ("word kind", "the kind of a word, alone", [ahead("plain"), ahead("tokens")]),
        ("cap on share", "the cap on the epoch of a share, alone", [rows_of_keys(65536)]), ("cap at key", "the same cap at A10, alone", [rows_of_keys(65536)]), ("next epoch", "steps of one, alone", [rows_of_keys(65536)]),
        ("before", "the hash of the description before", [step_of_keys("chain")]),
        ("erase mark", "the mark after erasure, alone", [step_of_keys("mark"), step_of_keys("held, mark")]), ("one form", "the length of a chosen label", [mean("long")]),
        ("G epoch", "the epoch in G, alone", [same_seed("epochs")]), ("form of rows", "no rows on a plain key, alone", [ahead("tokens")]), ("key apart", "wrap key apart from the mask", [ahead("both")]),
        ("pad names", "the names in the pad", [ahead("key label"), ahead("key view"), false("check")]), ("digest names", "the names in the digest", [false("borrow"), false("digest")]), ("seed names", "the label in the seed", [twins]),
        ("vote signed", "the signature on a vote, alone", [false("unsigned"), false("relay")]), ("sign vote", "the description in a vote, alone", [planted("votes")]),
        ("place of row", "a place of the list at rows, alone", [false("place")]), ("place of vote", "a place of the list at votes, alone", [false("place")]),
        ("check range", "the range of a check value", [false("wide check")]), ("wrap range", "the range of a wrap", [false("wide wrap")]))
FORMS = (PLAIN, dict(hide=["digest"]), dict(hide=["wrap"]), dict(hide=["wrap", "digest"], proofs=True, row="cut"), dict(hide=["digest"], proofs=True, seed="derived"))

if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest(how, use=use, **D) for D in FORMS for use in ("one", "moves")[:2 - ("seed" in D)] for how in ("plain", "faults")] + [picked])
    check("each play of a row works with the rules of its row dropped: %d" % sum(len(plays) for *_, plays in TABLE), all(p(Net(i, rules.split(", "))) for rules, _, plays in TABLE for i, p in enumerate(plays)))
    check("and none works with one of these rules kept", not any(p(Net(i, set(rules.split(", ")) - {r})) for rules, _, plays in TABLE if ", " in rules for r in rules.split(", ") for i, p in enumerate(plays)))
    check("control: a holder that is given a place in the second list gives the key once the test at Agree is dropped too", step_of_keys("enrolled")(Net(0, ["step once", "one description", "agree once"])))
    check("control: with its range dropped a node takes a check value plus Q or a wrap plus P, and forms the true seed", all(false("wide " + a, True)(Net(0, [a + " range"])) for a in ("check", "wrap")))
    check("control: the tag refuses a part plus UNIT Q, which gives a false seed with no pin", not false("tall")(Net(0)) and false("tall")(Net(0, ["pin"])))
    check("control: with no noise on projections and both tests on their form dropped, each look shows the value",
          all(ahead(how, row="bare")(Net(0, ["projections split", "form of projection"])) for how in ("look", "plain look", "split look")))
    check("control: with no noise on projections and both tests kept, a look on a split key with projections shows the value too", ahead("fit look", row="bare")(Net(0)) and not ahead("fit look")(Net(0)))
    check("control: the lattice step of the plays on masks finds the token at P of 96 bits and Q of 250 bits too, in 20 of 20 draws", all(large(Net(i)) for i in range(20)))
    check("under all rules and with no proof, one cheater whose row comes late picks the seed", false("limit")(Net(0)))
    check("under all rules and with no proof, one cheater whose wrap hides a false token from the start gives a false seed", false("free")(Net(0)))
    check("under all rules one cheater picks the value in the plain form", parts("limit")(Net(0)))
    check("under all rules a read of the seed alone gives the share", exact("backup")(Net(0)))
    check("under all rules a listed key that was read recovers the share of a later epoch that lists it again", step_of_keys("listed again")(Net(0)))
    sys.exit(bool(bad))
