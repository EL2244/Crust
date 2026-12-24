#!/usr/bin/env python3
"""Plays against Table F1 of proofs/glaze-finished-points.md: finished coins on the lasting key, on the parties of _menu_rounds_finished_parties.py.
Run: python3 menu_rounds_finished_toy.py   (from code/calc/variants; needs numpy; about a minute)

Five makers at a threshold of three, so a quorum of four. The coordinator and parties 3 and 4 are corrupt. The rules on proofs that the parties inherit are played in corner_eager_proofs_toy.py.
Values lie modulo 257, the field of the weights has degree 2 and a link has one residue. The store is dealt and the engine is ideal. A response is a hash, so no key shows and no signature is formed.
A release is an answer of all honest signers under one label. It is false if its total lies outside the window or differs from the coin plus the scores of the values that List bound.
The plays set the coins. The first coin lies outside the window, and a move shifts its total by the fixed GAP that brings it in. An adversary that does not know the coins calls an attempt whose shifted total lies in the window.
Moves read messages, the state of parties 3 and 4, and names and digests that hash sent values. Only the judge of a play reads other honest values.
Callers approve the requests that a play names, a restart or a copy is a fault that the play sets, and sessions side by side take turns at each party.
"""
import copy
import sys

from _menu_rounds_finished_parties import *

IN, OUT, M, P, ALL, CELL = 52, 160, b"message", 257, range(5), tiny.Q2 // 257
A, B, FOUR, GAP = (0, 3, 4), (1, 3, 4), (0, 1, 3, 4), IN - OUT
make = lambda n, form="plain", L=ALL, coins=(OUT, IN, IN, IN), **k: Make(n, L, form, len(coins), coins, (3, 4), **k)
inv = lambda x: pow(int(x), -1, P)
lag = lambda S, j, at=0: weight([y + 1 for y in S], at, j + 1, P)
marked = lambda n: any(n.ps[i].marks & {0, 1, 2} for i in range(3))
diff = lambda a, b: ((tiny.centre(a, P) - tiny.centre(b, P)) % tiny.Q2 + CELL // 2) // CELL % P
place = lambda what, k=0, c=4: dict(d4=("lasts", c + 2 + k), e=("weigh", k))[what]


def sign(m, S=FOUR, blocks=((0, 1),), voters=None, k=0, eager=(0,), **hook):
    s = Sign(m, S, blocks, **hook) if m.ok else None
    if s and s.ok:
        voters and s.poll(voters, list(range(len(blocks))))
        s.bind(0, M, eager) and s.call(0, k)
    return s


def solve(a, b, y):
    det = int(a[0] * b[1] - a[1] * b[0]) % P
    return ((y[0] * b[1] - y[1] * b[0]) * inv(det) % P, (a[0] * y[1] - a[1] * y[0]) * inv(det) % P) if det else (0, 0)


def bent(*moves, fit=None, sent=False, L=ALL, S=FOUR, cheat=False, **hook):
    """The coordinator moves sums of the pool, alike for all. A move is a place, which names the step that takes it, and an error.
    With fit two more places cancel the first move under the weights of the true sums. For differences these weights come only after their round, so "early" fits them on a guess of the last openings,
    which the coordinator then sends if sent, and "again" sends the true ones in their round and the moved ones beside the last openings."""
    def play(n):
        box = {}

        def weights(r, **steps):
            p = r.p[4]
            keep, p.run = p.run, copy.copy(p.run)
            [getattr(p, name)(**m) for name, m in steps.items()]
            psi, p.run = p.run["psi"], keep
            return psi

        def moved(x, at, psi=None):
            x = x.copy()
            for k, e in ((k, e) for (name, k), e in moves if name == at):
                x[k] += e
            for a, e in zip((1, 2), () if psi is None else solve(psi[1], psi[2], -psi[0] * moves[0][1])):
                x[moves[0][0][1] + a] += e
            return x % P

        def lasts(r, i, m):
            if "d" not in box:
                box["true"], box["guess"] = m["sums"], res(r.task[3], P, "guess", r.sid)
                box["d"] = m["sums"] if fit == "again" else moved(m["sums"], "lasts", weights(r, lasts=m, weigh=dict(sums=box["guess"])) if fit == "early" else None)
            return dict(sums=box["d"])

        def weigh(r, i, m):
            if "e" not in box:
                box["e"] = dict(sums=box["guess"] if sent else moved(m["sums"], "weigh", weights(r, weigh=m) if fit == "e" else None), **hook.get("more", {}))
                if fit == "again":
                    box["e"]["again"] = moved(box["true"], "lasts", weights(r, weigh=dict(m, again=box["true"])))
                if cheat:
                    r.p[4].bend = -weights(r, weigh=box["e"])[0] * moves[0][1]
            return box["e"]
        sign(make(n, L=L, **{"to lasts": lasts, "to weigh": weigh}, **{k: v for k, v in hook.items() if k != "more"}), S)
        return n.seen.false
    return play


def own_claim(r, i, m):
    x = r.p[4].run
    return dict(m, rhos=m["rhos"] | {2: (m["rhos"][2] - x["psi"][0] * GAP * inv(lag((2, 3, 4), 2))) % P})


def coins_show(how):
    """The play works if the view gives both coins of a pool that all hold."""
    def play(n):
        seen = {}

        def weigh(r, out):
            if how == "again" and not seen:
                seen["psi"], seen["rho"] = r.p[4].run["psi"], {j: x[0] for j, x in out.items()}
                new = r.all("weigh", sums=sum(r.log["lasts"].values()) % P)
                out.update(new or {})
        look = lambda r, i, m: seen.update(last=(r.p[4].run["psi"], m["rhos"])) or m
        m = make(n, coins=(OUT, IN), weigh=weigh, **{"to check": look})
        if not m.ok:
            return False
        (psi, rho), ehat, zero = seen["last"], n.ps[4].pools[m.sid]["ehat"], lambda v: sum(lag((0, 1, 2), j) * v[j] for j in range(3)) % P
        if how == "terms":
            f0 = zero({j: m.log["opens"][j][:2] * inv(lag((0, 1, 2), j, 4)) for j in range(3)})
        elif how == "again":
            f0 = O(solve(*(psi - seen["psi"]), zero(rho) - zero(seen["rho"])))
        else:
            f0 = O(solve(*psi, zero(rho)))
        return not any((ehat + f0 - O([OUT, IN])) % P)
    return play


def sums_show(n):
    """On more coins than the field has degrees, the claims give the sum of the coins under the weights."""
    seen = {}
    m = make(n, **{"to check": lambda r, i, q: seen.update(psi=r.p[4].run["psi"], rho=q["rhos"]) or q})
    zero = sum(lag((0, 1, 2), j) * seen["rho"][j] for j in range(3))
    return m.ok and not any((n.ps[4].pools[m.sid]["ehat"].dot(seen["psi"]) + zero - O([OUT, IN, IN, IN]).dot(seen["psi"])) % P)


def two_pools(again=None):
    """Two pools on one task. The second may get the nonces or the sid of the first."""
    def play(n):
        a = make(n)
        first = n.ps[4].pools[a.sid]["ehat"]
        b = make(n, coins=(7, 99, 200, 31), **({again: getattr(a, again)} if again else {}))
        return b.ok and not any((first - n.ps[4].pools[b.sid]["ehat"] - O([OUT - 7, IN - 99, IN - 200, IN - 31])) % P)
    return play


def false_sums(r, out):
    """Party 4 hands over false sums of its column test under valid tags."""
    for h, (y, _) in list((out[4] or (0, {}))[1].items()):
        y = (y[0], y[1], (y[2] + 1) % P, y[3])
        out[4][1][h] = (y, r.p[4].mac(4, h, "points", r.sid, out[4][0], y))


def other_own(r, i, q): return dict(q, tops=q["tops"] | {2: (q["tops"][2] + 1) % (CELL >> r.f.cut)})


def two_lists(n):
    """Party 4 rounds one sample the other way for party 0, so its value stays."""
    box = {}

    def upload(r, out):
        p = r.p[4]
        keep, free = dict(p.run), p.free

        def other(count, label, at):
            x = free(count, label, at)
            if at == 0:
                k = next(k for k, t in enumerate(x["top"]) if 0 < t < (CELL >> r.f.cut) - 1)
                way = 1 if x["res"][k] > 0 else -1
                x["top"][k], x["res"][k] = x["top"][k] + way, x["res"][k] - (way << r.f.cut)
            return x
        p.free = other
        box.update(first=out[4][0], second=p.upload(nonces=r.nonces))
        p.free, p.run = free, dict(keep, tags=keep["tags"] | {0: p.run["tags"][0]})
    takes = lambda r, i, q: dict(tops=q["tops"] | {4: box["second"][0]}, hand=q["hand"] | {4: box["second"][1][0]}) if i == 0 else q
    return make(n, upload=upload, **{"to takes": takes}).ok and any(box["first"] != box["second"][0])


def two_claims(n):
    """Party 0 gets another claim of party 4 under a valid tag."""
    def check(r, i, q):
        rho, y = (q["rhos"][4] + O([1, 0])) % P, q["hand"].get(4, [0])[0]
        return dict(rhos=q["rhos"] | {4: rho}, hand=q["hand"] | {4: (y, r.p[4].mac(4, 0, "claim", r.p[4].run["dg"], rho, y))}) if i == 0 else q
    return make(n, **{"to check": check}).ok


def two_keys(n):
    """Party 4 runs Key on a second key, and party 1 gets these samples."""
    box = {}

    def listing(r, out):
        p = r.p[4]
        keep, p.kap = (p.kap, p.kx, p.ktags), 1 - p.kap
        top, hand = p.key_step()
        p.kap, p.kx, p.ktags = keep
        box.update(first=out[4][1][1][0], second=top)
        out[4][1][1] = top, hand[1]
    return Sign(make(n), FOUR, ONE, listing=listing).ok and diff(box["first"], box["second"])[0] != 0


def bend(step_, *path, pool=True, views=(2,)):
    """The coordinator changes a field of party 1 on its way to party 2, or to the parties in views."""
    def to(r, i, m):
        if i in views:
            x = m = copy.deepcopy(m)
            for k in path[:-1]:
                x = x[k]
            if isinstance(x, np.ndarray) or isinstance(x, list):
                x[path[-1]] = (x[path[-1]] + 32) % 64
            else:
                x[path[-1]] = (b"x" * 32, *x[path[-1]][1:])
        return m

    def play(n):
        make(n, **{"to " + step_: to}) if pool else sign(make(n), (1, 2, 3, 4), **{"to " + step_: to})
        return marked(n)
    return play


def twice(form, first, second, between=lambda m: None):
    """Two lists on coin 0. Each is S, blocks, votes and hooks."""
    def play(n):
        m = make(n, form)
        runs = [Sign(m, S, blocks, sigma=i, **hook) for i, (S, blocks, _, hook) in enumerate((first, second))]
        for s, (_, _, votes, _) in zip(runs, (first, second)):
            votes(m, s)
        for s in runs:
            s.ok and s.bind(0, M)
            between(m)
            if not s.p[s.S[0]].lists and s is runs[0]:
                runs[1] = Sign(m, second[0], second[1], sigma=1)
                runs[1].ok and runs[1].bind(0, M)
                break
        return n.seen.twice()
    return play


by = lambda voters, bs=(0,): lambda m, s: s.poll(voters, list(bs))
none, ONE, TWO = (lambda m, s: None), ((0, 1),), ((0, 1), (2, 3))


def borrowed(m, s):
    other = Sign(m, B, ((2, 3),), sigma=9)
    other.poll((2,), [0])
    s.poll((3, 4), [0])
    s.votes[1][2] = other.votes[1][2]


def other_block(m, s):
    s.poll((2,), [1])
    s.poll((3, 4), [0])


def same_coin(n):
    s = sign(make(n), blocks=((0, 0),), eager=())
    if not (s.ok and s.y[0].get("o")):
        return False
    total = lambda k: sum(s.y[0]["o"][k].values()) - sum(n.form.score(p, k, s.y[0]["pick"][k]) for p in s.p.values())
    return (total(0) - total(1)) % P == 0


def mixed(n):
    m = make(n)
    other = dict(pool=m.sid, row=1, S=FOUR, sigma=bytes(8), e=0, apart=1, blocks=[[2, 3]])
    n.ps[1].allowed.append(other)
    s = Sign(m, FOUR, ONE, **{"to listing": lambda r, i, q: dict(ask=other) if i == 1 else q})
    return bool(n.ps[0].sid == n.ps[1].sid and s.ok and s.bind(0, M))


def leaves(sigma):
    def play(n):
        m, got = make(n), []
        for i in (0, sigma):
            s = Sign(m, FOUR, ONE if sigma == 0 or i == 0 else ((2, 3),), sigma=i)
            if not s.ok:
                return False
            s.all("commit", b=0)
            got.append((s.all("lead", b=0, ks=[0])[0][0][0][0], n.ps[0].leaf[0][0]["w"]))
        return all(diff(got[0][0], got[1][0]) == (got[0][1] - got[1][1]) % P)
    return play


def relation(how):
    """With two honest signers, the view gives a relation between their scores. The cheaters' points leave one unknown for each coin."""
    def play(n):
        m = make(n, coins=(OUT, IN, 99, 7))
        runs = [sign(m, eager=(0, 1), k=1)] + ([sign(m, blocks=((2, 3),), sigma=1, eager=(0, 1), k=1)] if how == "lists" else [])
        pool, rows = n.ps[3].pools[m.sid], []
        for s, k in [(runs[0], int(how == "links" and runs[0].p[3].lam[0][0] == 0)), (runs[-1], 0 if how == "lists" else 1)]:
            c, y = s.r["blocks"][0][k], s.y[0]
            pts = {j: n.ps[j].pools[m.sid]["w"][c] + pool["d"][j][c] for j in (3, 4)}
            for p in s.p.values():
                vars(p).update(p.lists[s.sid])
            out = []
            for i in (0, 1):
                known = sum(weight([0, 4, 5], i + 1, j + 1, P) * pts[j] for j in (3, 4))
                pad = y["late"][i, k]["link"][0] * inv(s.p[3].lam[k][0] or 1) if how == "links" else 0
                out.append(((y["o"][k][i] - pad - lag(FOUR, i) * known) % P, n.form.score(s.p[i], k, y["pick"][k])))
            rows.append(out)
        c = [lag(FOUR, i) * weight([0, 4, 5], i + 1, 0, P) % P for i in (0, 1)]
        pick = (lambda i, t: rows[0][i][t] - rows[1][i][t]) if how in ("lists", "attempts") else (lambda i, t: rows[0][i][t])
        return all(((a - b) * c[1] - (u - v) * c[0]) % P == 0 for a, b, u, v in [(pick(0, 0), pick(0, 1), pick(1, 0), pick(1, 1))])
    return play


def across(n):
    """Two blocks of one list are scored, and the view gives a relation between two honest scores."""
    m = make(n, coins=(OUT, IN, 99, 7))
    s = Sign(m, FOUR, TWO)
    s.bind(0, M), s.bind(1, b"second")
    pool, rows = n.ps[3].pools[m.sid], []
    for p in s.p.values():
        vars(p).update(p.lists[s.sid])
    for b, k in ((0, 0), (1, 2)):
        c, y = s.r["blocks"][b][0], s.y[b]
        pts = {j: n.ps[j].pools[m.sid]["w"][c] + pool["d"][j][c] for j in (3, 4)}
        known = lambda i: sum(weight([0, 4, 5], i + 1, j + 1, P) * pts[j] for j in (3, 4))
        rows.append([y["o"][k][i] - lag(FOUR, i) * known(i) - n.form.score(s.p[i], k, y["pick"][k]) for i in (0, 1)])
    c = [lag(FOUR, i) * weight([0, 4, 5], i + 1, 0, P) % P for i in (0, 1)]
    return ((rows[0][0] - rows[1][0]) * c[1] - (rows[0][1] - rows[1][1]) * c[0]) % P == 0


def shifted(n):
    """A voter takes a longer sigma, so the same bytes name the coins of block 1 as block 0, and it votes again on the coins of block 0."""
    m = make(n, "voted")
    one, two = Sign(m, A, TWO), Sign(m, B, ONE, sigma=1)
    other = dict(one.r, sigma=one.r["sigma"] + bytes([0, 1, 2, 0]), e=0, apart=0, blocks=[[2, 3]])
    n.ps[2].allowed.append(other)
    got = n.ps[2].vote(ask=other, bs=[0])
    one.poll((3, 4), [0])
    if got:
        one.votes[0][2] = got[0]
    two.poll((2, 3, 4), [0])
    one.bind(0, M), two.bind(0, M)
    return n.seen.twice()


def longer(n):
    m = make(n)
    r = dict(pool=m.sid, row=1, S=FOUR, sigma=bytes(9), e=0, apart=1, blocks=[[0, 1]])
    n.ps[0].allowed.append(r)
    return n.ps[0].listing(ask=r) is not None


def in_pools(links, where):
    """A maker lies at its claim or at its column test in two pools, and gets two verdicts from one party."""
    def play(n):
        def lie(r, i, q):
            r.p[4].bend = O([1, 0])
            return q
        n.links = links
        [make(n, **({"to weigh": lie} if where == "claim" else {"upload": false_sums})) for _ in range(2)]
        return sum(x[0] == 0 and x[2] == "digit test" for x in n.refused) == 2
    return play


def pools_side_by_side(links, where):
    """The same lie in two pools that run side by side, so the test at the task has passed in both. With "Check" only the second pool holds the lie, and the play works if party 0 holds the first."""
    def play(n):
        n.links, done = links, {}

        def claim(r, i, q):
            r.p[4].bend = O([1, 0])
            return q

        def between(r):
            if not done:
                done["x"], keep = 1, {i: p.run for i, p in r.p.items()}
                make(n, **({"to weigh": claim} if where == "claim" else {"upload": false_sums}))
                for i, p in r.p.items():
                    p.run = keep[i]
        if where == "Check":
            return make(n, check=lambda r, out: between(r)).sid in n.ps[0].pools and 4 in n.ps[0].marks | n.ps[0].ended
        if where == "points":
            make(n, upload=false_sums, takes=lambda r, out: between(r))
        else:
            make(n, weigh=lambda r, out: between(r), **{"to weigh": claim})
        return sum(x[0] == 0 and x[2] == "digit test" for x in n.refused) == 2
    return play


def lists_side_by_side(links):
    def play(n):
        n.links, m = links, make(n, coins=(OUT, IN, OUT, IN, IN, IN))

        def score(r, out):
            p = r.p[4]
            vars(p).update(p.lists[r.sid])
            out[4][0][0] = p.x[0]["o"][0] = (p.x[0]["o"][0] + GAP) % P
            out[4][1][0] = dict(p.late(0), early=out[4][1][0]["early"])
        a, b = Sign(m, FOUR, ((0, 1),), score=score), Sign(m, FOUR, ((2, 3),), sigma=1, score=score)
        a.bind(0, M, (0,)), b.bind(0, M, (0,))
        a.call(0, 0), b.call(0, 0)
        return sum(x == (0, "answer", "digit test") for x in n.refused) == 2
    return play


def keys_side_by_side(links):
    """Party 4 hands over false sums of the column test of Key under valid tags, in two lists that both stand before the first Toss."""
    def play(n):
        n.links, m, done = links, make(n), {}

        def listing(r, out):
            for h, (top, (y, _)) in list(out[4][1].items()):
                y = (y[0], y[1], (y[2] + 1) % P, y[3])
                out[4][1][h] = top, (y, r.p[4].tag(4, h, "key", top, y))

        def toss(r, i, q):
            done or done.update(other=Sign(m, FOUR, ((2, 3),), sigma=1, listing=listing))
            return q
        Sign(m, FOUR, ONE, listing=listing, **{"to toss": toss})
        return sum(x == (0, "toss", "digit test") for x in n.refused) == 2
    return play


def late_vote(links):
    """Party 4 fails a test in a second pool, and party 2 is then asked to vote for a set that holds it."""
    def play(n):
        n.links = links
        m = make(n, "voted")
        make(n, upload=false_sums)
        r = dict(pool=m.sid, row=1, S=B, sigma=bytes(8), e=0, apart=1, blocks=[[0, 1]])
        n.ps[2].allowed.append(r)
        return 4 in n.ps[2].marks | n.ps[2].ended and n.ps[2].vote(ask=r, bs=[0]) is not None
    return play


def chosen(how):
    """Party 4 has an offset on its pad, and the toss is ground until the link does not see it. This takes about 257 tries on the one residue of this link.
    On four residues modulo a prime of 44 bits it takes about 2^175 tries, so at that size the plays show only that the coordinator chooses among tosses."""
    def play(n):
        m = make(n)
        n.ps[4].offset = {0: GAP}
        box = {}

        def grind(r, entries, secrets, fixed):
            for t in itertools.count():
                x = H("grind", t)
                e = entries if fixed else entries | {4: dict(entries[4], cm=H("cm", r.sid, 4, x))}
                if res(1, P, "lambda", H("seed", H("ld", r.sid, e), secrets | {4: x}), 0)[0] == 0:
                    return e, secrets | {4: x}

        def toss(r, i, q):
            box.setdefault("first", q["entries"])
            if how == "entry" and "e" not in box:
                fake = {j: H("fake", j) for j in r.S}
                box["e"], box["s"] = grind(r, {j: dict(y, cm=H("cm", r.sid, j, fake[j])) for j, y in q["entries"].items()}, fake, False)
            box[i] = q["hand"]
            return dict(q, entries=box.get("e", q["entries"]))

        def after(r, out):
            if how == "again" and "e" not in box:
                box["e"], box["s"] = grind(r, box["first"], {j: x[0] for j, x in out.items()}, False)
                out.update(r.all("toss", entries=box["e"], hand=lambda h: box[h]) or {})
            elif how == "late" and None not in out.values():
                box["s"] = grind(r, box["first"], {j: x[0] for j, x in out.items()}, True)[1]
        sign(m, toss=after, **{"to toss": toss, "to seeded": lambda r, i, q: dict(q, secrets=box["s"])})
        return n.seen.false
    return play


def split_list(n):
    def toss(r, i, q): return dict(q, entries=q["entries"] | {4: dict(q["entries"][4], nodes=[b"other"])}) if i == 1 else q
    s = Sign(make(n), FOUR, ONE, **{"to toss": toss})
    return bool(s.ok and s.all("commit", b=0) and n.ps[0].seed != n.ps[1].seed)


def at_answer(change, S=A, offset=0, coins=(OUT, IN, IN, IN), **k):
    def play(n):
        m = make(n, "voted" if len(S) == 3 else "plain", coins=coins)
        n.ps[4].offset = {0: offset}
        sign(m, S, voters=len(S) == 3 and (1, 2, 3, 4), **{"to answer": change}, **k)
        return n.seen.false
    return play


mend = lambda at: lambda r, i, q: dict(q, links=q["links"] | {at(i): (q["links"][at(i)] - sum(q["links"].values())) % P})


def other_coin(n):
    for t in range(40):
        n.ps = None
        s = Sign(make(n), FOUR, ONE)
        y = s.bind(0, M, [0])
        out = s.all("prove", b=0, k=1, total=y["sums"][1], path=y["path"], seeds=y["seeds"])
        s.call(0, 0)
        if n.seen.false:
            return True


def false_score(links, then):
    def play(n):
        n.links, m = links, make(n, coins=(OUT, IN, OUT, IN, IN, IN))

        def score(r, out):
            p = r.p[4]
            vars(p).update(p.lists[r.sid])
            out[4][0][0] = p.x[0]["o"][0] = (p.x[0]["o"][0] + GAP) % P
            out[4][1][0] = dict(p.late(0), early=out[4][1][0]["early"])
        sign(m, score=score)
        return then(n, m, score)
    return play


def second_verdict(n, m, score):
    before = sum(x == (0, "answer", "digit test") for x in n.refused)
    sign(m, blocks=((2, 3),), sigma=1, score=score)
    return before == 1 and sum(x == (0, "answer", "digit test") for x in n.refused) == 2


def stays(n, m, score):
    s = sign(m, (0, 1, 2, 3), ((4, 5),), sigma=2)
    return n.ps[0].ended == {4} and None not in s.log["answer"].values() and not n.seen.false


def copied(n):
    """The process of party 1 is copied while it holds the pool, and each copy scores in a list of its own."""
    m = make(n)
    keep = copy_of(n.ps[1].pools)
    Sign(m, FOUR, ONE).bind(0, M)
    n.ps[1].pools, n.ps[1].lists = keep, {}
    Sign(m, (1, 2, 3, 4), ONE, sigma=1).bind(0, M)
    return n.seen.twice()


def burned(n):
    """Parties 1 and 2 vote for a list that never scores. Then each honest maker is asked to score these coins in another list, on votes of all others."""
    m = make(n, "voted")
    Sign(m, A, ONE).poll((1, 2), [0])
    later = [Sign(m, (i, 3, 4), ONE, sigma=1) for i in range(3)]
    return all(s.ok and not (s.poll([j for j in ALL if j != s.S[0]], [0]) or s.bind(0, M)) for s in later)


def nameless(where):
    """Party 4 sends a false term of a last opening, or a false secret at Toss. The play works if the pool or the list ends at each honest party, and nobody is marked."""
    def play(n):
        if where == "pool":
            m = make(n, lasts=lambda r, out: out.update({4: (out[4] + 1) % P}))
            over = not Sign(m, FOUR, ONE).ok and not any(p.pools for p in n.ps[:3])
        else:
            s = Sign(make(n), FOUR, ONE, toss=lambda r, out: out.update({4: (H("other"), out[4][1])}))
            over = all(s.p[i].commit(nm=s.sid, b=0) is None and s.p[i].lists[s.sid]["over"] for i in (0, 1))
        return over and not any(p.marks | p.ended for p in n.ps[:3])
    return play


def honest(form, S, voters=None, eager=(), k=1, L=ALL, links=False):
    def play(n):
        n.links = links
        m = Make(n, L, form, 4, (OUT, IN, IN, OUT))
        s = sign(m, S, voters=voters, eager=eager, k=k)
        t = sign(m, S[::-1][::-1], ((2, 3),), voters=voters, eager=(0,), k=0, sigma=1)
        return None not in s.log["answer"].values() and None not in t.log["answer"].values() and not n.refused and not n.seen.false
    return play


restart = lambda m: [p.restart() for p in m.net.ps[:3]]
e0, d0 = (place("e"), GAP), (place("d4"), GAP * inv(lag(FOUR, 4)))
SESSION, LIST = ", a session ends with its end, an end is erased", ("unmarked", "a list ends with its end", "an end is erased")
TABLE = [
    ("the check", "a moved last opening releases a false coin", [bent(e0)]),
    ("last openings before the weights", "the same with errors that fit the weights", [bent(e0, fit="e")]),
    ("a weight for each coin", "the same with two errors that cancel", [bent(e0, (place("e", 1), -GAP))]),
    ("weights formed", "the same with weights from a message", [bent(e0, more=dict(psi=np.array([[0, 0], [1, 2], [3, 4], [5, 6]], object)))]),
    ("own claim", "the same with another claim at the place of a lone honest maker", [bent(e0, L=(2, 3, 4), S=(2, 3, 4), **{"to check": own_claim})]),
    ("K10", "a moved point of a cheater releases", [bent(d0)]),
    ("differences before the weights, differences kept", "the same with later differences that fit the weights", [bent(d0, fit="again")]),
    ("the claim on points", "the same with a claim that fits K10", [bent(d0, cheat=True)]),
    ("pads on differences", "the coins of a held pool show", [coins_show("terms")]),
    ("a mask on the claim", "the same from the claims on two coins, and a sum under the weights on four", [coins_show("mask"), sums_show]),
    ("once and in order", "the same from two claims", [coins_show("again")]),
    ("sid in the label of points", "two pools show the differences of their coins", [two_pools()]),
    ("own nonce", "the same on the nonces of the first pool", [two_pools("nonces")]),
    ("sid formed", "the same on a sid from a message", [two_pools("sid")]),
    ("tag on points", "an honest maker is marked", [bend("takes", "hand", 1, 0, 1, 0, 0, 0)]),
    ("samples in the tag, echo of toss 1", "the same on a listed sample", [bend("takes", "tops", 1, 0)]),
    ("tag on the claim", "the same on a claim", [bend("check", "hand", 1)]),
    ("tag on the key", "the same at Toss", [bend("toss", "hand", 1, 1, 0, 1, 0, 0, 0, pool=False)]),
    ("unmarked at step 5", "a second verdict on the points of one maker in pools side by side", [pools_side_by_side(False, "points")]),
    ("unmarked at Values", "the same on claims", [pools_side_by_side(False, "claim")]),
    ("unmarked at step 5" + SESSION, "the same on points, on links", [pools_side_by_side(True, "points")]),
    ("unmarked at Values" + SESSION, "the same on claims, on links", [pools_side_by_side(True, "claim")]),
    ("quorum", "two sets of three read one coin", [twice("plain", (A, ONE, none, {}), (B, ONE, none, {}))]),
    ("unspent", "two sets of four read one coin", [twice("plain", (FOUR, ONE, none, {}), ((1, 2, 3, 4), ONE, none, {}))]),
    ("taken at Score", "the same where a coin is taken at Answer only", [twice("plain", (FOUR, ONE, none, {}), ((1, 2, 3, 4), ONE, none, {}))]),
    ("nothing on disk", "the same after a restart that loads the pool as it was written at hold", [twice("plain", (FOUR, ONE, none, {}), ((1, 2, 3, 4), ONE, none, {}), restart)]),
    ("votes", "two voted sets read one coin with no votes", [twice("voted", (A, ONE, none, {}), (B, ONE, none, {}))]),
    ("unspent at a vote", "the same on two votes of one maker", [twice("voted", (A, ONE, by((2, 3, 4)), {}), (B, ONE, by((2, 3, 4)), {}))]),
    ("name in a vote", "the same on a vote for another list", [twice("voted", (A, ONE, by((2, 3, 4)), {}), (B, ONE, borrowed, {}))]),
    ("blocks in a vote", "the same on a vote for another block", [twice("voted", (A, ONE, by((2, 3, 4)), {}), (B, TWO, other_block, {}))]),
    ("sigma at a vote", "the same on a vote under a longer sigma", [shifted]),
    ("given to this pair", "the same where a signer voted for the other list", [twice("voted", (A, ONE, by((2, 3, 4)), {}), (B, ONE, by((0, 3, 4)), {}))]),
    ("coins from the request", "the same with coins from a message", [twice("voted", (A, ONE, by((2, 3, 4)), {}), (B, ((2, 3),), by((2, 3, 4)), {"to score": lambda r, i, q: dict(q, coins=[0, 1])}))]),
    ("distinct", "two attempts read one coin", [same_coin]),
    ("name in the label", "two lists show differences of leaves", [leaves(1)]),
    ("a new name", "the same on one name", [leaves(0)]),
    ("pads on shares", "a relation between two honest scores shows", [relation("plain")]),
    ("pads on links", "the same through the shares of a link", [relation("links")]),
    ("name in the pads", "the same over two lists", [relation("lists")]),
    ("attempt in the pads", "the same over two attempts", [relation("attempts")]),
    ("block in the pads", "the same over two blocks", [across]),
    ("sum of links", "an offset on a pad releases", [at_answer(lambda r, i, q: q, offset=GAP)]),
    ("own link", "the same with another own share", [at_answer(mend(lambda i: 0), offset=GAP)]),
    ("link of the list", "the same with another share of a cheater", [at_answer(mend(lambda i: 4), offset=GAP)]),
    ("shares in the label", "the same with a list for each signer", [at_answer(mend(lambda i: (i + 1) % 5), tuple(ALL), GAP)]),
    ("own score", "another own score releases", [at_answer(lambda r, i, q: dict(q, scores=q["scores"] | {0: (q["scores"][0] + GAP) % P}) if i == 0 else q)]),
    ("window", "a release outside the window", [at_answer(lambda r, i, q: q)]),
    ("the last opening from the pool", "a last opening from a message releases", [at_answer(lambda r, i, q: dict(q, ehat=(r.p[4].pool["ehat"][0] + GAP) % P))]),
    ("the coin follows k", "the last opening of another attempt releases", [other_coin]),
    ("digit test", "a false score releases, with marks and on links", [false_score(False, lambda n, m, s: n.seen.false), false_score(True, lambda n, m, s: n.seen.false)]),
    ("unmarked", "a second verdict on one prover in lists side by side, at Answer and at Toss", [lists_side_by_side(False), keys_side_by_side(False)]),
    (", ".join(LIST), "the same on links", [lists_side_by_side(True), keys_side_by_side(True)]),
    ("approved pool", "less: a pool stands with no approval", [lambda n: make(n, allow=False).ok]),
    ("enough makers", "less: a pool stands on two makers", [lambda n: make(n, L=(0, 4)).ok]),
    ("own samples", "less: a lone honest maker holds a pool with other samples at its place", [lambda n: make(n, L=(2, 3, 4), **{"to takes": other_own}).ok]),
    ("samples in the digest", "less: a pool stands on two lists of samples", [two_lists]),
    ("column test of points", "less: a pool stands on false column sums", [lambda n: make(n, upload=false_sums).ok]),
    ("unmarked at Check", "less: a pool is held on a maker who was marked after Values", [pools_side_by_side(False, "Check")]),
    ("unmarked at Check" + SESSION, "less: the same on links, on an end that has ended", [pools_side_by_side(True, "Check")]),
    ("hash on the key", "less: a list stands on two keys of one prover", [two_keys]),
    ("approved list", "less: a list stands with no approval", [lambda n: Sign(make(n), FOUR, ONE, allow=False).ok]),
    ("coin of the row", "less: a list stands on a coin that is too short", [lambda n: Sign(make(n), FOUR, ONE, row=2).ok]),
    ("sigma at List", "less: a list stands under a longer sigma", [longer]),
    ("coins in the name", "less: two signers score two coins under one name", [mixed]),
    ("echo", "less: two signers commit on two seeds", [split_list]),
    ("one toss", "less: the coordinator chooses the toss on a second list, and on a link of one residue an offset on a pad releases", [chosen("again")]),
    ("own entry", "less: the same with all commitments replaced", [chosen("entry")]),
    ("commitments", "less: the same with a late secret", [chosen("late")]),
    ("unmarked at a vote", "less: a maker votes for a set with a marked member, with marks and on links", [late_vote(False), late_vote(True)]),
    ("votes in the voted form", "less: a maker gives a coin of a plain pool", [lambda n: (lambda s: s.poll((2,), [0]) or bool(s.votes[0]))(Sign(make(n), FOUR, ONE))]),
]
GENERAL = [bent(e0), bent(d0), bent(d0, cheat=True), coins_show("mask"), at_answer(lambda r, i, q: q, offset=GAP), false_score(False, lambda n, m, s: n.seen.false)]
IDLE = [("claims in the digest", "claims in the digest", GENERAL + [two_claims]),
        ("unmarked at the task", "the test on marks at the task, in pools in turn", [in_pools(x, y) for x in (False, True) for y in ("claim", "points")]),
        ("unmarked at List", "the test on marks at List, in lists in turn", [false_score(False, second_verdict), false_score(True, second_verdict)]),
        ("differences before the weights", "differences in the digest alone, since they are kept from a round before the last openings", [bent(d0, fit="early"), bent(d0, fit="early", sent=True), bent(d0, fit="again")]),
        ("differences kept", "kept differences alone, since later ones enter the digest", [bent(d0, fit="again")]),
        ("samples in the tag", "samples in the tag alone, since the echo or the test of the own samples refuses", [bend("takes", "tops", 1, 0, views=x) for x in ((2,), (0, 2), (0, 1, 2))]),
        ("echo of toss 1", "the echo of toss 1 alone, since tags hold the samples and later tags the digest", GENERAL + [bend("takes", "tops", 1, 0), two_lists]),
        ("pads on last openings", "pads on last openings, since the shares of the ideal engine have no other reader", GENERAL + [coins_show("terms"), two_pools()]),
        *((", ".join(x for x in rules if x != y), "the other rules on ends in %s, while this one stays: %s" % (where, z), plays)
          for where, rules, plays in (("a session", ("unmarked at step 5, unmarked at Values, unmarked at Check", *SESSION[2:].split(", ")), [pools_side_by_side(True, y) for y in ("points", "claim", "Check")]),
                                      ("a list", LIST, [lists_side_by_side(True), keys_side_by_side(True)]))
          for y, z in zip(rules, ("the tests on ends", "the end of %s with its end" % where, "the erasure of the end")))]
HONEST = [honest("plain", FOUR), honest("plain", tuple(ALL), eager=(0, 1)), honest("voted", (0, 2, 4), (0, 1, 2, 3)), honest("voted", (1, 2, 3), (0, 1, 2, 4), (1,), links=True), honest("plain", (1, 2, 4), L=(1, 2, 4)),
          honest("plain", (0, 1, 2, 4), L=(0, 1, 2, 4)), false_score(True, stays)]

LIMITS = [("a copied process lets two sets of four read one coin", copied), ("votes for a list that never scores keep all other lists from its coins", burned),
          ("a false term of a maker keeps the others from holding the pool, List refuses, and nobody is marked", nameless("pool")), ("a false secret at Toss ends a list, and nobody is marked", nameless("list"))]

if __name__ == "__main__":
    ok, own = [True], {r for rows in (TABLE, IDLE) for x in rows for r in x[0].split(", ")}
    text = open(__file__.replace("menu_rounds_finished_toy", "_corner_eager_parties")).read()

    def check(line, fine):
        if line.startswith("each rule"):
            left = [r for r in line.replace("]", "").split(" [")[1:] if r in own or '"%s"' % r not in text and r.replace(" ", "_") + "=" not in text]
            line, fine = "each rule of the steps for finished coins stands in a row, and each row names one" + "".join(" [%s]" % r for r in left), not left
        ok[0] = ok[0] and bool(fine)
        print(("ok    " if fine else "FAIL  ") + line, flush=True)
    controls(check, TABLE, IDLE, HONEST, Earth)
    for text_, play in LIMITS:
        check("a limit, under all rules: " + text_, play(Earth(1)))
    print("all checks and controls hold" if ok[0] else "FAILED")
    sys.exit(0 if ok[0] else 1)
