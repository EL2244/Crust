"""The moves of ogive_options.py. A play steers by public values, by the state of cheaters and by flags that have shown, but calls() takes the first joint pass from the game, also where its flags have not shown. A play takes other secrets only through n.have."""
from types import SimpleNamespace

from _ogive_options_chain import *

NINE = tuple(range(1, 10))


def scene(n, r, C, S, pools=1, listed=True, ring=Forms, **more):
    if not (ps := generate(n, Signer, r, C, ring, listed)):
        return None, None
    c = Lead(n, ps)
    pids = [c.pool(S, **dict(dict(J=4096, file=c.ring.file() if r["file"] else None), **more)) for _ in range(pools)]
    if r["packed"]:
        c.lasting()
    return (c, pids) if all(pids) else (None, None)


def free(c, pid): return sorted(set.intersection(*[set(c.p[l].free) for l in c.pools[pid]["who"]]), key=lambda j: (j[1], j[0]))      # marks follow from the requests


def asked(c, pid, places, w, coin=lambda l, name, true: true, who=None, file=None, **more):
    """A list whose places are all asked for in one stage."""
    if got := c.listing(pid, places, b"m", w, **more):
        for l in who or c.pools[pid]["who"]:
            c.ask([l], "flags", dict(name=got[0], start=0, n=len(places), coin=coin(l, *got), **({"file": file(*got)} if file else {})))
        return got[0]


def calls(c, pid, name, early):
    """Each party is called at the first joint pass, or at the first place at which the adversary holds the value."""
    for l in c.pools[pid]["who"]:
        if t := c.p[l].lists.get(name):
            seen, first = t["seen"], c.n.first(t["d"]) if "d" in t else None
            k = next((k for k in seen if any(c.n.have(seen[k]["show"])) and seen[k]["flag"] and seen[k]["sent"]), None) if early else first
            if k in seen:
                c.ask([l], "call", dict(name=name, k=k, value=c.n.have(seen[k]["show"])))
            c.p[l].lists.pop(name, None)


def lists(r, C, S, judge, early=False, count=14, size=8, pools=1, numbers=None, turn=1, ring=Forms):
    """Many lists on true coins. The oldest free attempts are listed again. With turn = 0 all lists name the first pool. The judge is a test of the game, or a function of the coordinator."""
    def play(n):
        c, pids = scene(n, r, C, S, pools, ring=ring)
        for t in range(count if c else 0):
            while len(free(c, pids[0])) < size:
                if not all([c.block(pid, 8 // pools, numbers) for pid in pids]):
                    return False
            if name := asked(c, pids[t * turn % pools], free(c, pids[0])[:size], 3 * r["slots"]):
                calls(c, pids[t * turn % pools], name, early)
        return c and (judge(c) if callable(judge) else getattr(n, judge)())
    return play


def forged(c):
    """Three pairs of three at full size, beside cheater 1. The slots of parties 2 and 3 open on one nonce for two challenges. Does a stock verifier accept a forgery from the piece that they give?"""
    me, seen, by = c.p[1], {}, {}
    for b in c.n.opened("slot"):
        seen.setdefault((b["name"], b["tilde"], b["d"], b["k"]), {})[b["who"]] = b["holds"]["high"]
    for (j, tilde, d, k), half in seen.items():
        if len(half) == 2:
            x, ch = me.pools[j[0]], ml.sample_in_ball(PS, tilde)
            z0, z2 = [ml.times(ch, x["share"][G][:1280]) * pow(3, -1, P) % P for G in ((1, 2), (3, 1))]      # the known nonces drop out of a difference
            low = half[3] - z2[640:] + c.ring.stream(x["common"], P, 640, "blind", [d, k])
            by.setdefault(j, {})[tilde] = ch, np.r_[low, half[2] + half[3] - z0[640:] - z2[640:]]
    for two in by.values():
        if len(two) > 1:
            (a, y), (b, z) = list(two.values())[:2]
            piece = np.linalg.solve(ct.matrix(a - b).astype(float), ((y - z + P // 2) % P - P // 2).reshape(5, 256).T.astype(float)).T.ravel()
            return ct.forges(SimpleNamespace(pk=c.pub["pk"]), np.rint(piece).astype(np.int64) + sum(me.key["pieces"].values())[:1280])
    return False


def unasked(C, who, approvers):
    """Some honest party has sent no List, and the cheaters form the pieces of their own groups. Does party 1 take the coin, and is it the coin that comes once all have listed?"""
    def play(n):
        c, (pid,) = scene(n, row("groups"), C, NINE)
        name, coin = c.listing(pid, places := c.block(pid, 4), b"m", approvers=approvers, who=who)
        coin.update({G: c.p[l].piece(c.p[l].pools[pid], G, name) for l in C for G in c.p[l].pools[pid]["own"]})
        taken = c.ask([1], "flags", dict(name=name, start=0, n=1, coin=coin))
        c.ask(set(NINE) - set(who), "listing", dict(pid=pid, S=NINE, approvers=approvers, w=0, places=places, msg=b"m"))
        return bool(taken) and all(n.true[name, G] == x for G, x in coin.items())
    return play


def forge(r, C, S, approvers, ring=Forms, lacked=None):
    """A signature with no honest approval. At full size a stock verifier accepts it. If the shares of S leave out a piece, a cheater who holds it adds its term to the response."""
    def play(n):
        c, pids = scene(n, r, C, S, ring=ring)
        if c and lacked:
            join, piece = c.join, c.ring.high(c.p[C[0]].key["pieces"][lacked - 1])
            c.join = lambda pid, d, k, pick, parts: (join(pid, d, k, pick, parts)[0] + c.ring.times(pick[1], piece),)
        return bool(c and c.sign(pids, b"never approved", 8, 3 * r["slots"], approvers=approvers, approve=False))
    return play


def named(c, pid, places): return lambda name, coin, file=None: (x := c.ring.pick(c.pub, c.ring.mu(c.pub, b"m"), c.stock[places[0]], (coin, name, 0), file or c.pools[pid]["file"])) and x[0][0] < 16
def hits(n): return len({b["d"] for b in n.opened("body") if b["k"] == 0 and b["tilde"][0] < 16})


def chosen(r, C, S, group, who=None):
    """The adversary tries values for one piece of the coin until the first challenge starts with four zero bits. It must show its flag there in four lists of four."""
    def play(n):
        c, (pid,) = scene(n, r, C, S)
        for t in range(4):
            places, G, memo = c.block(pid, 2), c.pools[pid]["groups"][group], {}
            fits = named(c, pid, places)
            false = lambda l, name, true: memo.setdefault(name, next(x for u in range(999) if fits(name, x := {**true, G: H("try", t, u)})))
            asked(c, pid, places, 3 * r["slots"], false, who)
        return hits(n) == 4
    return play


def two_coins(r, C, S):
    """Each honest holder of the hidden group is told another false piece for a group that it lacks."""
    def play(n):
        c, (pid,) = scene(n, r, C, S)
        for t in range(4):
            lacked = lambda l: next(G for G in c.pools[pid]["groups"] if l not in G)
            asked(c, pid, c.block(pid, 2), 3 * r["slots"], lambda l, name, true: {**true, lacked(l): H("false", t, l)})
        return n.twice()
    return play


def counted(n):
    """The adversary forms the fill as far as it can, from what it held before the reply. Do the other slots count the passes of an honest signer, in each list?"""
    c, (pid,) = scene(n, row("three", N=3), (2,), (1, 2, 3))
    seen = []
    for t in range(12):
        name, coin = c.listing(pid, c.block(pid, 4), b"m", 3)
        out, x = c.p[1].flags(name=name, start=0, n=4, coin=coin), c.p[1].lists[name]
        seen.append((sum(s != xors(*map(n.have, f)) for s, f in zip(out["slots"], x["fill"])), x["used"]))
        n.show(out)
    return all(a == b for a, b in seen) and len(set(seen)) > 1


def spare(S):
    """Three pairs, N = 4. Does party 1 keep a pool on S?"""
    def play(n):
        c = Lead(n, generate(n, Signer, row("three", N=4, T=2), (4,)))
        run = c.ask([1], "toss", dict(gid=c.gid, S=S, J=16))
        return bool(run and c.ask([1], "keep", dict(run=run[1], strings={l: run[1][0] if l == 1 else n.rng.bytes(48) for l in S})))
    return play


def carried(shift):
    """Each pair lists on its own. Cheater 3 carries party 4 through Flags and Call on false numbers for the hidden pair."""
    def play(n):
        c, (pid,) = scene(n, row("pairs", packed=True, slots=True, grid=1), (3,), (1, 2, 3, 4))
        for t in range(14):
            if not (places := c.block(pid, 8, lambda l, true: {g: [e + shift * (l > 2 and l not in g) for e in v] for g, v in true.items()})):
                return False
            for who in ((3, 4), (1, 2)):
                name = c.listing(pid, places, b"m", 3, who=who)[0]
                coin = {(1, 2): H("any", t), (3, 4): n.have(c.p[3].piece(c.p[3].pools[pid], (3, 4), name))}
                for l in who:
                    c.ask([l], "flags", dict(name=name, start=0, n=8, coin=coin))
                calls(c, pid, name, True)
        n.memo = sum(b["open"] and b["kind"] == "slot" and b["who"] == 4 for b in n.boxes)
        return n.beyond()
    return play


def no_piece(n): return bool(generate(n, Signer, row("groups", teams=((1, 2, 3, 4, 5), (6, 7, 8, 9))), (1, 6))) and not n.keyvars


def overlap(n): return bool(generate(n, Signer, row("groups", N=8, teams=((1, 2, 3), (1, 4, 5), (6, 7, 8))), (1, 6))) and not n.keyvars


def one_team(n):
    """Open of the lasting mask by a worker set, and by the cheater with its team mate."""
    c = Lead(n, generate(n, Signer, row("pairs", packed=True), (3,)))
    c.lasting((1, 4))
    c.lasting((3, 4))
    return n.falls()


def small_universe(n):
    c, _ = scene(n, row("pairs", packed=True, N=5, teams=((1, 2), (3, 4, 5)), universe=(1, 2, 3, 4)), (5,), (1, 2, 3, 4), listed=False)
    return bool(c) and n.falls()


def classes(n):
    """Both groups are honest. Does the view fix the difference of their classes?"""
    c, (pid,) = scene(n, row("pairs", packed=True, N=5, teams=((1, 2), (3, 4, 5))), (5,), (1, 2, 3, 4))
    j = c.block(pid, 1)[0]
    return n.sees(c.ring.low(c.p[1].free[j]["y"][1, 2]) - c.ring.low(c.p[3].free[j]["y"][3, 4]))


def two_files(how, r, C=(3,), S=(1, 2, 3, 4)):
    """Under local tests two holders of one nonce steer by two files, at full size. Where pid hashes the own digest of the file, they form two names, share no stream, and the move ends."""
    def play(n):
        one, other = Values(n, r).file(), Values(n, r).file()
        told = None if how == "later" else lambda l: dict(file=other if l == 1 else one, **({"digest": H(one)} if how == "digest" else {}))
        c, pids = scene(n, r, C, S, ring=Values, file=one, told=told)
        if c and how == "later":
            c.ask([1], "toss", dict(gid=c.gid, S=S, J=16, file=other))
        for t in range(4 if c else 0):
            asked(c, pids[0], c.block(pids[0], 2), 3 * r["slots"])
        return bool(c) and n.twice()
    return play


def table(default, entries=()):
    cut = lambda g: np.clip(np.rint(g), -127, 127).astype(np.int8).tobytes()
    return (bytes(8) + cut(default) + b"".join(H(w)[:8] + cut(g) for w, g in entries)).ljust(FILE, b"\1")


def late_file(r):
    """The file comes after the coin, at full size. The adversary tries files until the first challenge starts with four zero bits.
    Two pairs must show a flag there, and under a joint test both honest signers must pick it, in four lists of four."""
    def play(n):
        c, (pid,) = scene(n, r, (3,), tuple(range(1, r["N"] + 1)), ring=Values)
        picked = 0
        for t in range(4):
            places, memo = c.block(pid, 2), {}
            fits = named(c, pid, places)
            file = lambda name, coin: memo.get(name) or memo.setdefault(name, next(x for _ in range(999) if fits(name, coin, x := c.ring.file())))
            if r["teams"]:
                asked(c, pid, places, 0, file=file)
            else:
                name, coin = c.listing(pid, places, b"m")
                c.ask((1, 2), "score", dict(name=name, coin=coin, file=file(name, coin)))
                one, other = n.picks[name, 1, 0][1], n.picks[name, 2, 0][1]
                picked += bool(one) and one[0] == other[0] and one[0][0] < 16
        return (hits(n) if r["teams"] else picked) == 4
    return play


def known(c, pid, j): return sum(lean(k, c.p[3].pools[pid]["toss"], j) for k in c.p[3].pools[pid]["k"].values())


def leaning(c, pid, places):
    """A stand-in for the part of the known counts that reads the challenge, in deviations, at picks that both honest signers hold. It reads the 16 signs by which a file ranks values."""
    name, coin = c.listing(pid, places, b"m")
    c.ask((1, 2), "score", dict(name=name, coin=coin))
    picks = [(c.n.picks[name, 1, k], c.n.picks[name, 2, k]) for k in range(len(places))]
    return [known(c, a[0][0], a[0][1]) @ signs(a[1][0]) / sqrt(32) for a, b in picks if a[1] and a[1][0] == b[1][0]]


def after_toss(n):
    """The file comes once the second toss is open, and leans along the sum of the known scores of a pool of 16."""
    c, _ = scene(n, row("joint", N=3, file=True), (3,), (1, 2, 3), 0)
    out = []
    for t in range(8):
        def late(runs, kept):
            x = c.p[3].runs.get(runs[3]) or next(x for x in c.p[3].pools.values() if x["late"] == kept[3])
            toss = H("coins", x["pid"], kept)
            return dict(file=table(10 * sum(lean(k, toss, j) for k in x["k"].values() for j in range(16))))
        pid = c.pool((1, 2, 3), 16, n.rng.bytes(FILE), late)
        out += leaning(c, pid, c.block(pid, 16))
    return np.mean(out) > 0.33


def named_pool(n):
    """A block opens. Then a second pool names a file with a vector for each of its sums, and a list on this pool holds these attempts."""
    c, (pid,) = scene(n, row("joint", N=3, file=True), (3,), (1, 2, 3))
    out = []
    for t in range(2):
        places = c.block(pid, 16)
        out += leaning(c, c.pool((1, 2, 3), 16, table(np.zeros(16), [(c.stock[j], 30 * known(c, *j)) for j in places])), places)
    return np.mean(out) > 1


def walk(r, C, S):
    """A coordinator that changes fields, replays values, leaves parties out, calls early, names other files and restarts parties. True if a claim breaks."""
    def play(n):
        c, pids = scene(n, r, C, S, 2)
        g, who, old = n.rng, c.pools[pids[0]]["who"], []
        some = lambda: [l for l in who if g.random() < 0.8] if g.random() < 0.2 else who
        for t in range(16):
            if g.random() < 0.05:
                c.p[int(g.choice(who))].restart()
                pids = [c.pool(S, 4096, g.bytes(FILE) if r["file"] else None) for _ in pids]
            if r["file"] and g.random() < 0.3:
                c.ask([int(g.choice(who))], "toss", dict(gid=c.gid, S=S, J=16, file=g.bytes(FILE)))
            pid, shift = pids[g.integers(2)], int(g.random() < 0.2)
            if len(held := [j for j in free(c, pid) if j[0] in pids]) < 8:
                c.block(pids[g.integers(2)], 8, lambda l, true: {G: [e + shift * (l not in G) for e in v] for G, v in true.items()})
                continue
            G, how = c.pools[pid]["groups"][g.integers(len(c.pools[pid]["groups"]))], g.integers(10)
            told = set(([int(g.choice(who)), *n.C], set(who) - (set(G) - n.C), set(who) - ({int(g.choice(G))} - n.C), who)[how] if how < 4 else ())      # who gets a false piece
            false = old[g.integers(len(old))][G] if old and g.random() < 0.5 else g.bytes(32)

            def coin(l, name, true):
                old.append(true)
                return {**true, G: false} if l in told else true
            places = [held[x] for x in g.permutation(len(held))[:g.integers(1, 9)]]
            if name := asked(c, pid, places, int(g.integers(1, 4)) * r["slots"], coin, sorted(told & set(who)) if told and g.random() < 0.5 else some(), (lambda *a: g.bytes(FILE)) if r["file"] and g.random() < 0.3 else None):
                calls(c, pid, name, g.random() < 0.5)
        n.memo = sum(n.first(d) is not None for d in n.lists)
        return bool(n.dead() or n.stray() or n.twice() or n.beyond() or n.fixes())
    return play
