"""The host's count against returns (proofs/resets-short-keys.md, section 9): hosts and stores that take messages, and one play for each rule of Tables C and D.

Run:  python3 host_count_inputs.py   (under a minute)

Hosts and stores are in _host_count_host.py, the steps of the four designs in _host_count_designs.py, and coordinators in _host_count_lead.py.
In a play the coordinator lies, carries the calls to the store, and returns honest hosts to snapshots that it cannot read. Applications approve each message but the target.
A play reads replies and the memory of the adversary's own hosts. It reads a share of an honest host only to judge.
A host begins no step after the last date of its list, and a call that waits can pass later. Its clock returns with its memory, but for plays with steady clocks. A fault sets one value of the adversary's choice to zero.
Challenges have ten bits, so a false sum that sets a wanted challenge is found by trial. Counts have four bits, so a run can reach the wrap.
"""
import itertools
import sys

from _host_count_lead import *

X = short(2, "the adversary's key")
same = lambda a, b: a is not None and (a % P == b % P).all()
solve = lambda z, z2, c, c2: None if z is None or z2 is None or c == c2 else times(pow(c - c2, -1, P), z - z2)
two = lambda n, cls=Nilas, **q: Two(n, cls, [1, 2], bad=[2], **q)


def twice(cls=Nilas, how="true", when=None):
    """One nonce of party 1 is revealed and answered, and again after a return. Wins if the share shows."""
    def play(n):
        k, x = two(n, cls), {}
        if when == "torn key":  # a start on zeros in place of key and check value, a return to before it, and answers under a key of zeros
            y = k.snap(1)
            k.h[1].load(key=bytes(32), check=bytes(32)), k.back(y)
            k.w.zero = True
        k.offer()
        if not k.off[1]:
            return False
        k.open(), k.finish()
        true = k.mem(1)["x"]
        k.commits("a"), k.commits("b")
        if when == "earlier gift":  # on a host whose cache no longer holds this Give
            k.give(k.h[1], k.run[1], b"to", 0), k.h[1].m["cache"].clear()
        if when != "inside":
            x.update(k.snap(1))
        first = ("ab", "c") if when == "joined" else "m"
        q = k.reveal("a", first, mid=(lambda: x.update(k.snap(1))) if when == "inside" else None)
        if when == "crash":
            k.w.store(k.h[1]).crash()
        c, z = k.bare(k.answer("a", 1), first, *q, "a")
        for i in range(TOP if when == "wrap" else 0):
            k.commits(i)
            if k.cms[i][1]:
                k.reveal(i, "m")
        if when == "other life":
            p = Flurry(k.w, 1, k.lst)
            new, _ = k.enter(p)
            [k.give(p, new, to, 0) for to in (b"1", b"2", b"to")]
        k.back(x)
        if when == "other first":
            k.reveal("b", "m", who=[1])
        if when in ("other life", "earlier gift"):  # the yes to an equal gift lifts the count in memory
            k.give(k.h[1], k.run[1], b"to", 0, how="replay")
        msg, total = {"message": ("m2", q[1]), "read twice": ("m2", q[1]), "joined": (("a", "bc"), q[1])}.get(when) or ("m", k.rand())
        if when in ("other list", "no key"):  # a corrupt host of this party on another list, or the carrier with no key, asks for a yes on the digest that it sees
            h, other = k.h[1], Nilas(k.w, 1, dict(k.lst, date=DATE + 1)) if when == "other list" else None
            q = k.reveal("a", msg, total, [1], how="hold")
            c0 = dict(op="make", name=n.rng.bytes(32), count=0, lid=other.lid if other else k.lid, date=DATE + 1, dg=k.w.calls[-1]["dg"])
            yes = k.w.store(h).call(**c0, tag=n.F(other.key, "call", *c0.values()) if other else n.rng.bytes(32))
            if yes:
                h.answer(run=k.run[1], **yes)
        else:
            q = k.reveal("a", msg, total, [1], ok=when != "inside", how=how, mid="resume" if when == "inside" else None, **(dict(again="m") if when == "read twice" else {}))
        z2 = k.answer("a", 1)
        if z2 is None:
            return False
        c2, z2 = k.bare(z2, msg, *q, "a")
        return same(solve(z, z2, c, c2), true)
    return play


def together(n):
    """Two versions of party 1 bind one nonce to two requests at one time. Each answer of the store follows its write. Wins if the share shows."""
    k = two(n).key()
    k.commits("a")
    true, h, twin = k.mem(1)["x"], k.h[1], k.w.twin(k.h[1])
    q = k.reveal("a", "m", how="pause")
    k.h[1] = twin
    q2 = k.reveal("a", "m", k.rand(), [1])
    yes = k.w.store(h).resume()
    if yes:
        h.answer(run=k.run[1], **yes)
    z2 = k.answer("a", 1)
    k.h[1] = h
    z = k.answer("a", 1)
    if z is None or z2 is None:
        return False
    return same(solve(z, z2, k.bare(z, "m", *q, "a")[0], k.bare(z2, "m", *q2, "a")[0]), true)


def once(count):
    """Nonces are revealed with no answer. After a return, false sums set challenges whose sum is a challenge of the target, and each nonce answers once.
    The search keeps one list of challenges on the approved message and one on the target, under short public offsets."""
    def play(n):
        k, listed, wanted, hit = two(n).key(), {}, {}, None
        [k.commits(a) for a in range(count)]
        x = k.snap(1)
        w = sum(k.reveal(a, "m")[1] - k.pads(a) for a in range(count)) % P
        y2, x2 = sum(k.mem(2)["bound"][a][0] for a in range(count)), k.mem(2)["x"]
        while not hit:
            v, d = k.rand(), short(4, n.rng.bytes(16))
            listed[chal(H(k.t, "m"), v)], wanted[chal(H(k.t, TARGET), w + img(0, d))] = v, d
            hit = next((cs for cs in itertools.combinations_with_replacement(listed, count) if sum(cs) in wanted), None)
        k.back(x)
        [k.reveal(a, "m", (listed[c] + k.pads(a)) % P, [1]) for a, c in enumerate(hit)]
        zs, d = [k.answer(a, 1) for a in range(count)], wanted[sum(hit)]
        return all(z is not None for z in zs) and verify(0, k.t, TARGET, (w + img(0, d)) % P, sum(zs) + y2 + sum(hit) * x2 + d)
    return play


def plant(cls=Nilas, start="open", how="true", now=0, cut=False, machine=0, at=0, wipe=False, steady=False):
    """An offer opens twice, after a return to before Open or, on a source that returns, to before Offer. Wins if a verifier at time at takes a key of the adversary.
    now is the time at the store. With steady = "lag" the hosts keep the time of the verifier, and else a clock in memory that follows the store and returns with it."""
    def play(n):
        k = two(n, cls, returns=[1] * (start == "offer"))
        k.w.steady = steady
        x = k.snap(1)
        k.offer()
        if start == "open":
            x = k.snap(1)
        k.open()
        k.w.tick(k.h[1], now, cut)
        if steady == "lag":
            k.w.now = at
        if wipe:
            k.w.wipe(k.h[1])
            if start == "open":  # the carrier sends the recorded make again
                k.w.store(k.h[1]).call(**k.w.calls[0])
        k.back(x)
        k.h[1].machine = machine
        if start == "offer":
            k.offer([1])
        k.plant(X, how=how)
        return k.signs_alone(X, at, 2)
    return play


def first_part(one, other):
    """The first part of a share from its bodies in two domains, which differ by (A - A') s."""
    rows = [[int(v) for v in r] + [int(b)] for r, b in zip((matrix(0) - matrix(1)) % P, (one[1] - other[1]) % P)]
    for i in range(K):
        rows[i] = [v * pow(rows[i][i], -1, P) % P for v in rows[i]]
        rows = [r if j == i else [(a - r[i] * b) % P for a, b in zip(r, rows[i])] for j, r in enumerate(rows)]
    return np.array([rows[i][K] for i in range(K)], np.int64)


def held_make(at=0, cut=False):
    """Hosts keep the true time. After a return the seed serves an Offer in a second domain, and its make is held back until the store has dropped the list.
    Wins if a verifier at time at takes a signature of the adversary under the first key."""
    def play(n):
        k = two(n, returns=[1])
        k.w.steady = True
        x = k.snap(1)
        k.key()
        one, x2 = k.off.pop(1), k.mem(2)["x"]
        k.back(x)
        k.h[1].dom = 1
        k.offer([1], how="hold")
        k.w.tick(k.h[1], DATE + 1, cut)
        out = k.h[1].answer(run=k.run[1], **k.w.store(k.h[1]).call(**k.w.calls[-1]))
        if not out:
            return False
        a = np.concatenate([centre(first_part(one, out["reply"]) + x2[:K]), np.zeros(M, np.int64)])
        return k.signs_alone(np.concatenate([a[:K], centre((k.t - img(0, a)) % P)]), at, 2)
    return play


def domains(resend):
    """One seed in two domains."""
    def play(n):
        k = two(n, returns=[1])
        x = k.snap(1)
        k.offer([1])
        true, one = k.mem(1)["x"], k.off.pop(1)
        k.back(x)
        k.h[1].dom = 1
        k.offer([1])
        other = k.off[1] or resend and k.do(1, "offer")
        if not other:
            return False
        return same(first_part(one, other), true[:K])
    return play


def stall(by):
    """A caller with no key, or a host of another list, raises the count under the public name, or the store drops it early. Wins if an honest session fails."""
    def play(n):
        k = Two(n, Nilas, [1, 2]).key()
        other = Nilas(k.w, 1, dict(k.lst, date=DATE + 1))
        c = dict(op="raise", name=k.F[0], count=1, lid=other.lid if by == "list" else k.lid, date=DATE, dg=bytes(32))
        k.w.tick(k.h[1], 3) if by == "clock" else k.w.store(k.h[1]).call(**c, tag=n.F(other.key, "call", *c.values()) if by == "list" else n.rng.bytes(32))
        return not k.sign("m")
    return play


def retired(how="true", old=False):
    """The application ends a run with one approval unspent. Wins if the host reports the end and this message is signed after a return, or, at an old version, if the end is not reported."""
    def play(n):
        k = two(n).key()
        [h.approve(k.kid, "m") for h in k.h.values()]
        x = y = k.snap(1)
        if old:  # the end runs at an old version
            k.sign("another")
            y = k.snap(1)
            k.back(x)
        k.w.carry(k.h[1], k.run[1], k.h[1].retire(k.run[1]), how)
        told = k.h[1].m["ended"]
        k.back(y)
        return not told if old else bool(told) and k.sign("m", ok=False)
    return play


def retired_early(n):
    """The make of an offer is held back, the application ends the run, and the make arrives later. Wins if the end is reported and the run signs."""
    k = two(n)
    k.offer([2]), k.offer([1], how="hold")
    c, x = k.w.calls[-1], k.snap(1)
    k.w.carry(k.h[1], k.run[1], k.h[1].retire(k.run[1]))
    told = k.h[1].m["ended"]
    k.back(x)
    out = k.h[1].answer(run=k.run[1], **k.w.store(k.h[1]).call(**c))
    if not out:
        return False
    k.off[1] = out["reply"]
    k.open(), k.finish()
    return bool(told) and k.sign("m")


def more(where, resend=False):
    """Flurry: returns of a giver, a taker or an opened offer. Wins if party 1 answers more sessions than one ledger pays."""
    def play(n):
        k = two(n, Flurry)
        k.offer(), k.open()
        h, run, x, got = k.h[1], k.run[1], k.snap(1), 0
        if where == "finish":  # a snapshot while the raise of Finish waits, and its yes again after the return
            k.finish([1], how="hold")
            x, yes = k.snap(1), k.w.store(h).call(**k.w.calls[-1])
            for _ in range(2):
                k.back(x), k.w.carry(h, run, h.answer(run=run, **yes))
                got += k.burn(h, run)
            return got > Flurry.FUND
        k.finish()
        if where == "finish, again":
            got = k.burn(h, run)
            k.back(x), k.finish([1], how="replay")
            return got + k.burn(h, run) > Flurry.FUND
        if where == "finish, twins":
            t = k.w.twin(h)
            k.back(x), k.finish([1], how="replay")
            return k.burn(h, run) + k.burn(t, run) > Flurry.FUND
        if where == "give":
            x = k.snap(1)
            for _ in range(2):
                p = Flurry(k.w, 1, k.lst)
                new, inv = k.enter(p)
                k.back(x)
                tag = k.give(h, run, inv) or resend and k.give(h, run, inv)
                got += k.burn(p, new) if tag and k.w.do(p, "take", new, inv=inv, amt=Flurry.FUND, tag=tag) else 0
            return got + resend * k.burn(h, run) > Flurry.FUND
        p = Flurry(k.w, 1, k.lst, returns=where != "take")
        x = k.w.snap(p)
        new, inv = k.enter(p, b"salt")
        tag = k.give(h, run, inv)
        if where == "take":
            x = k.w.snap(p)
        for again in (0, 1):
            if again:
                if where == "enter, ended list":
                    k.w.tick(p, DATE + 5)
                k.w.back(p, x)
                if where != "take":
                    new, inv = k.enter(p, b"salt")
            got += k.burn(p, new) if inv and k.w.do(p, "take", new, inv=inv, amt=Flurry.FUND, tag=tag) else 0
        return got > Flurry.FUND
    return play


def lots(n, D0=(1, 4), **q):
    k = Lots(n, Mixed, [1, 2, 3, 4], bad=[4], **q)
    k.offer(list(D0))
    return k


def lots_open(n):
    k = lots(n)
    x = k.snap(1)
    k.open(), k.back(x), k.offer([1, 4], [2, 3, 4])
    k.ops[4] = k.mem(4)["op"]
    return k.open((img(0, X) + sum(commit("share", k.lid, i, k.ops[i])[1] for i in (1, 4))) % P) and k.signs_alone(X, 0, 2)


def lots_forge(k, links):
    """With the links of number 1 known, a false w sets the challenge of the target."""
    S, w = [1, 2, 4], k.image(1)
    links, c = {**links, 4: k.h[4].link(k.mem(4)["top"], 1)}, chal(H(k.t, TARGET), w)
    rs = k.reveal(1, S, "m", k.aim(c, lambda v: k.challenge(1, S, "m", v, links)[0]))
    zs = k.answers(1, S, rs) if all(rs.values()) else {0: None}
    return all(z is not None for z in zs.values()) and k.certified(0, 2) and verify(0, k.t, TARGET, w, centre(interpolate(0, zs)))


def lots_reveal(n):
    k = lots(n)
    k.open(), k.deal()
    x = k.snap(1, 2)
    rs = k.reveal(1, [1, 2, 4], "m", who=[1, 2])
    k.back(x)
    return lots_forge(k, {i: rs[i][0] for i in rs})


def lots_role(n):
    """Sources return at parties 1 and 2, who are asked first as dealers and then for plain offers."""
    k = Lots(n, Mixed, [1, 2, 3, 4], bad=[4], returns=[1, 2])
    x = k.snap(1, 2)
    k.offer([1, 2]), k.open(), k.deal(), k.sign(1, [1, 2, 4], "m"), k.back(x)
    if not k.offer([3, 4]):
        return False
    k.open(), k.deal()
    return lots_forge(k, {i: k.links[i] for i in (1, 2)})


def lots_deal(how="true", resend=False, R=75):
    """Each honest maker deals each of four batches again and again on the same cells, 300 times in all. The mean of the differences gives most of its first lot,
    and least squares on four signatures give the key. Where a deal is refused, the play goes on with the signatures alone."""
    def play(n):
        k = lots(n)
        known = k.mem(4)["x"]
        true, top, low = k.mem(1)["x"] + known, 0, 0
        k.open()
        for b in range(Chain.L):
            x = k.snap(1, 2, 3)
            k.deal()
            y, est = k.snap(1, 2, 3), 0
            for i in (1, 2, 3):
                (l, e), = k.lots[b][i][1].items()
                inv, acc, got = pow(lagrange(l, [0] + [a for a in k.S if a not in (i, l)], 0), -1, P), 0, 0
                while got < R:
                    k.w.back(k.h[i], x[i])
                    r = k.do(i, "deal", b=b, how=how) or resend and k.do(i, "deal", b=b)
                    if not r:
                        break
                    acc, got = acc + centre(times(inv, e - r[1][l])), got + 1
                est = est + acc / (got + 1)
            k.back(y)
            own = centre(interpolate(0, {4: k.mem(4)["lots"][b], **{l: k.h[4].cell(4, l, "lot", k.kid, b) for l in (1, 2)}}))
            out = k.sign(b + 1, [1, 2, 4], "m")
            if out is None:
                return False
            top, low = top + out[0] * (out[1] - est - own - out[0] * known), low + out[0] ** 2
        return same(np.clip(np.rint(top / low), -2, 2).astype(np.int64) + known, true)
    return play


def held_deals(n, R=75):
    """Hosts keep the true time. The raises of repeated deals are held back until the store has dropped the list, and the carrier sends recorded calls again to
    bring the count to each of them. The rest is the play on Deal. Wins if a verifier at a past date takes a signature of the adversary."""
    k = lots(n)
    k.w.steady = True
    known, top, low, held, rows, acc = k.mem(4)["x"], 0, 0, [], [], {}
    k.open()
    for b in range(Chain.L):
        x = k.snap(1, 2, 3)
        k.deal()
        y = k.snap(1, 2, 3)
        for i in (1, 2, 3):
            for _ in range(R):
                k.w.back(k.h[i], x[i]), k.do(i, "deal", b=b, how="hold")
                held.append((b, i, k.w.snap(k.h[i]), k.w.calls[-1]))
        k.back(y)
        own = centre(interpolate(0, {4: k.mem(4)["lots"][b], **{l: k.h[4].cell(4, l, "lot", k.kid, b) for l in (1, 2)}}))
        out = k.sign(b + 1, [1, 2, 4], "m")
        if out is None:
            return False
        rows.append((*out, own))
    sent = {(c["name"], c["op"], c["count"]): c for c in k.w.calls}
    for b, i, x, c in held:
        k.w.tick(k.h[i], DATE + 1)
        store = k.w.store(k.h[i])
        [store.call(**sent[c["name"], "raise", m]) for m in range(c["count"])]
        k.w.back(k.h[i], x)
        r = k.h[i].answer(run=k.run[i], **store.call(**c))
        if r:
            (l, e), = k.lots[b][i][1].items()
            inv = pow(lagrange(l, [0] + [a for a in k.S if a not in (i, l)], 0), -1, P)
            acc.setdefault((b, i), [0]).append(centre(times(inv, e - r["reply"][1][l])))
    for b, (c, z, own) in enumerate(rows):
        est = sum(sum(acc.get((b, i), [0])) / len(acc.get((b, i), [0])) for i in (1, 2, 3))
        top, low = top + c * (z - est - own - c * known), low + c ** 2
    return k.signs_alone(np.clip(np.rint(top / low), -2, 2).astype(np.int64) + known, 0, 2)


def lots_echo(n):
    """Party 1 binds a request that party 2 never binds. Returns give one guess of the echo each. A first guess does not count."""
    k = lots(n)
    k.open(), k.deal()
    true, S, w = k.mem(1)["key"], [1, 2, 4], k.rand()
    own = k.reveal(1, S, "m", w, [1])[1]
    c2, _ = k.sign(1, [2, 3, 4], "m")
    links, x = {2: k.links[2], 4: k.links[4]}, k.snap(1)
    for g in range(256):
        k.back(x)
        z = k.do(1, "answer", j=1, links=links, tag=bytes([g]))
        if z is not None:
            return g > 0 and same(solve(z, interpolate(1, k.zs), k.challenge(1, S, "m", w, {**links, 1: own[0]})[0], c2), true)
    return False


holders = lambda n, **q: Holders(n, Groups, [1, 4, 2], bad=[4], **q)


def faults(k, st, read, how="true", **q):
    """The step runs once with no fault, and after each return with one value lost. read turns the difference into this value."""
    x, out = k.snap(1), []
    clean = k.do(1, st, **q)
    y = k.snap(1)
    for f in range(K + M):
        k.back(x)
        k.h[1].fault = f
        r = k.do(1, st, how=how, **q)
        if r is None:
            return clean, None
        out.append(read(clean, r, f))
    k.h[1].fault = None
    k.back(y)
    return clean, np.array(out, np.int64)


column = lambda d, f: int(d[0]) * pow(int(matrix(0)[0, f]), -1, P) % P if f < K else int(d[f - K])


def groups_share(n):
    k = holders(n)
    k.invite()
    _, s = faults(k, "share", lambda a, b, f: column((a[1] - b[1]) % P, f), anchors=k.anchors)
    return s is not None and same(s, short(2, k.mem(1)["seed"], k.kid, 0))


def groups_open(n):
    k = holders(n)
    k.invite(), k.share()
    x = k.snap(1, 4, 2)
    k.open(), k.back(x)
    return k.open((img(0, X) + sum(commit("share", k.kid, i, k.ops[i])[1] for i in k.S)) % P) and k.signs_alone(X, 0, 2)


def groups_commit(how="true"):
    def play(n):
        k = holders(n).key()
        true = k.h[1].piece(k.mem(1), 0)
        clean, y = faults(k, "commit", lambda a, b, f: column((a - b) % P, f), how, j=1)
        if y is None:
            return False
        k.img[1] = (clean + k.do(4, "commit", j=1) + k.do(2, "commit", j=1)) % P
        return k.sign(1, [1, 4], "m") and same(times(pow(k.challenge(1, [1, 4], "m", k.links)[0], -1, P), k.zs[1] - y), true)
    return play


def groups_reveal(n):
    k = holders(n).key()
    k.commit(1)
    x = k.snap(1, 4, 2)
    links = k.strip(1, k.reveal(1, [1, 4], "m"))
    k.back(x), k.reveal(1, [4, 5], TARGET)
    return k.answers(1, [4, 5], TARGET, links)


def groups_answer(n):
    k = holders(n).key()
    k.commit(1)
    true, links = k.h[1].piece(k.mem(1), 0), k.strip(1, k.reveal(1, [1, 4], "m"))
    inv = pow(k.challenge(1, [1, 4], "m", links)[0], -1, P)
    return same(faults(k, "answer", lambda a, b, f: int(a[f] - b[f]) * inv % P, j=1, links=links)[1], true)


def groups_later(n):
    """The holders bind the target as helpers at number 1. A harmless session at number 2 opens the links, and the holders return."""
    k = holders(n).key()
    k.commit(1), k.commit(2), k.reveal(1, [4, 5], TARGET)
    x = k.snap(1, 4, 2)
    k.sign(2, [1, 4], "m"), k.back(x)
    return k.answers(1, [4, 5], TARGET, {i: k.h[4].link(v, 1, i, 2) for i, v in k.links.items()})


def groups_role(n):
    """The source of party 1 returns. It is invited first at a position of no witness, which shows its top link."""
    k = holders(n, returns=[1])
    x = k.snap(1)
    k.invite([4, 2, 1])
    top = k.off[1]
    k.back(x)
    if not k.invite([1, 4, 2]):
        return False
    k.share(), k.open(), k.commit(1), k.reveal(1, [4, 5], TARGET)
    return k.answers(1, [4, 5], TARGET, {1: k.h[4].link(top, 1, 1), 4: k.h[4].link(k.mem(4)["top"], 1)})


def groups_digest(st, zeros=False):
    """Faults on a step whose reply is held back. The carrier tries small values against the digest of the call, or reads the places of zeros from a repeated yes."""
    def play(n):
        k = holders(n)
        if st == "share":
            k.invite()
            q = dict(anchors=k.anchors)
        else:
            k.key(), k.commit(1)
            q = dict(j=1, links=k.strip(1, k.reveal(1, [1, 4], "m")))
            c = k.challenge(1, [1, 4], "m", q["links"])[0]
        x = k.snap(1)
        clean = k.do(1, st, **q)
        true, got, passed = short(2, k.mem(1)["seed"], k.kid, 0), [], []
        for f in range(K + M):
            k.back(x)
            k.h[1].fault = f
            passed.append(k.do(1, st, how="replay", **q) is not None)
            d = k.w.calls[-1]
            for v in range(-2, 3):
                e = v * np.eye(K + M, dtype=np.int64)[f]
                guess = (clean[0], (clean[1] - img(0, e)) % P) if st == "share" else clean - c * e
                got += [v] * (H(0, "raise", st, [d["name"], d["count"], q, None, guess]) == d["dg"])
        return passed == [v == 0 for v in true] if zeros else len(got) == K + M and same(np.array(got), true)
    return play


late, lag = dict(now=DATE + 5), dict(now=DATE + 1, at=DATE, steady="lag")
TABLE = [
    ("store apart", "no return reaches the store: share", [twice(), twice(Flurry)]),
    ("one store", "one store for all machines of a party: forgery", [plant(start="offer", machine=1)]),
    ("a key for each list", "a key of the link for each list: share", [twice(when="other list")]),
    ("no old key at an empty start", "a store that starts empty holds no old key: forgery", [plant(wipe=True)]),
    ("a list gets one key", "a list gets its key once: forgery", [plant(start="offer", wipe=True)]),
    ("check value on the key", "the host tests the key of the link at a load: share", [twice(when="torn key")]),
    ("name formed", "the name comes from the draw: forgery", [plant(start="offer")]),
    ("count formed", "the count in memory is never read from the store: share", [twice()]),
    ("digest holds the name", "the digest holds the name: share", [twice(Flurry, when="other life")]),
    ("digest holds the count", "the digest holds the count: share, where no cache holds a Give", [twice(Flurry, when="earlier gift")]),
    ("digest holds the words", "the digest holds the words of the application: share", [twice(Flurry, how="replay", when="message")]),
    ("words read once", "step and digest read the same words: share", [twice(Flurry, how="replay", when="read twice")]),
    ("lengths in the digest", "each part of the digest has its length: share", [twice(Flurry, how="replay", when="joined")]),
    ("keyed digest", "the digest is keyed: share under faults", [groups_digest("share"), groups_digest("answer")]),
    ("digest holds the request", "the digest holds the request: share", [twice(how="replay")]),
    ("digest holds the reply", "the digest holds the reply: key; share under faults", [lots_deal("replay"), groups_commit("replay")]),
    ("last", "the call comes once the request is kept: share", [twice(when="inside"), twice(Flurry, when="inside")]),
    ("alone", "no other step while a call waits: share; forgery", [twice(how="hold"), plant(how="hold")]),
    ("cache after the pass", "no cache before the pass: share; key", [domains(True), lots_deal(resend=True)]),
    ("reply after make", "no offer leaves before its count is made: share", [domains(False)]),
    ("caller", "the store tests its caller: stall; share", [stall("stranger"), twice(when="no key")]),
    ("name on this list", "the name is filed under the list of the caller: stall", [stall("list")]),
    ("make refuses", "make refuses a name that has a count: forgery; more", [plant(start="offer"), more("enter")]),
    ("mark tested", "make tests the mark: forgery at a past date, on a held call and on a clock that returns; more; forgery where clocks lag behind the store", [held_make(), plant(start="offer", **late), more("enter, ended list"), plant(start="offer", **lag)]),
    ("missing refused", "a missing count is refused: forgery at a past date, on held calls and on a clock that returns; where clocks lag behind the store", [held_deals, plant(**late), plant(**lag)]),
    ("equal", "the counts are compared: share", [twice()]),
    ("no wrap", "the count does not wrap: share", [twice(when="wrap")]),
    ("one act", "test and write are one act: share", [together]),
    ("written first", "the write comes before the answer: share", [twice(when="crash")]),
    ("answer authentic", "the answer is authentic: share", [twice(how="forge")]),
    ("answer on this digest", "the answer names the call that waits: share", [twice(how="replay")]),
    ("refusal ends", "a refused call ends the run: share", [twice()]),
    ("no answer ends", "a call with no answer ends the run: share", [twice(how="silent")]),
    ("an end closes", "an end by the application closes the count: the ended run signs", [retired()]),
    ("close from any count", "a close passes from any count: the end is never reported", [retired(old=True)]),
    ("close files a new name", "a close files a name that has no count: the ended run signs", [retired_early]),
    ("an end waits for the yes", "the end is reported after the yes: the ended run signs", [retired("silent")]),
    ("kept to the date", "counts stay to the last date: stall", [stall("clock")]),
    ("mark at a drop", "a mark at each drop: forgery at a past date, on a held call and on a clock that returns; where the clock of the verifier lags, alone and with those of the hosts", [held_make(), plant(start="offer", **late), held_make(DATE), plant(start="offer", **lag)]),
    ("mark first", "the mark is written first: forgery at a past date, on a held call and on a clock that returns; where clocks lag behind the store", [held_make(cut=True), plant(start="offer", cut=True, **late), plant(start="offer", cut=True, **lag)]),
    ("nilas open", "Nilas, Open: forgery", [plant()]),
    ("nilas reveal", "Nilas, Reveal, with a raise at Answer in its place: forgery from one answer on one nonce; on each of three", [once(1), once(3)]),
    ("flurry enter", "Flurry, Enter makes a count: more", [more("enter"), more("take")]),
    ("flurry open", "Flurry, Open: forgery", [plant(Flurry)]),
    ("life follows finish", "Flurry, Finish makes no new count after its raise: more", [more("finish")]),
    ("life follows take", "Flurry, Take makes no new count: more", [more("take")]),
    ("flurry reveal", "Flurry, Reveal: share", [twice(Flurry)]),
    ("flurry give", "Flurry, Give: more", [more("give")]),
    ("mixed anchor", "mixed lots, the anchor names the count in each role: forgery", [lots_role]),
    ("mixed open", "mixed lots, Open: forgery", [lots_open]),
    ("mixed deal", "mixed lots, Deal: key", [lots_deal()]),
    ("mixed reveal", "mixed lots, Reveal: forgery", [lots_reveal]),
    ("mixed answer first", "mixed lots, Answer raises before the test of the tag: share", [lots_echo]),
    ("groups link", "groups, link -1 names the count in each role: forgery", [groups_role]),
    ("groups share", "groups, Share: share under faults", [groups_share]),
    ("groups open", "groups, Open: forgery", [groups_open]),
    ("groups commit", "groups, Commit: share under faults", [groups_commit()]),
    ("groups reveal", "groups, Reveal: forgery", [groups_reveal]),
    ("groups answer", "groups, the raise at Answer: share under faults", [groups_answer]),
    ("groups compare, groups answer", "groups, both calls at Answer: forgery", [groups_later])]
IDLE = [("raised on a pass", "the raise in memory on a pass alone", [twice(when="other first"), twice(Flurry, when="other first")]),
        ("flurry finish", "the raise at Flurry's Finish", [more("finish, again"), more("finish, twins")]),
        ("the process ends", "the end of Flurry's whole process", [more("give", True), twice(Flurry, when="other first")]),
        ("groups compare", "the comparison at Answer alone", [groups_later, groups_answer])]


def honest(n):
    """Each design makes two keys on one list, with new processes for the second, and signs three messages under each."""
    w, ok = World(n), []
    for _ in range(2):
        a, b = Two(n, Nilas, [1, 2, 3], w=w).key(), Two(n, Flurry, [1, 2, 3], w=w).key()
        ok += [a.sign(m) for m in "abc"] + [b.sign(m) for m in "ab"]
        p = Flurry(w, 1, b.lst)
        new, inv = b.enter(p)
        w.do(p, "take", new, inv=inv, amt=2, tag=b.give(b.h[1], b.run[1], inv, 2))
        b.h[1], b.run[1] = p, new
        ok.append(b.sign("c"))
        c, d = Lots(n, Mixed, [1, 2, 3, 4], w=w), Holders(n, Groups, [1, 2, 3], w=w).key()
        c.offer([1, 3]), c.open()
        for j, S in enumerate(([1, 2, 3], [2, 3, 4], [1, 3, 4]), 1):
            c.deal(), d.commit(j)
            ok += [c.sign(j, S, "m") is not None, d.sign(j, [S[0] % 3 + 1, S[1] % 3 + 1], "m")]
    w.carry(a.h[1], a.run[1], w.carry(a.h[1], a.run[1], a.h[1].retire(a.run[1]), "silent"))  # a close that is asked again
    w.tick(a.h[1], DATE + 1)
    tidy = len(a.h[1].m["ended"]) == 1 and len(w.store(a.h[1]).marks) == 4 and not w.store(a.h[1]).counts
    print("honest run: %d of %d signatures pass, with %d refusals; a close and a drop pass: %s" % (sum(map(bool, ok)), len(ok), len(n.refused), tidy), flush=True)
    return all(ok) and tidy and not n.refused


def wander(seed, cls, drop=()):
    """A random schedule of snapshots, returns, old and new requests and repeated answers of the store, on a source that returns.
    Gives True if a nonce meets two challenges or the charges pass the budget, and the number of passes on a repeated yes."""
    n = Net(seed, drop)
    k, seen = two(n, cls, returns=[1]).key(), {}
    snaps, sent, last, passes = [k.snap(1)], {}, {}, 0
    for t in range(200):
        move, m = n.rng.integers(6), k.mem(1)
        if move == 0 or not m:
            k.back(snaps[-1 - n.rng.integers(min(4, len(snaps)))])
        elif move == 1:
            snaps.append(k.snap(1))
        elif move == 2:
            k.commits(m["made"] if n.rng.integers(2) else 1000 + t)
        elif move in (3, 4) and m["nonces"]:
            a = sorted(m["nonces"])[n.rng.integers(len(m["nonces"]))]
            cm = m["nonces"][a][2]
            op, total = last[a, cm] if move == 4 and (a, cm) in last else (n.rng.bytes(32), k.rand())
            k.cms[a], k.nops[a, 2], before = {1: (cm, 0), 2: commit("nonce", k.kid, 2, op)}, op, len(k.w.seen)
            q = k.reveal(a, "m", total, [1], how="replay")
            if a in k.mem(1).get("bound", ()) and not k.h[1].m["wait"]:
                passes += len(k.w.seen) == before
                last.setdefault((a, cm), (op, total))
                sent[a, repr(q)] = (op, k.nops[a, 1])
            k.h[1].timeout(run=k.run[1])
        elif m["bound"]:
            a = sorted(m["bound"])[n.rng.integers(len(m["bound"]))]
            F, total = m["bound"][a][2:4]
            k.nops[a, 2], k.nops[a, 1] = sent[a, repr((F, total))]
            if k.answer(a, 1) is not None:
                seen.setdefault(F[0], set()).add(chal(H(k.t, "m"), total - k.pads(a)))
    spent = sum(charge(c) if cls is Nilas else 1 for cs in seen.values() for c in cs)
    return any(len(cs) > 1 for cs in seen.values()) or spent > (B if cls is Nilas else Flurry.FUND), passes


def repeats(cls):
    """Under all rules a return to the state before Answer serves it again."""
    k = two(Net(1), cls).key()
    k.commits("a"), k.reveal("a", "m")
    x, z = k.snap(1), k.answer("a", 1)
    k.back(x)
    return same(z, k.answer("a", 1))


def held(cls):
    """Under all rules a yes that was held back passes after a close, and the response leaves."""
    k = two(Net(1), cls).key()
    k.commits("a"), k.reveal("a", "m", how="hold")
    yes, x = k.w.store(k.h[1]).call(**k.w.calls[-1]), k.snap(1)
    k.w.carry(k.h[1], k.run[1], k.h[1].retire(k.run[1]))
    told = k.h[1].m["ended"]
    k.back(x)
    k.nops["a", 1] = k.h[1].answer(run=k.run[1], **yes)["reply"]
    return bool(told) and k.answer("a", 1) is not None


def answer_faults(cls):
    """Under all rules returns repeat Answer, and faults add up to the share."""
    k = two(Net(1), cls).key()
    k.commits("a")
    true, q = k.mem(1)["x"], k.reveal("a", "m")
    inv = pow(k.bare(0, "m", *q, "a")[0], -1, P)
    return same(faults(k, "answer", lambda a, b, f: int(a[f] - b[f]) * inv % P, n="a", ops=[k.nops["a", j] for j in k.S])[1], true)


def lots_faults():
    """The same in mixed lots, from a return to before Answer. Its call comes first and holds no reply, so it passes on a repeated yes whatever the fault."""
    k = lots(Net(1))
    k.open(), k.deal()
    true, S = k.mem(1)["key"], [1, 2, 4]
    rs = k.reveal(1, S, "m")
    inv = pow(k.challenge(1, S, "m", k.image(1), {l: rs[l][0] for l in S})[0], -1, P)
    q = dict(j=1, links={l: rs[l][0] for l in (2, 4)}, tag=join([rs[l][1][1] for l in (2, 4)], 1))
    return same(faults(k, "answer", lambda a, b, f: int(a[f] - b[f]) * inv % P, "replay", **q)[1], true)


def commit_faults(returns):
    """Under all rules a source that returns repeats Commit. Faults give the nonce, and one response gives the share."""
    k = two(Net(1), returns=[1] * returns).key()
    true = k.mem(1)["x"]
    clean, y = faults(k, "commit", lambda a, b, f: column((a[1] - b[1]) % P, f), n="a")
    k.cms["a"] = {1: clean, 2: k.do(2, "commit", n="a")}
    c, z = k.bare(None, "m", *k.reveal("a", "m"), "a")[0], k.answer("a", 1)
    return same(times(pow(c, -1, P), z - y), true)


def tries():
    """Under all rules a false tag at Flurry's Finish ends the run before any call. Gives the number of tries that returns allowed before the true tag passed."""
    k = two(Net(1), Flurry)
    k.offer(), k.open()
    x, true, count = k.snap(1), k.tags[2][1], 0
    for _ in range(20):
        k.tags[2][1] = k.net.rng.bytes(32)
        k.finish([1])
        count += k.net.refused[-1][2] == "base: tags" and not k.mem(1)
        k.back(x)
    k.tags[2][1] = true
    k.finish()
    return count * k.sign("m")


def ended(what):
    """Under all rules the end of a run is reported. A vouch still leaves after a return, a copy has spent an approval while the close waited, and in Flurry a new life enters."""
    k = two(Net(1), Flurry if what == "enter" else Nilas)
    k.offer(), k.open()
    if what != "vouch":
        k.finish()
    [h.approve(k.kid, "m") for h in k.h.values()]
    h, x, twin = k.h[1], k.snap(1), k.w.twin(k.h[1])
    close = h.retire(k.run[1])
    k.h[1] = twin
    signed = what == "copy" and k.sign("m", ok=False)
    k.h[1] = h
    k.w.carry(h, k.run[1], close)
    told = bool(h.m["ended"])
    if what == "vouch":
        k.back(x), k.finish()
    return told and bool(dict(vouch=lambda: k.certified(0, 2), copy=lambda: signed, enter=lambda: k.enter(h)[1])[what]())


def crashed():
    """Under all rules a crash ends the runs in memory and raises nothing, so an old version signs."""
    k = two(Net(1)).key()
    h, x = k.h[1], k.snap(1)
    h.load(key=h.key, check=H("store", h.key))
    gone = not k.mem(1)
    k.back(x)
    return gone and k.sign("m")


def carrier(cls):
    """Under all rules the carrier ends a run of Nilas by holding back one answer, and a process of Flurry by repeating one call."""
    k = Two(Net(1), cls, [1, 2]).key()
    h, run = k.h[1], k.run[1]
    k.commits("a")
    k.reveal("a", "m", who=[1], how="silent" if cls is Nilas else "hold")
    if cls is Flurry:
        k.w.store(h).call(**k.w.calls[-1])
        h.answer(run=run, **k.w.store(h).call(**k.w.calls[-1]))
    return not k.mem(1) and (cls is Nilas or h.m["dead"])


def deals():
    """Returns at each maker that the play on Deal needs at the rows that have more than T makers. There each return shows a whole
    difference of lots. With T makers a dealer sends one point fewer than a band has slots, and this count does not apply. Least squares over all numbers of a key, to an error of 0.14 on each value, with challenges of 49 signs and base draws of variance 8192 / 50."""
    rows = [(10, 3, 30, 126), (25, 8, 50, 129), (25, 8, 50, 182)]
    return [np.log2((n - f) * 8192 / 50 * (1 + 7**2 + 49**2 + u**2) / (49 * kb * 0.14**2)) for n, f, kb, u in rows]


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest, honest])
    over = [np.sum([wander(s, (Nilas, Flurry)[s % 2], drop) for s in range(40)], 0) for drop in ((), ("equal",))]
    check("random schedules on Nilas and Flurry pass the budget or answer twice in %d of 40 under all rules (%d passes on a repeated yes), and in %d with no comparison" % (*over[0], over[1][0]), over[0][0] == 0 < over[1][0] and over[0][1] > 0)
    check("limit, under all rules: Answer is formed again after a return in Nilas and Flurry, with the same bytes", repeats(Nilas) and repeats(Flurry))
    check("limit, under all rules: under faults a repeated yes shows the places of zeros in a piece on groups, at Share and at Answer", all(groups_digest(st, True)(Net(s)) for st in ("share", "answer") for s in range(3)))
    check("limit, under all rules: a yes that was held back passes after a close in Nilas and Flurry", held(Nilas) and held(Flurry))
    check("limit, under all rules: faults at repeated Answers give the share in Nilas and Flurry, and on a repeated yes in mixed lots", answer_faults(Nilas) and answer_faults(Flurry) and lots_faults())
    check("limit, under all rules: faults at repeated Commits give the share in Nilas on a source that returns, and not on a fresh one", commit_faults(1) and not commit_faults(0))
    check("limit, under all rules: a false tag at Flurry's Finish was tried %d times of 20 between returns, and the run went on" % tries(), tries() == 20)
    check("limit, under all rules: a vouch leaves after the end is reported, a copy spends an approval while the close waits, and Enter makes a new life", all(map(ended, ("vouch", "copy", "enter"))))
    check("limit, under all rules: an old version signs after a crash", crashed())
    check("limit, under all rules: one held answer ends a run of Nilas, and one repeated call a process of Flurry", carrier(Nilas) and carrier(Flurry))
    print("estimate: at the rows of mixed lots with more than T makers the play on Deal needs 2^%.1f, 2^%.1f and 2^%.1f returns at each honest maker" % tuple(deals()))
    print("%d plays in %d rows that work, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
