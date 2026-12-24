"""Coordinators for the four designs. They read replies, and the memory of the adversary's own hosts. A keyword changes what an honest coordinator would send."""
from _host_count_designs import *

TARGET, DATE = "a message that nobody approves", 10


class Lead:
    def __init__(k, net, cls, places, bad=(), returns=(), w=None):
        k.w = w = w or World(net)
        k.net, k.cls, k.S, k.lst, k.terms = net, cls, list(places), dict(keys={i: w.vk[i] for i in sorted(places)}, date=DATE), DATE
        k.h = {i: cls(w, i, k.lst, i in returns) for i in places}
        for i in bad:
            k.h[i].bad = True
        k.lid, k.run, k.off, k.ops, k.cms, k.nops, k.vouches = k.h[places[0]].lid, {}, {}, {}, {}, {}, {}

    def do(k, i, st, /, **q): return k.w.do(k.h[i], st, k.run[i], **q)
    def mem(k, i): return k.h[i].m["runs"].get(k.run[i], {})
    def snap(k, *who): return {i: k.w.snap(k.h[i]) for i in who}
    def back(k, x): [k.w.back(k.h[i], v) for i, v in x.items()]
    def rand(k): return uniform(M, k.net.rng.bytes(16))

    def certified(k, now, count):
        good = [i for i, v in k.vouches.items() if v and k.net.valid(k.lst["keys"][i], v[1], v[0], k.cls.design, k.lid, k.S, k.t, 0, k.terms)]
        return len(good) >= count and now <= k.terms <= DATE

    def signs_alone(k, x, now, count):
        """The verifier takes the certificate and a signature that the adversary makes from x."""
        y = short(2**12, "own")
        return k.certified(now, count) and verify(0, k.t, TARGET, img(0, y), y + chal(H(k.t, TARGET), img(0, y)) * x)

    def aim(k, want, f):
        """A false sum on which f gives the wanted challenge."""
        while True:
            w = k.rand()
            if f(w) == want:
                return w


class Two(Lead):
    """Nilas and Flurry."""
    def offer(k, who=None, **q):
        for i in who or k.S:
            k.run[i] = k.w.name()
            k.off[i] = k.do(i, "offer", **q) or k.off.get(i)

    def open(k, total=None, **q):
        k.F, salt = [k.off[i][0] for i in k.S], k.net.rng.bytes(32)
        k.total, k.kid = sum(k.off[i][1] for i in k.S) % P if total is None else total, H(k.lid, k.S, k.F, salt, k.terms)
        k.tags = {}
        for i in k.S:
            r = k.do(i, "open", S=k.S, F=k.F, salt=salt, total=k.total, terms=k.terms, **(q if i == 1 else {}))
            if r:
                k.ops[i], k.tags[i] = r if k.cls is Flurry else (r, {})

    def finish(k, who=None, **q):
        ops = [k.ops[i] for i in k.S]
        k.t = unpad("share", k.lid, k.S, k.F, ops, k.total)
        for i in who or k.S:
            if k.cls is Flurry:
                e = sum(k.off[j][2][i] for j in k.S if j != i) % P
                r = k.do(i, "finish", ops=ops, tags={j: k.tags.get(j, {}).get(i) for j in k.S if j != i}, e=e, **q)
                k.vouches[i] = r and r[0]
                if r:
                    k.__dict__.setdefault("kept", {})[i] = dict(S=k.S, kid=k.kid, t=k.t, terms=k.terms, F=k.F, e=e, keep=r[1])
            else:
                k.vouches[i] = k.do(i, "finish", ops=ops)

    def key(k):
        k.offer(), k.open(), k.finish()
        return k

    def plant(k, x, **q):
        """A new offer of party 2, and a sum that leaves the image of x. It reads the opening of party 1 from an earlier reply."""
        k.offer([2])
        k.ops[2], k.vouches = k.mem(2)["op"], {}
        k.open((img(0, x) + sum(commit("share", k.lid, i, k.ops[i])[1] for i in k.S)) % P, **q)
        k.finish()

    def commits(k, n): k.cms[n] = {i: k.do(i, "commit", n=n) for i in k.S}
    def pads(k, n): return sum(commit("nonce", k.kid, i, k.nops[n, i])[1] for i in k.S) % P

    def reveal(k, n, msg, total=None, who=None, ok=True, **q):
        F, total = [k.cms[n][i][0] for i in k.S], sum(k.cms[n][i][1] for i in k.S) % P if total is None else total
        for i in who or k.S:
            if ok:
                k.h[i].approve(k.kid, msg)
            k.nops[n, i] = k.do(i, "reveal", n=n, F=F, total=total, **(dict(S=k.S, words=msg) if k.cls is Flurry else dict(msg=msg)), **(q if i == 1 else {})) or k.nops.get((n, i))
        return F, total

    def answer(k, n, i): return k.do(i, "answer", n=n, ops=[k.nops[n, j] for j in k.S])

    def bare(k, z, msg, F, total, n):
        """Challenge and response of party 1, with the mask toward the adversary's place 2 taken off."""
        mu = H(k.t, msg)
        c = chal(mu, total - k.pads(n))
        return (c, z) if k.cls is Nilas else (c * lagrange(0, k.S, 1), z - uniform(K + M, "mask", k.w.pair(k.lid, 1, 2), H(k.kid, mu, k.S, F, total), c))

    def sign(k, msg, ok=True):
        n = k.w.name()
        k.commits(n)
        if None in k.cms[n].values():
            return False
        _, total = k.reveal(n, msg, ok=ok)
        zs = [k.nops[n, i] and k.answer(n, i) for i in k.S] if all(k.nops[n, i] for i in k.S) else [None]
        return all(z is not None for z in zs) and k.certified(0, 2) and verify(0, k.t, msg, (total - k.pads(n)) % P, centre(sum(zs)))

    def enter(k, p, salt=None):
        run = k.w.name()
        return run, k.w.do(p, "enter", run, **k.kept[p.i], salt=salt or k.net.rng.bytes(32))

    def give(k, h, run, inv, amt=Flurry.FUND, **q):
        h.approve("gift", h.i, amt)
        return k.w.do(h, "give", run, i=h.i, inv=inv, amt=amt, **q)

    def burn(k, h, run):
        """Sessions beside place 2 until party 1 refuses. Gives the number of its responses."""
        for got in range(99):
            n, op = k.w.name(), k.net.rng.bytes(32)
            cm = k.w.do(h, "commit", run, n=n)
            h.approve(k.kid, "m")
            own = cm and k.w.do(h, "reveal", run, n=n, S=k.S, F=[cm[0], commit("nonce", k.kid, 2, op)[0]], total=k.rand(), words="m")
            if not own or k.w.do(h, "answer", run, n=n, ops=[own, op]) is None:
                return got


def join(parts, size): return functools.reduce(xor, parts, bytes(size))


class Lots(Lead):
    def offer(k, D0, who=None):
        k.D0 = D0
        for i in who or k.S:
            k.run[i] = k.w.name()
            k.off[i] = k.do(i, "offer", dealer=i in D0)
        return all(k.off.values())

    def open(k, total=None):
        k.anchors, k.F = {i: k.off[i][0] for i in k.S}, [k.off[i][1] for i in k.D0]
        k.total = sum(k.off[i][2] for i in k.D0) % P if total is None else total
        k.kid = H(k.lid, k.S, k.D0, k.anchors, k.F, k.total, k.terms)
        rs = {i: k.do(i, "open", S=k.S, D0=k.D0, anchors=k.anchors, F=k.F, total=k.total, terms=k.terms) for i in k.S}
        if not all(rs.values()):
            return False
        k.ops.update({i: rs[i][1] for i in k.D0})
        k.t, k.lots = unpad("share", k.lid, k.D0, k.F, [k.ops[i] for i in k.D0], k.total), []
        for i in k.S:
            k.do(i, "finish", ops=[k.ops[l] for l in k.D0], tag=join([rs[l][0][i] for l in k.S if l != i], 32), pts=sum(rs[l][2].get(i, 0) for l in k.D0) % P)
        k.vouches = {i: k.do(i, "vouch") for i in k.S[:2]}
        return True

    def deal(k): k.lots.append({i: k.do(i, "deal", b=len(k.lots)) for i in k.S})
    def image(k, j): return sum(r[0] for r in k.lots[j - 1].values()) % P

    def reveal(k, j, S, msg, w=None, who=None):
        w = k.image(j) if w is None else w
        out = {}
        for i in who or S:
            k.h[i].approve(k.kid, msg)
            out[i] = k.do(i, "reveal", j=j, S=S, w=w, pts=sum(r[1].get(i, 0) for r in k.lots[j - 1].values()) % P, msg=msg)
        return out

    def challenge(k, j, S, msg, w, links):
        d = shift(H(k.kid, j, S, H(k.t, msg), w), links)
        return chal(H(k.t, msg), w + img(0, d)), d

    def answers(k, j, S, rs): return {i: k.do(i, "answer", j=j, links={l: rs[l][0] for l in S if l != i}, tag=join([rs[l][1][i] for l in S if l != i], 1)) for i in S}

    def sign(k, j, S, msg):
        """Gives the challenge and the response less the shift, if the signature passes."""
        rs = k.reveal(j, S, msg)
        zs = k.answers(j, S, rs) if all(rs.values()) else {0: None}
        if any(z is None for z in zs.values()):
            return None
        k.links, k.zs = {l: rs[l][0] for l in S}, zs
        (c, d), z = k.challenge(j, S, msg, k.image(j), k.links), centre(interpolate(0, zs))
        return (c, z) if k.certified(0, 2) and verify(0, k.t, msg, (k.image(j) + img(0, d)) % P, z + d) else None


class Holders(Lead):
    def invite(k, S=None, who=None):
        k.S = S or k.S
        for i in who or k.S:
            k.run[i] = k.w.name()
            k.off[i] = k.do(i, "invite", S=k.S, terms=k.terms)
        k.anchors = {i: k.off[i] for i in k.S}
        k.kid = H(k.lid, k.S, k.terms, k.anchors)
        return all(k.anchors.values())

    def share(k): k.cms = {i: k.do(i, "share", anchors=k.anchors) for i in k.S}

    def strip(k, j, rs): return {x: xor(rs[x][1], H("lock", k.kid, j, x, join([r[0][x] for r in rs.values() if x in r[0]], 32))) for x in k.S[:2]}

    def open(k, total=None):
        F, total = [k.cms[i][0] for i in k.S], sum(k.cms[i][1] for i in k.S) % P if total is None else total
        rs = {i: k.do(i, "open", F=F, total=total) for i in k.S}
        if not all(rs.values()):
            return False
        k.ops = {i: rs[i][0] for i in k.S}
        k.t, links = unpad("share", k.kid, k.S, F, list(k.ops.values()), total), k.strip(0, {i: ({}, rs[i][1]) for i in k.S})
        [k.do(i, "finish", ops=list(k.ops.values()), links=links) for i in k.S]
        k.vouches, k.img = {i: k.do(i, "vouch") for i in k.S[:2]}, {}
        return True

    def key(k):
        k.invite(), k.share(), k.open()
        return k

    def commit(k, j): k.img[j] = sum(k.do(i, "commit", j=j) for i in k.S) % P

    def reveal(k, j, S, msg):
        """Holders in S approve any message but the target, and the others help."""
        for i in set(S) & set(k.S):
            if msg != TARGET or k.h[i].bad:
                k.h[i].approve(k.kid, msg)
        return {i: k.do(i, "reveal", j=j, S=S, w=k.img[j], **(dict(msg=msg) if i in S else dict(mu=H(k.t, msg)))) for i in k.S}

    def challenge(k, j, S, msg, links):
        mu = H(k.t, msg)
        d = shift(k.kid, j, H(k.kid, j, S, mu, k.img[j]), links)
        return chal(mu, k.img[j] + img(0, d)), d

    def answers(k, j, S, msg, links):
        k.zs = {i: k.do(i, "answer", j=j, links=links) for i in k.S}
        d = k.challenge(j, S, msg, links)[1]
        return all(z is not None for z in k.zs.values()) and k.certified(0, 2) and verify(0, k.t, msg, (k.img[j] + img(0, d)) % P, sum(k.zs.values()) + d)

    def sign(k, j, S, msg):
        rs = k.reveal(j, S, msg)
        if not all(rs.values()):
            return False
        k.links = k.strip(j, rs)
        return k.answers(j, S, msg, k.links)
