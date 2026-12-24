"""Rules of the host's count (proofs/short-keys-count.md, premises C1' and C4, and the test of the caller), each with the attack that it stops.

Run:  python3 host_count_rules.py   (under a minute)

Twins: a seed that repeats at Offer and a repeated yes of the store give two runs of Nilas with one name in one memory, with no
reset. A late twin comes after the first run has ended. These plays keep all rules of the tables of host_count_inputs.py, on
its hosts and stores. Stranger: with no test of the caller, anyone gets a yes on the digest of a call that waits.
False callers: keys of 18 bits on 64 links, and the mean number of hash calls until the key of some link is found.
"""
import hashlib
import random

from host_count_inputs import *


def host(filing):
    class N(Nilas):
        def offer(s, r):
            out = super().offer(r)
            if filing == "refuse" and not s.bad:
                s.base(all(o is r or o.get("name") != r["name"] for o in s.m["runs"].values()), "name held")
            return out

        def open(s, r, **q):
            op = super().open(r, **q)
            if filing in ("by kid", "refuse"):  # nonces are filed under (lid, index, kid), as runs are
                shelf = s.m.setdefault("shelf", {}).setdefault((s.lid, s.i, r["kid"]), dict(nonces={}, bound={}))
                r["nonces"], r["bound"] = shelf["nonces"], shelf["bound"]
            return op
    return N


def setup(n, cls, twins):
    k = Two(n, cls, [1, 2], bad=[2])
    h = k.h[1]
    h.seed = lambda: b"a seed that the adversary supplies"
    k.offer()
    runs = [k.run[1]]
    for _ in range(twins):
        r = k.w.name()
        if k.w.do(h, "offer", r, how="replay") is None:
            return None
        runs.append(r)
    F, salt = [k.off[i][0] for i in k.S], n.rng.bytes(32)
    total = sum(k.off[i][1] for i in k.S) % P
    k.F, k.total, k.kid = F, total, H(k.lid, k.S, F, salt, k.terms)
    q = k.opened = dict(S=k.S, F=F, salt=salt, total=total, terms=k.terms)
    k.ops[2] = k.do(2, "open", **q)
    for r in runs:
        k.ops[1] = k.w.do(h, "open", r, how="replay", **q)
        if k.ops[1] is None:
            return None
    ops = [k.ops[1], k.ops[2]]
    k.t = unpad("share", k.lid, k.S, F, ops, total)
    k.do(2, "finish", ops=ops)
    [k.w.do(h, "finish", r, ops=ops) for r in runs]
    return k, h, runs


def shown(k, true):
    """The nonces a and b are equal. Both go to the run k.run[1], on fresh raises. Wins if the share shows."""
    assert k.cms["a"][1][0] == k.cms["b"][1][0]
    out = []
    for name in "ab":
        q = k.reveal(name, "m", k.rand())
        z = k.nops[name, 1] and k.answer(name, 1)
        if z is None:
            return False
        out.append((chal(H(k.t, "m"), q[1] - k.pads(name)), z))
    (c, z), (c2, z2) = out
    return bool(same(solve(z, z2, c, c2), true))


def share(filing, seed):
    n = Net(seed)
    s = setup(n, host(filing), 1)
    if not s:
        return False
    k, h, (r1, r2) = s
    true = h.m["runs"][r1]["x"]
    for name, run in (("a", r1), ("b", r2)):
        k.cms[name] = {1: k.w.do(h, "commit", run, n=name), 2: k.do(2, "commit", n=name)}
    return shown(k, true)


def late(filing, seed, clear=False):
    k, h, (r1,) = setup(Net(seed), host(filing), 0)
    true = h.m["runs"][r1]["x"]
    for name in "ac":
        k.cms[name] = {1: k.w.do(h, "commit", r1, n=name), 2: k.do(2, "commit", n=name)}
    k.reveal("c", "m", k.rand(), who=[1], how="silent")  # the call never reaches the store, and the run ends
    assert r1 not in h.m["runs"]
    if clear:
        h.m["shelf"].clear()
    r2 = k.run[1] = k.w.name()
    if k.w.do(h, "offer", r2, how="replay") is None or k.w.do(h, "open", r2, how="replay", **k.opened) is None:
        return False
    k.w.do(h, "finish", r2, ops=[k.ops[1], k.ops[2]])
    k.cms["b"] = {1: k.w.do(h, "commit", r2, n="b"), 2: k.do(2, "commit", n="b")}
    return shown(k, true)


def stranger(n):
    k = two(n).key()
    true, h = k.mem(1)["x"], k.h[1]
    k.commits("a")
    x = k.snap(1)
    q = k.reveal("a", "m")
    c, z = k.bare(k.answer("a", 1), "m", *q, "a")
    k.back(x)
    q = k.reveal("a", "m", k.rand(), [1], how="hold")
    call = dict(op="make", name=n.rng.bytes(32), count=0, lid=h.lid, date=DATE, dg=k.w.calls[-1]["dg"])
    yes = k.w.store(h).call(**call, tag=n.rng.bytes(32))
    if yes is None:
        return False
    h.answer(run=k.run[1], **yes)
    z2 = k.answer("a", 1)
    if z2 is None:
        return False
    c2, z2 = k.bare(z2, "m", *q, "a")
    return bool(same(solve(z, z2, c, c2), true))


BITS, LINKS = 18, 64
tag = lambda k, digest: hashlib.blake2b(b"answer|%d|no|%s" % (k, digest), digest_size=8).digest()


def search(rng, answered):
    keys = [rng.randrange(2**BITS) for _ in range(LINKS)]
    digest = b"chosen" if answered else b"formed on link 0"
    seen = {tag(k, digest) for k in (keys if answered else keys[:1])}
    return next(i + 1 for i, k in enumerate(rng.sample(range(2**BITS), 2**BITS)) if tag(k, digest) in seen)


if __name__ == "__main__":
    won = {f: sum(share(f, s) for s in range(20)) for f in ("in the run", "by kid", "refuse")}
    check("twins: the share shows in %d of 20 plays if nonces lie in their run" % won["in the run"], won["in the run"] == 0)
    check("twins: in %d of 20 if nonces are filed by list, index and name of the key" % won["by kid"], won["by kid"] == 20)
    check("twins: in %d of 20 if Offer also refuses a name that the host holds" % won["refuse"], won["refuse"] == 0)
    kept, cleared = (sum(late("refuse", s, c) for s in range(20)) for c in (False, True))
    check("late twin: in %d of 20 if nonces outlast the name of their run, in %d if they go with it" % (kept, cleared), (kept, cleared) == (20, 0))
    tested, dropped = (sum(stranger(Net(s, d)) for s in range(20)) for d in ([], ["caller"]))
    check("stranger: in %d of 20 with the test of the caller, in %d without it" % (tested, dropped), (tested, dropped) == (0, 20))
    mean = {a: sum(search(r, a) for r in [random.Random(1)] for _ in range(40)) / 40 for a in (False, True)}
    check("false callers: %.0f calls if they get no answer, %.0f if each store sends its tagged no" % (mean[False], mean[True]), mean[False] > 16 * mean[True])
    sys.exit(0 if all(good) else 1)
