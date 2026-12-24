"""Forms and ideal calls for moulin_hosts_inputs.py. The class Base stands for the runs and phases of the crates, with the tests of Admit that they make."""
from _inputs_kit import *

TOP = 2**64 - 1


def base(ok):
    """A test of the base, which no play drops."""
    if not ok:
        raise Refused("base")


def sizes(d): return d["T"], d["f"] if d["form"] == "helped" else (d["T"] - 1) // 2, len(d["keys"])
def dh(d): return H("cohort", d)
def pk(pub): return pub[0], pub[1]
def tr(pub): return H("tr", pk(pub))
def kh(pub): return H("key", pub)
def report(d, name, pub, old): return dh(d), name, pub, d["form"], old
def filed(rep): return b"\xff" + H("holds", rep)
def weak(m): return H("weak", m)[:2]
def framed(form, ctx, msg):
    """The string M'. Form 0 is the pure form, 1 and 2 are pre-hashes, and 255 is the domain of key files."""
    return b"\xff" + msg if form == 255 else bytes([min(form, 1), len(ctx) % 256]) + ctx + (msg, b"strong" + H(msg), b"weak" + weak(msg))[form]
def mu(pub, M): return H("mu", tr(pub), M)


def formed(d):
    T, f, N = sizes(d)
    low = 2 if d["form"] == "helped" else 3
    return set(d) == {"form", "T", "f", "order", "keys"} and low <= T <= N and len(set(d["keys"])) == N and 1 <= f < T and 2 * f + 1 <= N and 0 <= d["order"] <= TOP


class Base:
    def __init__(I, net):
        I.net, I.mine, I.joined, I.out, I.sharing, I.value, I.token, I.batches, I.began = net, set(), {}, {}, {}, {}, {}, {}, {}
        I.committed, I.signed = [], []

    def bad(I, d, lines=None): return [i for i in lines or range(1, len(d["keys"]) + 1) if d["keys"][i - 1] in I.mine]

    def new_key(I, value, rho=None):
        r = I.net.rng
        pub = (rho or r.bytes(8), r.bytes(8), r.bytes(8))
        I.value[pk(pub)], I.token[pk(pub)] = value, r.bytes(16)
        return pub

    def own_key(I, rho=None):
        """A key of the adversary."""
        return I.new_key(Lin(int(I.net.rng.integers(1, PRIME))), rho)

    def forge(I, pub, M):
        assert not I.value[pk(pub)].c.keys() - {0}
        return H("sig", I.token[pk(pub)], mu(pub, M))

    def verify(I, pub, M, sig): return pk(pub) in I.token and sig == H("sig", I.token[pk(pub)], mu(pub, M))

    def points(I, value, f, xs):
        a = I.net.stream(I.net.rng.bytes(16), f, "poly")
        return {x: value + sum((a[k] * pow(x, k + 1, PRIME) for k in range(f)), Lin(0)) for x in xs}

    def join(I, task, number, **held):
        nonce = I.net.rng.bytes(16)
        I.joined[nonce] = dict(held, task=task, number=number)
        return nonce

    def present(I, task, nonces, need):
        """Each honest number has joined on this task, and no nonce has served before."""
        got = {n: I.joined.get(nonces.get(n)) for n in need}
        if not all(g and g["task"] == task and g["number"] == n and "live" not in g for n, g in got.items()):
            return None
        [g.update(live=True) for g in got.values()]
        return got

    def give(I, d, pub, value, nonces, shift, task):
        T, f, N = sizes(d)
        name, pts, bad = I.net.rng.bytes(16), I.points(value, f, range(1, N + 1)), I.bad(d)
        pair = {(i, j): I.net.rng.bytes(16) for i in pts for j in pts if i < j}
        I.sharing[name] = dict(desc=d, pub=pub, value=value, pair=pair)
        I.net.show([pts[i] for i in bad])
        for i in set(pts) - set(bad):
            I.out[nonces[shift + i]] = dict(desc=d, i=i, name=name, pub=pub, point=pts[i], pair={j: pair[min(i, j), max(i, j)] for j in pts if j != i})
        I.committed.append((task, sorted(nonces.values())))
        return name

    def make(I, d, task, nonces, protect=True, pub=None):
        """Key generation. A list beyond its bound may end at a public key that the adversary names."""
        T, f, N = sizes(d)
        if I.present(task, nonces, set(range(1, N + 1)) - set(I.bad(d))) is None:
            return None
        if pub:
            assert len(I.bad(d)) > f
            return I.give(d, pub, Lin(7), nonces, 0, task)
        value = I.net.secret(1)[0] if protect else I.net.stream(I.net.rng.bytes(16), 1, "key")[0] if len(I.bad(d)) <= f else Lin(int(I.net.rng.integers(1, PRIME)))
        return I.give(d, I.new_key(value), value, nonces, 0, task)

    def move(I, old, new, task, nonces, pub):
        """Resharing. With an honest old party the value is that of its sharing. With none the adversary names it."""
        good = set(task["S"]) - set(I.bad(old))
        got = I.present(task, nonces, good | {128 + j for j in range(1, len(new["keys"]) + 1) if j not in I.bad(new)})
        if got is None:
            return None
        known = I.value[pk(pub)]
        value = I.sharing[task["name"]]["value"] if good else known if not known.c.keys() - {0} else Lin(7)
        return I.give(new, pub, value, nonces, 128, task)

    def batch(I, d, task, nonces):
        """A batch. The key enters under a mask of the degree that the parties read."""
        bad = I.bad(d, task["S"])
        got = I.present(task, nonces, set(task["S"]) - set(bad))
        if got is None:
            return None
        mask = I.points(I.net.stream(I.net.rng.bytes(16), 1, "mask")[0], sizes(d)[1], task["S"])
        I.net.show([mask[i] for i in bad] + [g["point"] - mask[i] for i, g in got.items()])
        bid = I.net.rng.bytes(16)
        I.batches[bid] = dict(on=I.sharing[task["name"]], S=task["S"], W=task["W"], bad=bad, y=I.net.stream(bid + b"y", 4, "nonce"))
        for i in got:
            I.out[nonces[i]] = dict(bid=bid, S=task["S"], W=task["W"], i=i)
        return bid

    def release(I, bid, a, m):
        """The signature on m, once each honest signer has begun on it and then released."""
        b = I.batches[bid]
        if not all(I.began.get((bid, a, i, m)) == 2 for i in set(b["W"]) - set(b["bad"])):
            return None
        on = b["on"]
        I.net.show(b["y"][a] + on["value"] * (1 + int.from_bytes(m[:4], "big") % (PRIME - 1)))
        I.signed.append((on["desc"], tuple(b["W"]), m))
        return H("sig", I.token[pk(on["pub"])], m) if on["value"] == I.value[pk(on["pub"])] else None

    def all_began(I, bid, a, m):
        b = I.batches[bid]
        return all(I.began.get((bid, a, i, m)) for i in set(b["W"]) - set(b["bad"]))

    def tags(I, name, senders, to):
        """The tags stored of corrupt lines."""
        on = I.sharing[name]
        return {j: H("stored", on["pair"][min(j, to), max(j, to)], name, j, to) for j in senders if j in I.bad(on["desc"])}


def valid(s, I, file, where):
    """A key file: description, report and signature."""
    d, rep, sig = file
    s.need(**{"description of a file " + where: dh(d) == rep[0], "signature of a file " + where: I.verify(rep[2], filed(rep), sig)})
    base(formed(d))
