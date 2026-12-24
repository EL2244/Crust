#!/usr/bin/env python3
"""Plays for two pairs in proofs/ogive-cloning.md, on the reference with cloned keepers.
Run, from code/: python3 calc/security/ogive-cloning-pairs.py      (it imports code/ogive/reference; about a minute)

Row 13, 3 of 4, a dealt key. Parties 1 and 2 form the pair A, 3 and 4 the pair B. Party 1 is the cheater, and party 2
answers as a helper. The pad under which a link key travels keeps 16 secret bits, so that a search ends.
Part 1: m clones of party 2 take m link strings and answer one list, and t calls search for its link key.
Part 2: the cheater stands in for party 2 with the found key. Part 3: the key of party 2 is given away, and party 2 never lists.
Part 4: moves beside one sound party of B, with clones of parties 2 and 3."""
import copy
import importlib
import sys
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "ogive" / "reference")]
group, keys, party, pools, core, coordinator = map(importlib.import_module, "group keys party pools core coordinator".split())
Abort, le, split, xor, Own = core.Abort, core.le, core.split, core.xor, pools.Own
LINK, Group, Pool, dec, enc, field, fips, image, np, w2 = (getattr(group, x) for x in "LINK Group Pool dec enc field fips image np w2".split())

BITS, S, APPROVERS, plain = 16, 0b1111, 0b1101, party.F
party.F = lambda key, use, n, x: plain(key, use, n, x)[:BITS // 8] + bytes(136 - BITS // 8) if use == LINK else plain(key, use, n, x)
rnd = lambda *x, size=32: fips.shake256(repr(x).encode()).read(size)
short = lambda v: le(v, BITS // 8) + bytes(32 - BITS // 8)


def key(form):
    g = Group(form, 13, 3, 4, 0b0011, rnd("rho"), rnd("gid", form, size=64), rnd("sid", size=64))
    shares = [keys.signer(g, i, {U: rnd("seed", U) for U in g.held(i)}, {l: rnd("pair", min(i, l), max(i, l)) for l in range(1, 5)}) for i in range(1, 5)]
    g.publish(sum(image(g.P, g.rho, x) for x in {U: x for a in shares for U, x in a.pieces.items()}.values()))
    return g, shares


def clone(k): return copy.deepcopy(k, {id(k.g): k.g, id(k.a): k.a})


def tried(call, *x):
    try:
        return call(*x)
    except Abort:
        return None


class Run:
    """One pool with one block. before holds a clone of each keeper from between Commit and Open."""

    def __init__(r, g, shares, label, K):
        pid = rnd("pid", label, size=64)
        r.g, r.K, r.o, r.ks = g, K, Pool(g, S, 64, 0, pid, pid), [party.Keeper(a) for a in shares]
        for k in r.ks:
            k.keep(Own(k.a, S, 64, 0, pid, pid))
        h, r.head = g.P.half, r.o.name + w2(0) + bytes([K])
        out = [k.commit(r.head) for k in r.ks]
        r.before, r.cms = [clone(k) for k in r.ks], b"".join(x[:64] for x in out)
        parts = [[dec(g.P, y) for y in split(x[64:64 + h * K], h)] for x in out]
        r.total = b"".join(enc(g.P, y) for j in range(K) for y in np.split(g.add([x[j] for x in parts]), 2))
        r.links = [out[p ^ 2][64 + h * K:] for p in range(4)]
        out = [k.open(r.head + r.cms + r.total + x) for k, x in zip(r.ks, r.links)]
        r.sds = b"".join(xor(out[p][:48], out[p ^ 1][48:]) for p in range(4))
        for k in r.ks:
            k.take(r.head + r.sds)

    def twin(r, p, link):
        """A clone from before the first Open, which takes this string on a replay of the block."""
        k = clone(r.before[p])
        k.open(r.head + r.cms + r.total + link)
        k.take(r.head + r.sds)
        return k

    def ask(r, places, msg, w=0):
        return r.o.name + w2(S) + w2(APPROVERS) + bytes([w, 0, len(places)]) + b"".join(b"\0" + w2(j) for j in places) + b"\0" + msg

    def listed(r, k, ask):
        x = party.read_list(ask)
        return k.list(ask, (r.g.did, r.g.gid, k.i, S, x.ctx, x.msg) if APPROVERS >> k.i - 1 & 1 else None)

    def search(r, m, t, label):
        """The link key of party 2, or None: m clones answer one list, and t calls are looked up among their values."""
        ask, seen = r.ask([0], b"bait", 2 * (r.g.form == b"slots")), {}
        for e in range(m):
            link = xor(r.links[1], short(e * (2**BITS // m)))
            k = r.twin(1, link)
            seen[r.listed(k, ask)[32:]] = link
        d1, first = next(iter(k.lists.values())).d1, int.from_bytes(rnd("start", label)[:4], "little")
        for e in range(t):
            guess = xor(r.links[1], short((first + e) % 2**BITS))
            if (link := seen.get(r.g.H(b"across", [guess, d1], 32))) is not None:
                return xor(guess, link, r.links[1]), e + 1
        return None, t


def coin(r): return b"".join(xor(r[2 * G][:32], r[2 * G + 1][:32], r[2 - 2 * G][32:], r[3 - 2 * G][32:]) for G in (0, 1))


def bodies(reply, n): return [(field(reply, t, 1), reply[(n + 7) // 8 + 32 * t:][:32]) for t in range(n)]


def read(r, cheater, x, replies):
    """The flags of B that the cheater reads from the bodies of party 3, up to the first pass of B."""
    g, o, name = r.g, cheater.pools[r.o.name], x.d1[:16]
    at = lambda link, k, b: g.H(b"key", [link, x.d, w2(k), bytes([b])], 32)
    ch = g.begin(x.d, [3, 4], replies[2][:32] + replies[3][:32] + replies[0][32:64] + replies[1][32:64])
    places, out = sorted(x.bodies), []
    body = bodies(replies[2][64:], len(places))
    opened = lambda ch, t: (pad := g.body(ch, 3, r.links[2])) and (b := body[t][0] ^ pad[0] & 1, xor(body[t][1], pad[1:]) == at(cheater.link(o, 3), places[t], b))
    for t, k in enumerate(places):
        b, fits = opened(ch, t)
        if not fits:
            break
        out.append((k, b))
        ch = g.chain(ch, b, bytes(64))
    return out


g, shares = key(1)
print(f"Part 1. Search for a link key with {BITS} secret bits, 512 calls, 300 pools a line")
for m in (1, 16, 64):
    won = sum(Run(g, shares, ("one", m, n), 1).search(m, 512, (m, n))[0] is not None for n in range(300))
    print(f"m = {m}: found in {won} pools, expected m t 2^-{BITS} = {300 * m * 512 / 2**BITS:.0f}")



def signs(r, link, w):
    """The cheater runs party 2 on its own state and this link key. Parties 1, 2 and 3 approve, so party 3 is the only honest one that does."""
    ks, msg = [clone(k) for k in r.ks], b"never approved by party 2"
    ks[1] = clone(ks[0])
    o, ks[1].i = ks[1].pools[r.o.name], 2
    o.i, o.p, o.link, o.taken = 2, 1, link, r.links[1]

    def call(step, k, a):
        if step != "list":
            return getattr(k, "call" if step == "free" else step)(a)
        x = party.read_list(a)
        return k.list(a, (r.g.did, r.g.gid, k.i, S, x.ctx, x.msg) if k.i < 4 else None)
    c, ct = coordinator.Coordinator(r.g, lambda step, asks: [call(step, k, a) for k, a in zip(ks, asks)]), r.o.content(0, r.K, r.cms, r.total)
    c.free, r.o.links = [core.Record(o=r.o, j=j, ct=ct, w=x) for j, x in enumerate(r.o.opened(0, r.K, r.cms, r.total, r.sds))], r.links
    try:
        while c.free:
            if sig := c.list(r.o, 0b0111, (8, 8, 8, w), b"", msg):
                return bool(fips.verify(65, r.g.pk, b"", msg, sig))
    except Abort:
        pass
    return False


print("Part 2. 64 clones, a search to the end, and then lists with no process of party 2")
for form in (1, 2):
    g, shares = key(form)
    runs = [Run(g, shares, ("two", form, n), 24) for n in range(4)]
    found = [r.search(64, 2**BITS, (form, n)) for n, r in enumerate(runs)]
    print(f"form {g.form.decode()}: calls {[x[1] for x in found]}; signatures that verify: {sum(signs(r, x[0], 2 * (form - 1)) for r, x in zip(runs, found))} of 4; "
          f"control, another key: {sum(signs(r, rnd('other', n), 2 * (form - 1)) for n, r in enumerate(runs))} of 4")

g, shares = key(1)
print("Part 3. The first body of B opens with no List of party 2")
for cheater in (False, True):
    opened = 0
    for n in range(6):
        r = Run(g, shares, ("three", n, cheater), 8)
        link, ask = r.ks[1].pools[r.o.name].link, r.ask(range(8), b"msg")
        out = [r.listed(k, ask) if k.i != 2 else None for k in r.ks]
        x = next(iter(r.ks[0].lists.values()))
        out[1] = (r.ks[0].half(x, 0, 2) if cheater else rnd("guess", n)) + g.H(b"across", [link, x.d1], 32)
        replies = [tried(k.flags, x.d1[:16] + bytes([0, 8]) + coin(out)) or bytes(64) if k.i != 2 else None for k in r.ks]
        z = r.ks[2].lists[x.d1[:16]]
        replies[1] = bytes(32) + g.H(b"start", [link, z.d], 32)
        opened += len(read(r, r.ks[0], z, replies)) > 0
    print(f"party 1 {'is the cheater and gives the half of party 2' if cheater else 'is honest'}: {opened} of 6 lists")

print("Part 4. Party 4 is sound, and parties 2 and 3 are cloned after Take")
same = other = judged = second = lists = both = 0
for n in range(6):
    r = Run(g, shares, ("four", n), 16)
    kept, ask = [clone(k) for k in r.ks], r.ask(range(16), b"msg")
    c = coin([r.listed(k, ask) for k in r.ks])
    name, listed = next(iter(r.ks[0].lists)), [clone(k) for k in r.ks]
    replies = [k.flags(name + bytes([0, 16]) + c) for k in r.ks]
    x = [k.lists[name] for k in r.ks]
    for p in (1, 2):  # other chunks give the same bodies
        k = clone(listed[p])
        a = k.flags(name + bytes([0, 5]) + c)[64:]
        s = len(k.lists[name].bodies)
        b = k.flags(name + bytes([5, 11]))
        same += bodies(a, s) + bodies(b, len(x[p].bodies) - s) == bodies(replies[p][64:], len(x[p].bodies))
    false, pair = rnd("piece", n) + c[32:], [clone(listed[2]), clone(listed[3])]  # both parties of B answer on a false piece of A
    a, b = [k.flags(name + bytes([0, 16]) + false) for k in pair]
    z = pair[0].lists[name]
    start = lambda k: bytes(32) + g.H(b"start", [k.pools[r.o.name].link, z.d], 32)
    tries = [replies[1], clone(listed[1]).flags(name + bytes([0, 16]) + c[:32] + rnd("b", n)), tried(clone(listed[1]).flags, name + bytes([0, 16]) + false) or bytes(64)]
    other += max(len(read(r, listed[0], z, [start(listed[0]), t, a, b])) for t in tries)
    judged += len(read(r, listed[0], z, [start(listed[0]), start(listed[1]), a, b])) > 0
    first = next((k for k in sorted(x[0].bodies) if x[0].bodies[k][2] and x[3].bodies[k][2]), None)
    if first is not None:  # the called attempt again, at clones that still hold it free
        lists += 1
        r.ks[3].call(name + bytes([first]) + x[3].bodies[first][1])
        again = r.ask([first], b"other")
        out = [r.listed(k, again) for k in kept[:3]] + [tried(r.listed, r.ks[3], again)]
        new = next(iter(kept[2].lists))
        second += out[3] is not None or any(tried(clone(kept[2]).flags, new + bytes([0, 1]) + coin(out[:3] + [t])) is not None for t in [bytes(64)] + out[:3])
        both += tried(kept[2].flags, new + bytes([0, 1]) + coin(out[:3] + [r.listed(kept[3], again)])) is not None
print(f"other chunks of Flags give the same bodies: {same} of 12; flags read on a false coin: {other}; control, with start of party 2 given: {judged} of 6 lists")
print(f"second answers on a called attempt: {second} of {lists}; control, party 4 is cloned too: {both} of {lists}")
g, shares = key(2)
equal = shared = 0
for n in range(4):
    r = Run(g, shares, ("five", n), 12)
    twins, ask = [r.twin(2, r.links[2]), r.twin(2, rnd("link", n))], r.ask(range(12), b"msg", 3)
    c = coin([r.listed(k, ask) for k in r.ks])
    name = next(iter(r.ks[0].lists))
    a, b, d = [k.flags(name + bytes([0, 12]) + c) for k in [r.ks[2]] + [k for k in twins if r.listed(k, ask)]]
    equal, shared = equal + (a == b), shared + sum(u == v for u, v in zip(split(a[66:], 16), split(d[66:], 16)))
print(f"slots: a clone on the same string sends the same bytes in {equal} of 4 lists; blocks of 16 bytes shared under another string: {shared}")
