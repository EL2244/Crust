"""Pair keys, keys of three, parts and lists (sections 1, 4, 6 and 7 of specs/large-engine.md).
A holder is a generator that yields its messages and takes replies, and the coordinator takes messages and yields replies."""
import ml_kem
from large_engine_base import *

def cut(data, size, count):
    need(len(data) == size * count, "Malformed")
    return [data[i * size:(i + 1) * size] for i in range(count)]
def others(M, j): return [l for l in range(M) if l != j]
def toward(parts, M):  # parts[j] lists what j sends toward each other holder; the result lists what each holder gets
    return [[parts[j][l - (l > j)] for j in others(M, l)] for l in range(M)]
def ends(j, l): return bytes(sorted((j, l)))

class Keys:
    """The stored form of a holder."""
    def __init__(k, stored):
        need(len(stored) > 64 and H("keys", stored[:-64]) == stored[-64:], "Malformed")
        k.terms, k.j, k.setup, k.holders = Terms(*stored[:3]), stored[3], stored[4:68], stored[68:132]
        keys = cut(stored[132:-64], 32, (len(stored) - 196) // 32)
        k.pair, k.three = keys[:k.terms.M], dict(zip(groups_of(k.terms.M, k.j), keys[k.terms.M:]))
    def admit(k, t):  # terms of a plan or a list, on these keys
        t.check(); need((t.N, t.f, t.k0) == (k.terms.M, k.terms.f, k.terms.k) and k.j in t.members)
        return t.members.index(k.j)
    def layer(k, t, kid): return b"".join(bytes(32) if l == k.j else F(k.pair[l], "layer", k.setup + kid + ends(k.j, l)) for l in t.members)
def store(t, j, name, holders, keys): x = t.bytes() + le(j, 1) + name + holders + b"".join(keys); return x + H("keys", x)
def groups_of(M, j): return [tuple(sorted((j, a, b))) for b in others(M, j) for a in others(M, j) if a < b]

def pair_holder(t, j, seed, eks, new):
    t.check(); need(t.whole); fresh(new)
    ek, dk = ml_kem.KeyGen_internal(seed[:32], seed[32:])
    need(len(set(eks)) == len(eks) == t.M and eks[j] == ek)
    salt = H("setup-salt", new + seed)
    salts = cut((yield salt), 64, t.M); need(salts[j] == salt and all(map(ml_kem.valid_key, eks)))
    setup = H("setup-name", t.bytes() + b"".join(eks) + b"".join(salts))
    made = {l: ml_kem.Encaps_internal(eks[l], H("setup-coins", seed + new + setup + bytes([j, l]), 32)) for l in others(t.M, j)}
    got = cut((yield b"".join(c for _, c in made.values())), 1568, t.M - 1)
    keys = [bytes(32)] * t.M
    for l, c in zip(others(t.M, j), got):
        both = made[l][0], ml_kem.Decaps(dk, c)
        keys[l] = H("setup-pair", setup + ends(j, l) + b"".join(both if j < l else both[::-1]), 32)
    echo = lambda a, b: F(keys[a + b - j], "setup-echo", setup + bytes([a, b]))
    got = cut((yield b"".join(echo(j, l) for l in others(t.M, j))), 32, t.M - 1)
    need(got == [echo(l, j) for l in others(t.M, j)], "Test")
    return store(t, j, setup, H("holders", b"".join(eks)), keys)
def pair_coordinator(t):
    messages = yield
    t.check(); need(t.whole)
    messages = yield [b"".join(cut(m, 64, 1)[0] for m in messages)] * t.M
    for size in (1568, 32): messages = yield [b"".join(x) for x in toward([cut(m, size, t.M - 1) for m in messages], t.M)]

def roles(G): i = sum(G) % 3; return G[i], G[(i + 1) % 3], G[(i + 2) % 3]  # maker, next and third
def sent_keys(M, maker, third): return [G for G in groups_of(M, maker) if roles(G)[::2] == (maker, third)]
def group_holder(t, k, new):
    j, M = k.admit(t), t.M
    need(t.whole and not k.three); fresh(new)
    salt = H("group-salt", new + k.setup + le(j, 1))
    salts = cut((yield salt), 64, M); need(salts[j] == salt)
    name = H("group-name", k.setup + b"".join(salts))
    keys = {G: F(k.pair[sum(roles(G)[:2]) - j], "group-key", name + bytes(G)) for G in groups_of(M, j) if roles(G)[2] != j}
    pad = lambda a, b: F(k.pair[a + b - j], "group-send", name + bytes([a, b]), 0)
    out = [xor(keys[G], s.read(32)) for l in others(M, j) for s in [pad(j, l)] for G in sent_keys(M, j, l)]
    mine = [(G, s) for l in others(M, j) for s in [pad(l, j)] for G in sent_keys(M, l, j)]
    for (G, s), x in zip(mine, cut((yield b"".join(out)), 32, len(mine))): keys[G] = xor(x, s.read(32))
    def echo(a, b):
        both = sorted((G for G in keys if a in G and b in G), key=lambda G: sum(G))
        h = H("group-both", b"".join(H("group-hash", keys[G] + name + bytes(G)) for G in both))
        return F(k.pair[a + b - j], "group-echo", name + bytes([a, b]) + h)
    got = cut((yield b"".join(echo(j, l) for l in others(M, j))), 32, M - 1)
    need(got == [echo(l, j) for l in others(M, j)], "Test")
    return store(t, j, name, k.holders, k.pair + [keys[G] for G in groups_of(M, j)])
def group_coordinator(t):
    messages = yield
    t.check(); need(t.whole); M = t.M
    messages = yield [b"".join(cut(m, 64, 1)[0] for m in messages)] * M
    replies = [b""] * M
    for j, m in enumerate(messages):
        parts = iter(cut(m, 32, sum(len(sent_keys(M, j, l)) for l in range(M))))
        for l in others(M, j): replies[l] += b"".join(next(parts) for _ in sent_keys(M, j, l))
    messages = yield replies
    yield [b"".join(x) for x in toward([cut(m, 32, M - 1) for m in messages], M)]

# A list has parts (ring, count, degree).
def list_mac(t, k, name, a, b, data):
    a, b = t.members[a], t.members[b]
    return F(k.pair[a + b - k.j], "list", name + bytes([a, b]) + H("points", data))
def list_send(t, k, name, parts, points):
    j, data = t.members.index(k.j), b"".join(listed(r, x) for (r, _, _), x in zip(parts, points))
    return data + b"".join(list_mac(t, k, name, j, l, data) for l in others(t.M, j))
def list_read(t, parts, readers):
    """The coordinator's side: the public part of the reply, the sum for each holder and the points shown."""
    need(all(d + t.f < t.M for _, _, d in parts))
    points = [[x.listed(r, count) for r, count, _ in parts] for x in readers]
    macs = toward([[x.bytes(32) for _ in range(t.M - 1)] for x in readers], t.M)
    shown = [np.concatenate([points[j][i] for j in range(d + 1)]) for i, (_, _, d) in enumerate(parts)]
    return b"".join(listed(r, x) for (r, _, _), x in zip(parts, shown)), [xor(*m) for m in macs], shown
def list_shown(t, parts, reader):
    need(all(d + t.f < t.M for _, _, d in parts))
    return [np.concatenate([reader.listed(r, count) for _ in range(d + 1)]) for r, count, d in parts], reader.bytes(32)
def list_test(t, k, name, parts, points, shown, total):
    j, data = t.members.index(k.j), [b""] * t.M
    for (r, _, d), own, x in zip(parts, points, shown):
        full = r.mm(r.lagrange(t.points(r, range(d + 1)), t.points(r)), x).reshape(t.M, r.w, -1)
        need((full[j] == own).all(), "Test")
        data = [a + listed(r, b) for a, b in zip(data, full)]
    need(total == xor(*(list_mac(t, k, name, l, j, data[l]) for l in others(t.M, j))), "Test")
def list_slots(t, r, d, shown, k=None): return r.mm(r.lagrange(t.points(r, range(d + 1)), t.slots(r, k)), shown)
def list_holder(t, k, name, parts, points):
    k.admit(t)
    reader = Reader((yield list_send(t, k, name, parts, points)))
    shown, total = list_shown(t, parts, reader); reader.end()
    list_test(t, k, name, parts, points, shown, total)
def list_coordinator(t, parts, slots):
    readers = [Reader(m) for m in (yield)]
    t.check()
    public, sums, shown = list_read(t, parts, readers)
    for x in readers: x.end()
    slots += [listed(r, list_slots(t, r, d, x)) for (r, _, d), x in zip(parts, shown)]
    yield [public + s for s in sums]
