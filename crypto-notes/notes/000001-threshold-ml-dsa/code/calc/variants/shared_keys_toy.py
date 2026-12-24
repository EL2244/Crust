"""Pingo's key generation, stores and verifiers, as parties that take messages and make the tests of Tables A and B (proofs/pingo-keys.md).

Run: python3 shared_keys_toy.py   (under two minutes)

Seeds, boxes, tags, roots, pieces, masks, pads, records and identity keys of ML-DSA-87 have their true sizes. The KEM is ideal, SHAKE256 stands for all hashes,
a generator seeded by the hash for the streams of masks, rounded normals for Sample, floats for Shape, dicts for disks and the version for the form of the commitment.
"The key" ends in a signature that a stock verifier accepts under a key that a verifier of Table B took.
The plays are the moves of Table 4, of the list of rules under it, and three of the limits and of Table A. The plays on names cut seeds to 12 bits, so that a search runs.
"""
import sys
from fractions import Fraction
from itertools import product
from math import ceil, comb, floor, prod

from numba import njit

from _inputs_kit import controls
from _pingo import margin
from _shared_keys import RHO
from _shared_keys_parties import *
from _shared_lack import high, low, totals

RAMP5, STOCK, FOUR, FANO, AFFINE, COVER = ("ramp", 5, 5, 3), ("stock", 5, 5, 3), ("four sets", 5, 5, 3), ("Fano plane", 5, 7, 3), ("affine plane", 5, 9, 3), ("covering", 7, 10, 7)
ONES, bad = np.ones(ALL, np.int64), []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


@njit(cache=False)
def eliminate(m, q):
    """The solution of a linear system modulo q, with the right side in the last column."""
    for c in range(m.shape[1] - 1):
        r = c
        while r < len(m) - 1 and m[r, c] == 0:
            r += 1
        row, inv, b, e = m[r].copy(), 1, m[r, c], q - 2
        while e:
            inv, b, e = inv * b % q if e & 1 else inv, b * b % q, e >> 1
        m[r] = m[c]
        m[c] = row * inv % q
        for x in range(len(m)):
            if x != c and m[x, c]:
                m[x, c:] = (m[x, c:] - m[x, c] * m[c, c:]) % q
    return m[:m.shape[1] - 1, -1]


def solve(A, target, unknown):
    """The vector that is zero off these places and has this image, if the equations outnumber the unknowns."""
    one, rows, x = np.flatnonzero(unknown[:N1]), np.flatnonzero(~unknown[N1:]), zero()
    if len(rows) > len(one):
        rows, a = rows[:len(one) + 8], np.array([[ml.intt(A[r, s], ml.ZETAS) for s in range(5)] for r in range(6)])
        gap = rows[:, None] % 256 - one % 256
        x[one] = ml.centred(eliminate(np.c_[np.where(gap < 0, -1, 1) * a[rows[:, None] // 256, one // 256, gap % 256] % Q, target[rows]], Q))
        x[N1:] = ml.centred(target - image(A, x)) * unknown[N1:]
    return x


class Thief(Holder):
    """The adversary: public values, the seeds of the corrupt runs, and what it learns from the wire."""

    def __init__(s, net, d, rec, runs, form=None):
        super().__init__(net, "thief", True)
        s.read(d, False, form)
        s.parse(rec)
        s.held, s.have, s.seeds, s.more = s.masks, np.zeros(len(s.masks), bool), np.zeros((len(s.masks), 32), np.uint8), []
        for x in runs:
            s.learn(x.held, x.seeds)

    def learn(s, held, seeds):
        for u, x in zip(held, seeds):
            at = (s.masks == u) & ~s.have
            s.seeds[at], s.have[at] = x, True

    def knows(s, group): return bool(s.have[s.masks & mask_of(group) == mask_of(group)].all())
    def known(s): return {u: s.draw("piece", u) for u, _ in s.pieces() if s.knows(u)}

    def key(s):
        part = list(s.known().values()) + s.more
        total = sum(part, zero())
        tries = [total // 1024 if s.ramp else total] + [sum((w * p for w, p in zip(ws, part)), zero()) for ws in product((1, 0), repeat=len(part) * (len(part) < 5))]
        if s.kind == "covering" and not s.more:
            tries.append(total + solve(s.A, (s.t - image(s.A, total)) % Q, sum((s.kept(u) for u, _ in s.pieces() if not s.knows(u)), np.zeros(ALL, bool)) > 0))
        return next((x for x in tries if abs(x).max() < 1000 and (image(s.A, x) == s.t).all()), None)


def signs(net, s, x, tries=60):
    """True if a stock verifier takes a signature from the short vector x, made with wide nonces and no test."""
    for _ in range(tries if x is not None else 0):
        y = np.rint(net.rng.standard_normal(ALL) * np.repeat([110000, 20000], [N1, N2])).astype(np.int64)
        pick = st.steer(st.Key(PS, s.A, s.t0, 20000, flips=6), ml.message_hash(s.pk, b"", b"m"), image(s.A, y))
        sig = pick and st.combine(PS, s.A, s.t1, pick[1], pick[2], pick[3], (pick[0] + y[:N1] + ml.times(pick[3], x[:N1])) % Q)
        if sig:
            return ml.stock_verify(PS, s.pk, b"", b"m", sig)
    return False


class Scene:
    """A description, its machines and the wire of one key generation. won judges a key that a verifier took."""

    def __init__(z, net, row, C=(), version=PADDED, machines=None, **change):
        z.net, z.C, z.ms, z.wire = net, C, machines or [Machine(net) for _ in range(row[2])], {}
        z.d = describe(row, z.ms, version, **change)

    def make(z, move=lambda *a: None, **more):
        def seen(name, runs, sent, views):
            z.runs = runs
            out = move(z, name, sent, views)
            z.wire[name] = list(sent)
            return out
        out = generate(z.net, z.d, z.ms, z.C, move=seen, **more)
        if out:
            z.runs, z.rec, z.cert = out
            z.kid, z.good = H("id", z.rec), [r for r in z.runs if not r.corrupt]
        return bool(out)

    def eye(z, i=1):
        """A run of the adversary that reads the wire only."""
        r = Run(z.net, Machine(z.net), True)
        r.read(z.d, False)
        r.hold(i)
        r.sid, r.seeds = H("view", r.did, [x[0] for x in z.wire["two"]]), np.zeros((len(r.held), 32), np.uint8)
        if "three" in z.wire:
            r.toss([x[0] for x in z.wire["three"]])
        return r

    def thief(z, form=None): return Thief(z.net, z.d, z.rec, [z.runs[c - 1] for c in z.C], form)
    def images(z): return [unpack(op[FRAC * z.runs[0].ramp:], 23).reshape(-1, N2) for _, op in z.eye().opened(z.wire["four"], z.wire["five"])]
    def start(z, i, **more): return (lambda p: p if p.start(**dict(kid=z.kid, number=i, certificate=z.cert) | more) else None)(Process(z.net, z.ms[i - 1]))
    def planted(z): return signs(z.net, z.good[0], ONES if (z.good[0].t == image(z.good[0].A, ONES)).all() else None)
    def lost(z, most=0): return sum(x["string"][2:2 + len(z.rec)] == z.rec for m in {id(r.m.disk): r.m for r in z.good}.values() for x in m.disk.values()) <= most
    def split(z, j, l): return z.runs[j - 1].root((j, l)) != z.runs[l - 1].root((j, l))

    def spoiled(z):
        """t lies far from the image of the sum of all pieces."""
        r, whole = z.good[0], sum({u: p for r in z.runs for u, p in zip(*r.derive())}.values())
        return abs(ml.centred(r.t - image(r.A, (whole - r.phi) // 1024 if r.ramp else whole))).max() > 2**20


def play(row, C=(), move=lambda *a: None, won=lambda z: True, version=PADDED, change={}, **more):
    def run(net):
        z = Scene(net, row, C, version, **change)
        return z.make(move, **more) and won(z)
    return run


def stolen(learn=lambda z, t: None, form=None):
    def won(z):
        t = z.thief(form)
        learn(z, t)
        return signs(z.net, t, t.key())
    return won


def at(name, change, shown=False):
    """A move in one round, on what was sent or on what each party is shown."""
    return lambda z, now, sent, views: change(z, views if shown else sent) if now == name and (views is not None) == shown else None


def both(*moves): return lambda *a: [m(*a) for m in moves] and None
def flipped(x, byte, bit): return x[:byte] + bytes([x[byte] ^ bit]) + x[byte + 1:]
def opens(r, j, i, kem, parcel, cm): return np.frombuffer(r.seal(j, i, cm, kem, parcel[1])[1], np.uint8).reshape(-1, 32)


def cancel(r, ops):
    """The opening that brings the sum of these to the image of ONES, with a fraction of zero on a ramp."""
    frac = ml.pack(-sum(unpack(op[:FRAC], 10) for op in ops) % 1024, 10) if r.ramp else b""
    return frac + ml.pack((image(r.A, ONES) - sum(unpack(op[len(frac):], 23) for op in ops)) % Q, 23)


def string(z, e, j, cov=None):
    """A string sd for place j, its com, and a cov behind which it opens to images below q. With no cov given, the opening is zero."""
    return next((sd, c, v) for sd in iter(lambda: z.net.rng.bytes(64), None) for c, pad in [e.cover(j, sd, e.length(j))] for v in [cov or pad] if unpack(xor(v, pad)[FRAC * e.ramp:], 23).max() < Q)


def lacks(z):
    """The lack per attempt passes 2^-65, where the rows keep about 2^-74."""
    b, top = z.d["B"] / 10**4, z.d["level"] / 100
    return max(high(u, top) + low(d, top, z.d["chain"]) for u, d in totals(z.d["active"], z.d["f"], b, margin(b))) > 2.0**-65


def set_seed(z, public=True):
    """The adversary forms the set seed of the honest signers of a set of T, from public values or with the seeds of the cheaters."""
    group = [j for j in range(1, z.d["T"] + 1) if j not in z.C]
    return z.start(group[0]).sigma(group) == (Thief(z.net, z.d, z.rec, []) if public else z.thief()).sigma(group)


def two_places(net):
    ms = [Machine(net) for _ in range(4)]
    z = Scene(net, STOCK, machines=ms[:1] + ms)
    return z.make(need="place") and z.start(1) and z.start(2)


def middle(net):
    """The description lists a KEM key of the adversary at place 2, and the adversary seals each parcel again."""
    z, (dk, ek), kem, got = Scene(net, STOCK, (4, 5)), net.pair("kem"), {}, []
    z.d["keys"][1] = z.ms[1].public[0], ek

    def again(z, views):
        r = z.eye(2)
        for j, parcel in views[1][1].items():
            kem[j] = parcel[0], net.decaps(dk, parcel[0])
            r.seeds[r.between(j, 2)] = seeds = opens(r, j, 2, kem[j], parcel, views[1][0][j - 1])
            views[1][1][j] = r.seal(j, 2, views[1][0][j - 1], net.encaps(z.ms[1].public[1], net.rng.bytes(32)), seeds.tobytes())
        got[:] = [r]

    def tags(z, views):
        r, c = got[0], z.runs[3]
        r.seeds[r.between(2, 4)] = c.seeds[c.between(2, 4)]
        for j in kem:
            views[j - 1][1][2] = r.same(2, j, kem[j])
    return z.make(both(at("two", again, True), at("three", tags, True))) and stolen(lambda z, t: t.learn(got[0].held, got[0].seeds))(z)


def each_image(z, t):
    """Linear algebra on each open image of a covering."""
    imgs = z.images()
    t.more = [solve(t.A, imgs[c - 1][[v for v, x in t.pieces() if x == c].index(u) % len(imgs[c - 1])], t.kept(u)) for u, c in t.pieces() if not t.knows(u)]


def each_sum(z, t):
    """Linear algebra on each honest contribution, less the known pieces and the masks toward cheaters."""
    imgs, part = z.images(), t.known()
    for h in (r.i for r in z.good):
        rest = imgs[h - 1][0] + sum(z.runs[c - 1].shift(h)[1] for c in z.C) - image(t.A, sum((p for (u, c) in t.pieces() if c == h and u in part for p in [part[u]]), zero()))
        lack = [u for u, c in t.pieces() if c == h and u not in part]
        t.more += [solve(t.A, rest % Q, sum(map(t.kept, lack)) > 0 if t.kind == "covering" else np.ones(ALL, bool))] if lack else []


def false_image(z, sent):
    r = z.runs[z.C[0] - 1]
    x = unpack(r.op[FRAC * r.ramp:], 23)
    sent[r.i - 1] = r.commit(r.op[:FRAC * r.ramp] + ml.pack((x + 3000000 * (np.arange(len(x)) == 0)) % Q, 23))


def more_images(z, sent):
    r = z.runs[z.C[0] - 1]
    sent[r.i - 1] = r.commit(r.op + ml.pack(image(r.A, ONES), 23))


def same_dealer(z, t):
    for u, d in zip(t.masks[~t.have], t.dealer[~t.have]):
        t.learn([u], t.seeds[t.have & (t.dealer == d)][:1])


def same_coins(z, t):
    """Cheater 4 reads the coins of the ciphertext that party 1 sent it, and encapsulates on them to party 2."""
    r, (cm, parcels) = z.eye(2), z.wire["two"][0]
    kem = z.net.encaps(z.d["keys"][1][1], z.net.plain[z.ms[3].public[1], parcels[4][0]])
    t.learn(r.held[r.between(1, 2)], opens(r, 1, 2, kem, parcels[2], cm))


def fixed_toss(net):
    """The coordinator lists digests of its own coins at all places. It wins if the matrix is the one that it knew before round 1."""
    z, mine = Scene(net, FOUR), [net.rng.bytes(64) for _ in range(5)]
    cms = [H("coin", H("description", z.d), j, c) for j, c in enumerate(mine, 1)]
    rho, put = H("toss", H("view", H("description", z.d), cms), mine, size=96)[:32], lambda x: lambda z, views: [v.__setitem__(0, x) for v in views] and None
    return z.make(both(at("two", put(cms), True), at("three", put(mine), True)), tries=1) and z.good[0].rho == rho


def last_coin(z, sent):
    r, others = z.runs[0], [x[0] for x in sent[1:]]
    sent[0] = next(c for c in iter(lambda: z.net.rng.bytes(64), None) if H("toss", r.sid, [c] + others, size=96)[:2] < b"\0\x10"), sent[0][1]


def coin_again(z, sent):
    """All coins have shown. The cheater picks a new digest, and the coordinator delivers round 2 again."""
    r, old = z.runs[0], z.wire["two"]
    cms = lambda c: [H("coin", r.did, 1, c)] + [x[0] for x in old[1:]]
    r.coin = next(c for c in iter(lambda: z.net.rng.bytes(64), None) if H("toss", H("view", r.did, cms(c)), [c] + [x[0] for x in sent[1:]], size=96)[:2] < b"\0\x10")
    r.cm = cms(r.coin)[0]
    new = [r.deal()] + old[1:]
    sent[:] = [x.two(digests=cms(r.coin), parcels={j: y[1][x.i] for j, y in enumerate(new, 1) if j != x.i}) for x in z.runs]


def own_parcel(z, views):
    for i in (1, 2, 3):
        r = z.eye(i)
        views[i - 1][1][i] = r.seal(i, i, views[i - 1][0][i - 1], z.net.encaps(z.d["keys"][i - 1][1], z.net.rng.bytes(32)), z.net.rng.bytes(32 * r.between(i, i).sum()))


def two_seeds(holders, to):
    def change(z, sent):
        r = z.runs[z.C[0] - 1]
        r.fooled[to] = r.seeds.copy()
        r.fooled[to][r.held == mask_of(holders)] = np.frombuffer(r.fresh(), np.uint8)
        sent[r.i - 1] = r.deal()
    return at("two", change)


def off_curve(z):
    """A value is shared from the set seeds, as in section 1 of the design. The points of parties 2 to 5 lie on no polynomial of degree 2."""
    p, every = 2**255 - 19, range(1, 6)
    piece = lambda x, U: int.from_bytes(H("value", x.sigma([j for j in every if j not in U]), size=32), "little")
    y = [sum(piece(x, U) * prod((u - j) * pow(u, -1, p) for u in U) for U in combinations(every, 2) if j not in U) for j in every[1:] for x in [z.start(j)]]
    return (y[3] - 3 * y[2] + 3 * y[1] - y[0]) % p != 0


def two_noises(z): return (z.start(2).draw("noise", (2, 3)) != z.start(3).draw("noise", (2, 3))).mean() > 0.9
def reflect(z, views): views[1][1][3], views[2][1][2] = views[2][1][2], views[1][1][3]
def flip_box(z, views): views[2][1][1] = (lambda ct, box, tag: (ct, flipped(box, 0, 1), tag))(*views[2][1][1])


def lines(fits):
    """On the Fano plane: two cheaters, the third point of their line, its holders and carrier, and the dealers of its three seeds."""
    masks, dealer = holder_sets(7, 5)
    for m, b in enumerate(listed(FANO[0], 7, 3)):
        u = tuple(j for j in range(1, 8) if j not in b)
        for x in b:
            C, deals = tuple(j for j in b if j != x), {y: int(dealer[masks == mask_of(u + (y,))][0]) for y in b}
            if fits(C, x, u, u[m % 4], deals):
                return C, x, u, u[m % 4], deals


def fifth(net):
    """A cheater deals a seed with five holders, and seals another one to the holder that lacks the piece above it."""
    _, x, u, _, deals = lines(lambda C, x, u, h, deals: deals[x] != x)
    other = next(j for j in u if j != deals[x])
    return play(FANO, (deals[x],), two_seeds(u + (x,), x), lambda z: z.split(x, other))(net)


def forged_parcels(net):
    """The hidden seed has a dealer that lacks the piece above it. The adversary seals a seed of its own to the four holders, in the name of this dealer."""
    C, x, u, _, _ = lines(lambda C, x, u, h, deals: deals[x] == x)
    z, mine = Scene(net, FANO, C), {mask_of(u + (x,)): np.frombuffer(net.rng.bytes(32), np.uint8)}

    def forge(z, views):
        cm = views[0][0][x - 1]
        for c in C:
            r, parcel = z.eye(c), views[c - 1][1][x]
            mine.update(zip(r.held[r.between(x, c)].tolist(), opens(r, x, c, (parcel[0], net.decaps(z.ms[c - 1].dk, parcel[0])), parcel, cm)))
        for h in u:
            r = z.eye(h)
            views[h - 1][1][x] = r.seal(x, h, cm, net.encaps(z.d["keys"][h - 1][1], net.rng.bytes(32)), b"".join(mine[int(m)].tobytes() for m in r.held[r.between(x, h)]))
    return z.make(at("two", forge, True)) and stolen(lambda z, t: t.learn(list(mine), list(mine.values())))(z)


def replayed(z, h):
    """A new run of party h on the recorded messages of all others. Gives the run and its replies, up to the first refusal."""
    r, out = Run(z.net, z.ms[h - 1]), []
    out.append(r.one(description=z.d))
    for name, fields in ROUNDS[:3]:
        old = z.wire[name]
        mix = [out[-1] if j == h else x for j, x in enumerate(old, 1)]
        out.append(getattr(r, name)(**dict(zip(fields, ([x[0] for x in mix], {j: x[1][h] for j, x in enumerate(old, 1) if j != h}) if len(fields) == 2 else (mix,)))))
        if out[-1] is None:
            break
    return r, out


def two_matrices(net):
    """The carrier of the hidden piece deals none of its seeds. A second run on recorded parcels opens its image under another matrix."""
    C, x, u, h, _ = lines(lambda C, x, u, h, deals: h not in deals.values())
    z = Scene(net, FANO, C)
    z.make()
    r, out = replayed(z, h)
    if out[-1] is None:
        return False
    e, t, place = z.eye(), z.thief(), [v for v, c in r.pieces() if c == h].index(u)
    e.sid = H("view", e.did, [out[0][0] if j == h else y[0] for j, y in enumerate(z.wire["two"], 1)])
    e.toss([out[1][0] if j == h else y[0] for j, y in enumerate(z.wire["three"], 1)])
    old, new = z.images()[h - 1][place], unpack(xor(out[2][1], e.cover(h, out[3], len(out[2][1]))[1]), 23).reshape(-1, N2)[place]
    gap = np.array([ml.ntt(p, ml.ZETAS) for p in ((old - new) % Q).reshape(6, 256)])
    hat = np.array([eliminate(np.c_[(t.A - e.A)[:, :, k] % Q, gap[:, k]], Q) for k in range(256)]).T
    s1 = np.r_[ml.centred(np.concatenate([ml.intt(np.ascontiguousarray(p), ml.ZETAS) for p in hat])), np.zeros(N2, np.int64)]
    t.more = [s1 + np.r_[np.zeros(N1, np.int64), ml.centred(old - image(t.A, s1))]]
    return signs(net, t, t.key())


def shown(z, t):
    """A run on recorded parcels fails, and the adversary reads the log of its host."""
    r, out = replayed(z, 2)
    r.ended()
    for x in z.ms[1].log:
        t.learn(*x)


def stalled(net):
    """A second run of party 2 takes the parcels of a run in flight and stalls after round 2. The first run then certifies its key."""
    def aside(z, sent):
        r = Run(net, z.ms[1])
        own = r.one(description=z.d)
        r.two(digests=[own[0] if j == 2 else x[0] for j, x in enumerate(sent, 1)], parcels={j: x[1][2] for j, x in enumerate(sent, 1) if j != 2})
        r.ended()
    return play(STOCK, (4, 5), at("two", aside), stolen(lambda z, t: [t.learn(*x) for x in z.ms[1].log[-1:]]))(net)


def guessed(names):
    """Seeds have 12 bits. The coordinator alone hashes each value under root and piece, for this many names of sets, and looks the images up among all ten open images."""
    def search(z, t):
        found = {}
        for (u, _), x in product(t.pieces()[:names], range(2**12)):
            t.seeds[t.masks == mask_of(u)] = np.frombuffer(x.to_bytes(32, "little"), np.uint8)
            p = t.draw("piece", u)
            found[image(t.A, p).tobytes()] = p
        t.more = [found[x.tobytes()] for v in z.images() for x in v if x.tobytes() in found]

    def run(net):
        net.seed_bits = 12
        return play(STOCK, won=stolen(search))(net)
    return run


def grind(z, sent):
    """The dealer sees all digests, forms sid and tries seeds until the piece begins with 4, 4, 4."""
    r = z.runs[0]
    r.sid, r.salt = H("view", r.did, [x[0] for x in sent]), bytes(64)
    while (r.draw("piece", (1, 2, 3))[:3] != 4).any():
        r.seeds[0] = np.frombuffer(r.fresh(), np.uint8)
    sent[0] = r.deal()


def unchecked(used):
    """Runs start again until an honest rest fails the key check. With used, the coordinator asks the processes on each certified key to serve each set, until some stop."""
    def run(net):
        z = Scene(net, FOUR)
        while z.make(tries=1):
            if used:
                seen = {bool(p.serve(group=x)) for i in range(1, 6) for p in [z.start(i)] for x in p.actives() if i in x}
                if False in seen:
                    return True in seen
            elif not all(r.passes() for r in z.runs):
                return bool(z.start(1))
        return False
    return run


def rush(z, sent):
    r = z.runs[z.C[0] - 1]
    others, size = [v for j, (_, v) in enumerate(sent, 1) if j != r.i], IMG if r.open else len(r.op)
    own = cancel(r, [v[k:k + size] for v in others + [r.op[size:]] for k in range(0, len(v), size)])
    sent[r.i - 1] = r.commit(own + r.op[size:])


def behind(listed_, alone=False):
    """The adversary names strings of its own at the honest places, behind the true values cov or behind values of its own. The first place cancels what they open to."""
    mine = {}

    def four(z, views):
        e, true = z.eye(), views[0][0]
        for j in range(2, 6):
            mine[j] = string(z, e, j, None if alone else true[j - 1][1])
        sd = z.net.rng.bytes(64)
        c, pad = e.cover(1, sd, e.length(1))
        mine[1] = sd, c, xor(cancel(e, [xor(mine[j][2], e.cover(j, mine[j][0], len(pad))[1]) for j in range(2, 6)]), pad)
        for v in views:
            v[0] = [(mine[j][1] if listed_ or j == 1 else true[j - 1][0], mine[j][2]) for j in range(1, 6)]
    return both(at("four", four, True), at("five", lambda z, views: [v.__setitem__(0, [mine[j][0] for j in range(1, 6)]) for v in views] and None, True))


def one_string():
    """The coordinator alone names a string of its own at place 2, behind the true cov."""
    mine = []

    def four(z, sent):
        mine[:] = string(z, z.eye(), 2, sent[1][1])
        sent[1] = mine[1], mine[2]
    return both(at("four", four), at("five", lambda z, sent: sent.__setitem__(1, mine[0])))


def own_string(z, views):
    """Each party is shown another string at its own place, which opens in range."""
    for i, v in enumerate(views, 1):
        v[0][i - 1] = string(z, z.eye(), i, z.wire["four"][i - 1][1])[0]


def late_string(z, sent):
    """The cheater sees all strings, and tries strings of its own until the first value of t has eight low bits of zero."""
    r = z.runs[0]
    rest = sum(unpack(op, 23)[0] for _, op in r.opened(r.pairs, sent)[1:])
    sent[0] = next(sd for sd in iter(lambda: z.net.rng.bytes(64), None) for x in [unpack(xor(r.pairs[0][1], r.cover(1, sd, IMG)[1]), 23)] if (x[0] + rest) % Q % 256 == 0 and x.max() < Q)


def moved(z, sent): sent[1] = sent[1][0], flipped(sent[1][1], 2, 32)


def moved_apart(z, views):
    for i, v in enumerate(views, 1):
        j = 2 if i == 2 else 1
        v[0][j] = v[0][j][0], flipped(v[0][j][1], 2, 32)


def images_apart(z, views):
    """Each party is shown a shifted image of a piece that it lacks."""
    e = z.eye()
    for i, v in enumerate(views, 1):
        u, c = next(x for x in e.pieces() if i not in x[0])
        v[0][c - 1] = v[0][c - 1][0], flipped(v[0][c - 1][1], IMG * [x for x, y in e.pieces() if y == c].index(u) + 2, 32)


def twice(z, sent):
    """All strings have shown. The cheater commits again, and the coordinator delivers a second list."""
    r = z.runs[0]
    pairs = [r.commit(cancel(r, [op for _, op in r.opened(r.pairs, sent)[1:]]))] + r.pairs[1:]
    sent[:] = [x.four(pairs=pairs) for x in z.runs]


def after_refusal(z, sent):
    """A false string makes all refuse. Then the same move as for a second list."""
    for x in z.runs[1:]:
        x.five(strings=[bytes(64)] + sent[1:])
    twice(z, sent)


def own_entry(z, views):
    """Behind bare commitments the coordinator shifts the own opening of each party, so that all sum to its key."""
    e, true = z.eye(), views[0][0][:]
    for i, v in enumerate(views):
        v[0][i] = cancel(e, [x[:-32] for j, x in enumerate(true) if j != i]) + true[i][-32:]


def bare_list():
    """Behind bare commitments the coordinator lists digests and openings of its own."""
    mine = []

    def four(z, views):
        e, rest = z.eye(), [bytes(IMG)] * 4
        mine[:] = [op + z.net.rng.bytes(32) for op in [cancel(e, rest)] + rest]
        for v in views:
            v[0] = [(H("commit", e.sid, j, x), b"") for j, x in enumerate(mine, 1)]
    return both(at("four", four, True), at("five", lambda z, views: [v.__setitem__(0, mine) for v in views] and None, True))


def late_opening(z, sent): sent[0] = cancel(z.runs[0], [x[:-32] for x in sent[1:]]) + sent[0][-32:]
def copied(z, sent): sent[0] = sent[1]
def own_changed(z, views): [v[0].__setitem__(i, z.net.rng.bytes(64)) for i, v in enumerate(views)]


def above_q(z, sent):
    r = z.runs[0]
    x = unpack(r.op, 23)
    x[x.argmin()] += Q * (x.min() < 2**23 - Q)
    sent[0] = r.commit(ml.pack(x, 23))


def one_host(word):
    """Parties 1 and 2 share a disk. With word, party 1 starts and drops other strings."""
    def run(net):
        disk = {}
        z = Scene(net, STOCK, machines=[Machine(net, disk), Machine(net, disk)] + [Machine(net) for _ in range(3)])
        return z.make() and (not word or z.start(1).tidy(kid=z.kid, number=1, sender="caller")) and z.lost(4)
    return run


def two_groups(net):
    """Two parties share a disk, each at place 1 of a description of its own. Both start, and the first drops other strings."""
    disk = {}
    z, y = (Scene(net, STOCK, machines=[Machine(net, disk)] + [Machine(net) for _ in range(4)]) for _ in range(2))
    return z.make() and y.make() and y.start(1) and z.start(1).tidy(kid=z.kid, number=1, sender="caller") and y.lost(4)


def both_lists(net):
    """The same machines serve two descriptions. The group of the second names its kid, and all parties drop other strings."""
    z = Scene(net, STOCK)
    z.make()
    y = Scene(net, FOUR, machines=z.ms)
    return y.make() and all(z.start(i) and y.start(i).tidy(kid=y.kid, number=i, sender="caller") for i in range(1, 6)) and z.lost()


def second_run(word):
    """Two keys are certified on one description. The group uses the first."""
    def run(net):
        z = Scene(net, STOCK)
        z.make()
        y = Scene(net, STOCK, machines=z.ms)
        y.make()
        for i in range(1, 6) if word else ():
            z.start(i), y.start(i).tidy(kid=y.kid, number=i, sender="coordinator")
        return z.lost()
    return run


def dropped(net):
    """The group names the first of two certified keys, and party 1 drops the string of the second. A verifier that is told the second kid has taken this key."""
    z = Scene(net, STOCK, (4, 5))
    z.make()
    y = Scene(net, STOCK, (4, 5), machines=z.ms)
    return y.make() and z.start(1).tidy(kid=z.kid, number=1, sender="caller") and stolen(lambda y, t: [t.learn(*x) for x in z.ms[0].log])(y)


def early_word(net):
    """The group names a kid after round 5, and a cheater holds its signature back. The move wins if no later run ends."""
    z = Scene(net, STOCK, (1,))
    z.make()
    for r in z.good:
        Process(net, r.m).tidy(kid=z.kid, number=r.i, sender="caller")
    return not z.make()


def one_certificate(net):
    """The coordinator hands the certificate to party 1 only, and the group names kid. The others ask party 1. The move wins if they cannot start and no later run ends."""
    z = Scene(net, STOCK)
    z.make()
    first = z.start(1)
    first.tidy(kid=z.kid, number=1, sender="caller")
    got = first.hand()
    return not any([z.start(i, certificate=got and got[1]) for i in range(2, 6)]) and not z.make()


def in_flight(net):
    """The word of the group comes while another run waits for round 4."""
    z = Scene(net, STOCK)
    z.make()
    return Scene(net, STOCK, machines=z.ms).make(at("four", lambda y, sent: [z.start(i).tidy(kid=z.kid, number=i, sender="caller") for i in range(1, 6)] and None), tries=1)


def swapped_files(net):
    """Two files change places on one disk. A start on the key in use loads another key, and the word of the group then drops the first."""
    z = Scene(net, STOCK)
    z.make()
    y = Scene(net, STOCK, machines=z.ms)
    y.make()
    z.start(1), y.start(1)
    swap((z.kid, 1), (y.kid, 1))(z, z.ms[0].disk)
    p = z.start(1, certificate=None)
    return p and p.kid == y.kid and p.tidy(kid=z.kid, number=1, sender="caller") and z.lost(4)


def swapped_numbers(net):
    disk = {}
    z = Scene(net, STOCK, machines=[Machine(net, disk), Machine(net, disk)] + [Machine(net) for _ in range(3)])
    z.make()
    swap((z.kid, 1), (z.kid, 2))(z, disk)
    p = z.start(1)
    return p and p.i == 2


def other_group(net, both=True):
    """Three honest machines of a stock group serve a description on the Fano plane, beside four places of the adversary. A verifier of the stock group is told this kid.
    With both, the machines have first made a key on the description of the stock group."""
    z = Scene(net, STOCK, (4, 5))
    both and z.make()
    y, v = Scene(net, FANO, (4, 5, 6, 7), machines=z.ms + [Machine(net), Machine(net)]), Verifier(net, "v")
    return y.make() and v.take(description=z.d, kid=y.kid, record=y.rec, certificate=y.cert[:5]) and signs(net, v, y.thief().key())


def taken(how):
    """The adversary hands a verifier a record on a key of its own."""
    def run(net):
        z = Scene(net, STOCK, (1, 2))
        z.make()
        d = z.d | dict(level=50) if how == "row" else z.d
        rho = net.rng.bytes(32)
        rec = H("description", d) + z.rec[64:256] + rho + ml.pack(image(ml.expand_a(PS, rho), ONES), 23)
        if how == "q":
            t = unpack(z.rec[-IMG:], 23)
            t[t.argmin()] += Q
            rec = z.rec[:-IMG] + ml.pack(t, 23)
        v, told = Verifier(net, "v"), how in ("told", "q", "after")
        v.read(d, False)
        kid = z.kid if told else H("id", rec)
        cert = z.cert if told else [z.ms[j % 2].sk.sign(v.signed(kid, j + 1), CERTIFY) for j in range(2 if how == "short" else 5)]
        if how == "after":  # it holds the true key, refuses this record and then tests a signature
            return v.take(description=d, kid=z.kid, record=z.rec, certificate=z.cert) and not v.take(description=d, kid=kid, record=rec, certificate=cert) and signs(net, v, ONES)
        return v.take(description=d, kid=kid, record=rec, certificate=cert) and (how == "q" or signs(net, v, ONES))
    return run


def refused_key(loaded):
    """Two cheaters hold a piece on the Fano plane, and its carrier lists a false image. Its two honest holders refuse, and the other three parties are handed a certificate.
    With loaded, their processes stand on an earlier key. The move then wins if each refuses, and still hands out the record of the new key and uses a rest of it."""
    def run(net):
        z = Scene(net, FANO, (3, 5))
        who = {i: z.start(i) for i in (1, 2, 4)} if loaded and z.make() else {}
        runs, sent = rounds(net, z.d, z.ms, z.C, move=lambda name, runs, sent, views: (setattr(z, "runs", runs), at("four", false_image)(z, name, sent, views))[1])
        if runs[0].at != 6 or sent.count(None) != 2:
            return False
        z.kid, z.cert = runs[0].kid, [x or sent[2] for x in sent]
        if not loaded:
            return all(z.start(i) for i in (1, 2, 4))
        uses = lambda p, r, x: p.use(kind="rest", group=x) == H("used", r.split([x])[1][0].astype(np.int64))
        return who and all(not p.start(kid=z.kid, number=i, certificate=z.cert) and p.hand()[0] == runs[0].rec and uses(p, runs[i - 1], next(x for x in p.actives() if i in x)) for i, p in who.items())
    return run


def fault(row, change, won):
    """A fault on the disk of party 1, between two starts."""
    def run(net):
        z = Scene(net, row)
        z.make()
        true = z.start(1)
        want = {x: true.use(kind=x[0], group=x[1]) for x in (("piece", (1, 2, 3)), ("rest", (1, 2, 3)), ("rest", (1, 2, 4)))}
        true.derive()
        change(z, true.store)
        again = z.start(1)
        return again and won(true, again, want)
    return run


def goes_on(row, won):
    """The store of party 1 tears under a process. The process runs step 19 again, refuses, and is then asked for a rest."""
    def run(net):
        z = Scene(net, row)
        z.make()
        true, again = z.start(1), z.start(1)
        true.derive()
        torn(z, again.store)
        return not again.start(kid=z.kid, number=1) and again.use(kind="rest", group=(1, 2, 3)) and won(true, again, None)
    return run


def torn(z, store): store["string"] = flipped(store["string"], 2 + len(z.rec), 1)
def other_row(z, store): store["description"] = describe(FOUR, z.ms)
def swap(a, b): return lambda z, store: store.update({a: store[b], b: store[a]})
def bent(z, store): store["rest", (1, 2, 3)] = store["rest", (1, 2, 3)][0] + 1, store["rest", (1, 2, 3)][1]
def wrong(true, again, want): return again.use(kind="rest", group=(1, 2, 3)) not in (None, want["rest", (1, 2, 3)])
def noise_anew(true, again, want): return (again.derive()[1][1:] == true.drawn[1][1:]).all() and (again.noises[0] != true.noises[0]).mean() > 0.9
def other_share(true, again, want): return (again.made("share", (1, 2, 3)) != true.made("share", (1, 2, 3))).mean() > 0.5


def second(net):
    """Party 2 of a run stands in a second description beside cheaters only. They hand it the parcel that party 1 sent it in the first run."""
    z = Scene(net, STOCK)
    z.make()
    y = Scene(net, STOCK, (1, 3, 4, 5), machines=[z.ms[1] if j == 2 else Machine(net) for j in range(1, 6)])

    def old(y, views): views[1][0][0], views[1][1][1] = z.wire["two"][0][0], z.wire["two"][0][1][2]
    return y.make(at("two", old, True)) or "three" in y.wire


def honest(row, version=PADDED):
    """Key generation, the last delivery, a restart and a start. All members of each group hold one seed, and the shares of two active sets sign."""
    def run(net):
        z = Scene(net, row, version=version)
        z.make()
        for i, m in enumerate(z.ms, 1):
            z.start(i), m.restart()
        who = {i: z.start(i, certificate=None) for i in range(1, row[2] + 1)}
        p, groups = who[1], [x for k in (1, 2, who[1].g) for x in combinations(who, k)]
        key = lambda A: ml.centred(sum(w[0].astype(np.int64) % Q * pow(D, -1, Q) for i in A for w, _, D in [who[i].split([A])]) - p.phi * INV)
        agree = all(len({who[i].sigma(x) for i in x}) == 1 for x in groups)
        return agree and all(signs(net, p, key(A)) for A in (p.actives()[0], p.actives()[-1])) and {x[2] for x in net.refused} <= {"V5"}
    return run


def empty_box(net):
    """Party 4 deals no seed. A parcel in its name passes at party 1, and party 4 then refuses."""
    z = Scene(net, STOCK)

    def forge(z, views): views[0][1][4] = z.eye().seal(4, 1, views[0][0][3], net.encaps(z.ms[0].public[1], net.rng.bytes(32)), b"")
    return not z.make(at("two", forge, True)) and net.refused == [(4, "three", "V4")]


def tidied(net):
    z = Scene(net, STOCK)
    z.make(), z.make()
    return all(z.start(i).tidy(kid=z.kid, number=i, sender="caller") and len(m.disk) == 1 and z.start(i, certificate=None) for i, m in enumerate(z.ms, 1))


REFLECTED = play(FOUR, (1,), both(two_seeds((1, 2, 3), 3), at("three", reflect, True)), lambda z: z.split(2, 3))
GRIND = play(STOCK, (1,), at("two", grind), lambda z: (z.runs[1].drawn[1][0][:3] == 4).all())
after = lambda act: lambda z: [act(z, r) for r in z.good] and z.lost()
TABLE = (("line", "a printed line; fewer active signers give the key", [play(r, (1, 3), won=stolen(), change=dict(active=2)) for r in (STOCK, FOUR)]),
         ("line", "a printed line; under a larger T a set seed is public", [play(COVER, (1, 2, 3), won=set_seed, change=dict(T=8))]),
         ("numbers", "the numbers of the line; a larger f admits three cheaters, who hold the key", [play(FANO, (1, 2, 3), won=stolen(), change=dict(f=3))]),
         ("numbers", "the numbers of the line; the chain or the level of another line raises the lack above 2^-65", [play(STOCK, (1, 3), won=lacks, change=dict(chain=13)), play(AFFINE, (1, 3), won=lacks, change=dict(level=152))]),
         ("lists", "printed blocks; others give the key", [play(FOUR, (1, 3), won=stolen(), change=dict(list=((3, 4, 5), (1, 2, 5), (1, 2, 4)))), play(FANO, (1, 2), won=stolen(), change=dict(list=((2, 3, 4, 7), (1, 5, 6, 7))))]),
         ("lists", "the printed covering; one set gives the key", [play(COVER, (1, 2, 3), won=stolen(), change=dict(list=(246,)))]),
         ("lists", "printed numbers of a ramp; pieces of zero give the key", [play(RAMP5, (), won=stolen(), change=dict(list=(2, "0", "4.134", RAMP[5, 3][3])))]),
         ("permutations", "formed permutations; a constant map, which is none, leaves the key at zero", [play(COVER, (), won=stolen(), change=dict(maps=(0,) * 10))]),
         ("distinct", "distinct keys, with the number named by the request; one machine holds two places", [two_places]),
         ("own KEM key", "the own KEM key; another one gives the key", [middle]),
         ("form", "the form from the kind; open images on a covering give the key", [play(COVER, (1, 2, 3), won=stolen(each_image, "open"), ask=dict(form="open"))]),
         ("form", "the form from the kind; masked sums on a plane let a false image pass", [play(FANO, (3,), at("four", false_image), Scene.spoiled, ask=dict(form="masked"))]),
         ("carrier", "one carrier; two builds on four sets give the key", [play(FOUR, (4, 5), won=stolen(), builds={2: 1})]),
         ("index of a seed", "an index for each seed; the key", [play(STOCK, (4, 5), won=stolen(same_dealer))]),
         ("index of Encaps", "an index for each encapsulation; the key", [play(STOCK, (4, 5), won=stolen(same_coins))]),
         ("kind of a draw", "a kind for each draw; the coin shows a seed, and the key", [play(STOCK, (4, 5), won=stolen(lambda z, t: t.learn(t.masks[:1], [np.frombuffer(z.wire["three"][0][0][:32], np.uint8)])))]),
         ("own cm, cm in parcels", "the own cm, with cm in pad and tag; the matrix is fixed before the run", [fixed_toss]),
         ("tag, root in V4", "the tag, with the root in (V4); the coordinator alone splits a seed", [play(FOUR, (), at("two", flip_box, True), lambda z: z.split(2, 3))]),
         ("coins", "coins open their digests; the last one sets 12 bits of rho", [play(STOCK, (1,), at("three", last_coin), lambda z: z.good[0].rho[:2] < b"\0\x10")]),
         ("V4", "(V4); forged parcels give the key on a plane", [forged_parcels]),
         ("root in V4", "the root in (V4); two seeds for one set", [play(FOUR, (1,), two_seeds((1, 2, 3), 3), lambda z: z.split(2, 3)), fifth]),
         ("root in V4", "the same; the points of a shared value lie on no polynomial", [play(r, (1,), two_seeds((1, 2, 3), 3), off_curve) for r in (FOUR, RAMP5)]),
         ("root in V4", "the same; one group of a ramp has two noises", [play(RAMP5, (1,), two_seeds((1, 2, 3), 3), two_noises)]),
         ("ends in V4, directed key in V4", "a direction in (V4); the same, with reflected tags", [REFLECTED]),
         ("V4, sid in roots, salt", "(V4), with sid in roots and the salt; one piece under two matrices gives the key", [two_matrices]),
         ("salt", "the salt in pieces; a dealer sets three values of a piece", [GRIND]),
         ("name in root, name in piece", "names in root and piece; on seeds of 12 bits, one pass of 4,096 guesses finds all ten seeds and the key", [guessed(1)]),
         ("V5", "(V5); a key with a rest that fails is certified", [unchecked(False)]),
         ("V5", "the same; the check at first use shows its verdict under this key", [unchecked(True)]),
         ("masks", "masks on a covering; the key", [play(COVER, (1, 2, 3), won=stolen(each_sum))]),
         ("pad", "the pad; the last message plants a key", [play(r, (1,), at("four", rush), Scene.planted) for r in (FOUR, COVER, RAMP5)]),
         ("own com, own cov", "(V6); the coordinator alone plants a key", [play(r, (), behind(True, True), Scene.planted) for r in (FOUR, RAMP5)]),
         ("own com", "the own com; one cheater plants a key, and in the bare form the coordinator alone", [play(FOUR, (1,), behind(True), Scene.planted), play(FOUR, (), bare_list(), Scene.planted, BARE), play(RAMP5, (1,), behind(True), Scene.planted)]),
         ("own com", "the own com; the coordinator alone spoils the key", [play(r, (), one_string(), Scene.spoiled) for r in (FOUR, RAMP5)]),
         ("own cov", "the own cov; the coordinator alone spoils the key", [play(FOUR, (), at("four", moved), Scene.spoiled, again=("V5", "images below q"))]),
         ("cov in lst", "all cov in lst; the same", [play(FOUR, (), at("four", moved_apart, True), Scene.spoiled, tries=12, again=("V5", "images below q", "base V9")),
                                                       play(FANO, (), at("four", images_apart, True), Scene.spoiled, tries=60, again=("V5", "images below q", "base V9"))]),
         ("lengths", "the length of each cov; one more image spoils the key", [play(r, (3,), at("four", more_images), Scene.spoiled) for r in (FANO, STOCK)]),
         ("com", "com in (V7), at other places; a late string sets 8 bits of t", [play(FOUR, (1,), at("five", late_string), lambda z: z.good[0].t[0] % 256 == 0)]),
         ("com", "the same in the bare form; a late opening plants a key", [play(FOUR, (1,), at("five", late_opening), Scene.planted, BARE)]),
         ("com, own sd", "com in (V7), at all places; one cheater plants a key", [play(r, (1,), behind(False), Scene.planted) for r in (FOUR, RAMP5)]),
         ("V8", "(V8); a false image spoils the key", [play(r, (3,), at("four", false_image), Scene.spoiled) for r in (STOCK, FANO, AFFINE)] + [play(FANO, (3,), at("four", false_image), Scene.spoiled, BARE)]),
         ("once", "each round once; a second list plants a key", [play(FOUR, (1,), at("five", twice), Scene.planted)]),
         ("once", "each round once; round 2 again sets 12 bits of rho", [play(STOCK, (1,), at("three", coin_again), lambda z: z.good[0].rho[:2] < b"\0\x10")]),
         ("own opening", "the own opening in the bare form; the coordinator alone plants a key", [play(FOUR, (), at("five", own_entry, True), Scene.planted, BARE)]),
         ("never shown", "a failed run is never shown; the key", [play(STOCK, (4, 5), won=stolen(shown))]),
         ("never shown", "the same for a run that stalls, before the key is certified", [stalled]),
         ("write first", "the string is written first; a crash loses a certified key", [play(STOCK, won=after(lambda z, r: r.m.restart()))]),
         ("filed under kid", "a store for each kid; a later run loses a certified key", [second_run(False)]),
         ("filed under the number", "a store for each number; a host of two parties loses one string", [one_host(False)]),
         ("own strings only", "a party drops strings of its own number only; the same", [one_host(True)]),
         ("own description only", "a party drops strings on its own description only; the same, on two descriptions", [two_groups]),
         ("a string stays", "a string stays; a timeout loses a certified key", [play(STOCK, won=after(lambda z, r: Process(z.net, r.m).timeout()))]),
         ("kid from the group", "the kid in use comes from the group, a premise on the channel; a word of the coordinator loses the key in use", [second_run(True)]),
         ("own load first", "the own step 19 comes before the erasure; no later run ends", [early_word]),
         ("hand out", "a party hands its certificate on; four parties cannot start, and no later run ends", [one_certificate]),
         ("runs are wiped", "runs are wiped at the erasure; a run in flight certifies a second key", [in_flight]),
         ("dropped strings are wiped", "a dropped string is wiped; under a false name of kid a verifier takes the other key, with a forgery", [dropped]),
         ("name of the store", "kid and number equal the name of the store; another key or party loads", [swapped_files, swapped_numbers]),
         ("V9 at a start", "(V9) at a start; three parties load a key that two refused", [refused_key(False)]),
         ("V10", "(V10); a torn store loads with a second noise, or another share", [fault(RAMP5, torn, noise_anew), fault(STOCK, torn, other_share)]),
         ("did at a start", "did at a start; a string loads under another row", [fault(STOCK, other_row, other_share)]),
         ("refused start", "a refused step 19 changes nothing; three running processes use a key that two refused", [refused_key(True)]),
         ("refused start", "the same; a running process uses a torn store, with a second noise or another share", [goes_on(RAMP5, noise_anew), goes_on(STOCK, other_share)]),
         ("kept tag", "the tag on kept values; a changed rest is used", [fault(STOCK, bent, wrong)]),
         ("kind in the tag", "its kind; a piece is used as a rest", [fault(STOCK, swap(("piece", (1, 2, 3)), ("rest", (1, 2, 3))), wrong)]),
         ("set in the tag", "its set; the rest of another set is used", [fault(STOCK, swap(("rest", (1, 2, 4)), ("rest", (1, 2, 3))), wrong)]),
         ("kid formed", "a verifier forms kid; it takes a key of the coordinator", [taken("told")]),
         ("count", "N signatures; under a false name of kid the same, on two", [taken("short")]),
         ("key of the place", "the key of each place; the same, on five by two cheaters", [taken("own")]),
         ("did at a verifier", "did at a verifier; the same, where its parties serve another description alone", [lambda net: other_group(net, False)]),
         ("did at a verifier, one description", "did at a verifier, with the refusal of a second description; the same, where they serve both", [other_group]),
         ("refused record", "a refusal at a verifier changes nothing; it takes a forgery under the key of a refused record", [taken("after")]))
IDLE = (("one description", "the refusal of a second description alone", [second, other_group, both_lists]),
        ("permutations", "formed permutations, against one permutation for all coefficients", [play(COVER, (1, 2, 3), won=stolen(), change=dict(maps=x)) for x in (tuple(range(10)), tuple((3 * x + 1) % 10 for x in range(10)))]),
        ("own parcel", "the refusal of a parcel from the own place", [play(STOCK, (4, 5), at("two", own_parcel, True))]),
        ("own cm", "the own cm alone", [fixed_toss]), ("cm in parcels", "cm in pad and tag alone", [fixed_toss]),
        ("tag", "the tag alone", [play(FOUR, (), at("two", flip_box, True)), forged_parcels]),
        ("own coin", "the own coin", [play(FOUR, (), at("three", own_changed, True))]),
        ("ends in V4", "the ends in (V4) alone", [REFLECTED]), ("directed key in V4", "the directed key in (V4) alone", [REFLECTED, forged_parcels]),
        ("sid in roots", "sid in roots alone", [two_matrices, GRIND]), ("sid in roots, salt", "sid in roots and the salt, for one piece under two matrices only, which (V4) stops", [two_matrices]),
        ("name in root", "the name in root alone, in one pass", [guessed(1)]), ("name in piece", "the name in piece alone, in one pass", [guessed(1)]),
        ("masks", "masks on four sets", [play(FOUR, (4, 5), won=stolen(each_sum))]),
        ("pad", "the pad on open images", [play(r, (3,), at("four", rush), Scene.planted) for r in (STOCK, FANO)]),
        ("own sd", "the own sd alone", [play(FOUR, (), at("five", own_string, True))]),
        ("images below q", "images below q", [play(r, (1,), at("four", above_q), Scene.spoiled) for r in (FOUR, STOCK)]),
        ("place in commit", "the place in com", [play(FOUR, (1,), both(at("four", copied), at("five", copied)), stolen())]),
        ("refusal ends", "the end of a run at a refusal", [play(FOUR, (1,), at("five", after_refusal), Scene.planted)]),
        ("V1 at a reader", "(V1) at a start or a verifier", [taken("row"), fault(STOCK, lambda z, store: store.update(description=z.d | dict(level=50)), lambda *a: True)]),
        ("did at a verifier", "did at a verifier alone, where its parties serve both descriptions", [other_group]), ("t below q", "t below q at a verifier", [taken("q")] * 2),
        ("place in the signature", "the place in the signed string", [taken("own")]))
HONEST = [honest(r) for r in (RAMP5, ("ramp", 7, 10, 4), ("ramp", 7, 10, 7), STOCK, FOUR, FANO, AFFINE, COVER, ("covering", 9, 13, 9))] + [
    honest(FOUR, BARE), honest(FANO, BARE), tidied, play(RAMP5, won=lambda z: not (z.spoiled() or off_curve(z) or two_noises(z))),
    play(COVER, (1, 2, 3), won=lambda z: not set_seed(z, False))] + [play(r, (1, 3), won=lambda z: not lacks(z)) for r in (STOCK, AFFINE)]
STANDING = (("as limit 2 states, one cheater spoils a key on four sets, a covering and a ramp", [play(r, (1,), at("four", false_image), Scene.spoiled) for r in (FOUR, COVER, RAMP5)]),
            ("as Table A states, a forged parcel passes (V2), and (V4) ends the run", [empty_box]),
            ("seeds of 12 bits fall to ten passes, one for each name", [guessed(10)]))


def unknowns():
    """On the covering at 7 of 10: the most coefficients in the pieces of one honest carrier that three cheaters lack."""
    r = Run(World(), None, True)
    r.read(describe(COVER, []), False)
    kept = {u: r.kept(u) for u, _ in r.pieces()}
    return max(np.count_nonzero(sum(kept[u] for u, c in r.pieces() if c == i and not set(u) & set(C))) for C in combinations(r.all, 3) for i in r.all if i not in C)


def one_carrier():
    """On each ramp row with several hidden pieces, the variance of those that one honest party carries, in the mean over parties and before any estimate, over that of a hard key."""
    return [comb(n - f, n - a + 1) * Fraction(RAMP[n, a][1]) / (n - f) for kind, _, n, f, a, *_ in PRINTED if kind == "ramp" and a > f + 1]


def stops(rules):
    """For each play of an idle row, all refusals once its rules are dropped."""
    nets = [(World(i, rules.split(", ")), p) for x in IDLE if x[0] == rules for i, p in enumerate(x[2])]
    return [p(n) or [why for _, _, why in n.refused] for n, p in nets]


def second_noise():
    """The variance that the hidden sum keeps on each ramp row, over that of a hard key, in the normal model of Lemma 2: as printed, and a bound once one group has a second noise.
    A new estimate with the 0/1 row a lowers it by (1' S a)^2 / (w + a' S a) for the covariance S of the pieces, and a' S a is at most w and v |a|. Whole matrices test the bound up to ten parties."""
    for kind, _, n, f, a, *_ in PRINTED:
        if kind == "ramp":
            (s, v, w, _), g = RAMP[n, a], n - a + 1
            for v, w, rho in zip(steps(v), steps(w), RHO):
                pieces, r = comb(n - f, g), Fraction(comb(g, s), comb(n - f, s))
                kept = 1 / (Fraction(1, pieces * v) + r * comb(g, s) / w)
                after = kept - (kept * r)**2 / (w + min(w, v * pieces * r))
                if n <= 10:
                    m = np.array([[set(x) <= set(u) for u in combinations(range(n - f), g)] for x in combinations(range(n - f), s)], float)
                    whole = lambda m: np.linalg.inv(np.eye(pieces) / v + m.T @ m / w).sum()
                    assert abs(whole(m) / kept - 1) < 1e-9 and whole(np.r_[m, m[:1]]) <= after
                yield kept / rho, after / rho


if __name__ == "__main__":
    controls(check, TABLE, IDLE, HONEST, World)
    for text, plays in STANDING:
        won = sum(bool(p(World(i))) for i, p in enumerate(plays))
        check("under all rules, %s: %d of %d" % (text, won, len(plays)), won == len(plays))
    check("(V5) refuses one permutation for all coefficients, at all seven honest parties in four runs of four, and (V4) refuses the second run on one piece", (stops("permutations"), stops("sid in roots, salt")) == ([["V5"] * 28] * 2, [["V4"]]))
    one, two = zip(*second_noise())
    check("with one noise for each group the ramp rows keep %.5f or more of the variance of a hard key, and with a second noise for one group %.4f or less" % (floor(min(one) * 10**5) / 10**5, ceil(max(two) * 10**4) / 10**4), min(one) > 1 > max(two))
    check("with no masks on the covering at 7 of 10, one honest image has at most %d unknowns in 1,536 equations" % unknowns(), unknowns() < N2)
    check("with no masks on the %d ramp rows with several hidden pieces, an honest opening holds a hidden part with %.2f or less of the variance of a hard key, in the mean over parties" % (len(one_carrier()), ceil(max(one_carrier()) * 100) / 100), max(one_carrier()) < 1)
    sys.exit(1 if bad else 0)
