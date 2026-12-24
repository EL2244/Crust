"""Majority Gyre: identity keys that outlive their shares, late newcomers and late holders (specs/gyre.md, B.8).

Run: python3 second-committees-gyre-kept.py
Real, at the sizes of ML-DSA-65: the key, shares of degree f, gifts under streams, the newcomer's tests and decoding,
and the proof that erases (B.6). For a late newcomer also the masks, windows and public test of A.7 and robust openings
with their count of tags. For late holders also hellos, list, objections, dealt points and one echo (B.2).
Ideal: signatures, tags and the KEM answer only to the holder of a key, and approvals pass. For a late newcomer a box
stands for a batch up to the challenge: it deals the values of A.5 and keys for tags, and opens w1. It also deals the
vectors of a move. For late holders xi is the sum of the dealt values, points and tags read the secret of the
encapsulation with no key between, there are no products, and the challenge is a hash of the list.
The rule: a master seed goes in the step that erases its share (B.1). A control keeps this rule, or
leaves the adversary short of one key or of its objection.
The adversary is the coordinator. It holds f hosts of each record from the start, and it reads the disks of further
old hosts after they have erased. Its moves read the messages and what these hosts hold.
"""
import hashlib
import itertools

import numpy as np

from _mldsa65 import *

Y0, V0, V_LO, V_HI, W = 523776, 261880, -261683, 261682, 4


def H(*parts):
    h = hashlib.shake_256()
    for p in parts:
        p = p if isinstance(p, bytes) else p.tobytes() if isinstance(p, np.ndarray) else repr(p).encode()
        h.update(len(p).to_bytes(4, "little") + p)
    return h.digest(32)


OWNER, SECRET = {}, {}  # read by holds() and decaps() alone
sign = lambda master, *text: H("sign", master, *text)
holds = lambda vk, sig, *text: sig == sign(OWNER[vk], *text)
decaps = lambda link, ct: SECRET.get((H("ek", link), ct), H("refuse", link, ct))
stream = lambda *x: np.random.default_rng(list(H("give", *x))).integers(0, Q, (L, N))


def encaps(ek, coins):
    SECRET[ek, H("ct", ek, coins)] = H("secret", ek, coins)
    return H("ct", ek, coins), H("secret", ek, coins)


def deal(value, f, n, rng):
    co = [value % Q] + [rng.integers(0, Q, value.shape) for _ in range(f)]
    return {i: sum(pow(i, d, Q) * co[d] % Q for d in range(f + 1)) % Q for i in range(1, n + 1)}


def accepts(pub, psi, psi2, w1, c):
    """Step 3 of A.7."""
    v, ct0 = (psi2 + w1) // 16 - V0, centre(mul(c, pub.t0))
    hints = ((v + 9 + ct0 > GAMMA2) | (v - 8 + ct0 <= -GAMMA2)).sum()
    return bool(8 * BETA <= psi.min() and psi.max() < Q - 8 * BETA and V_LO <= v.min() and v.max() <= V_HI and hints <= OMEGA)


class Public:
    def __init__(s, key):
        s.A, s.t, s.t0, s.t1, s.pk = key.A, key.t, key.t0, key.t1, key.pk


class Host:
    """One honest party at one point of one record."""

    def __init__(s, point, f, rng, keeps_master):
        s.point, s.f, s.keeps_master = point, f, keeps_master
        s.master, s.link, s.held = rng.bytes(32), rng.bytes(32), None
        s.entry = (H("vk", s.master), H("ek", s.link))
        OWNER[s.entry[0]] = s.master

    def give(s, task, sid, view, v):
        parcels = []
        for j, (_, ek) in enumerate(task["new"], 1):
            ct, k = encaps(ek, H("coins", s.link, ek))
            gift = s.held[2] + sum(pow(j, d + 1, Q) * v[d][s.point] % Q for d in range(s.f))
            parcels.append((ct, (gift + stream(k, ct, sid, view, s.point, j)) % Q))
        digests = [H(*p) for p in parcels]
        return s.point, digests, sign(s.master, "given", task["id"], sid, view, digests), parcels

    def take(s, task, sid, view, gifts):
        """Signers from the old record, and 2f + 1 shares on polynomials of degree f. Gives the acknowledgement."""
        if s.held is not None:
            return None
        got = {}
        for i, digests, sig, (ct, body) in gifts:
            if 1 <= i <= len(task["old"]) and holds(task["old"][i - 1][0], sig, "given", task["id"], sid, view, digests) and digests[s.point - 1] == H(ct, body):
                got[i] = (body - stream(decaps(s.link, ct), ct, sid, view, i, s.point)) % Q
        for base in itertools.combinations(got, s.f + 1):
            ys = [got[i] for i in base]
            if sum((interpolate(base, ys, i) == got[i]).all() for i in got) >= 2 * s.f + 1:
                s.held = (H(sid, view, task["key"]), task["new"], interpolate(base, ys, 0))
                return sign(s.master, "stored", s.held[0], task["new"])
        return None

    def erase(s, task, sid, view, givers, acks):
        name = H(sid, view, task["key"])
        if (s.held[:2] == (task["name"], task["old"]) and len({g[0] for g in givers}) > s.f
                and all(1 <= i <= len(task["old"]) and holds(task["old"][i - 1][0], sig, "given", task["id"], sid, view, d) for i, d, sig in givers)
                and all(holds(vk, a, "stored", name, task["new"]) for (vk, _), a in zip(task["new"], acks, strict=True))):
            s.held = s.link = None
            s.master = s.master if s.keeps_master else None

    def hello(s, task, rng):
        s.spare = rng.bytes(32)
        s.greeting = H("ek", s.spare), sign(s.master, "hello", task["id"], s.point, H("ek", s.spare))
        return s.greeting

    def deal(s, task, t, hellos, objections, rng):
        """Steps 2 and 3 of B.2. An objection moves the parcel of its maker from the link to its spare key."""
        who = task["old"]
        if not (s.held[:2] == (task["name"], who) and t <= len(hellos) <= t + s.f and hellos.get(s.point) == s.greeting
                and all(holds(who[l - 1][0], sig, "hello", task["id"], l, ek) for l, (ek, sig) in hellos.items())
                and all(holds(who[l - 1][0], sig, "objection", who[l - 1][1], who[i - 1][0]) for (l, i), sig in objections.items())):
            return None
        s.sid, s.need = H(task["id"], [(l, e[0]) for l, e in hellos.items()], list(objections)), t
        points, s.out, parcels = deal(rng.integers(0, Q, (L, N)), s.f, len(who), rng), {}, {}
        for l in hellos:
            spare = (l, s.point) in objections
            ct, s.out[l] = encaps(hellos[l][0], rng.bytes(32)) if spare else encaps(who[l - 1][1], H("coins", s.link, who[l - 1][1]))
            parcels[l] = ct, (points[l] + stream(s.out[l], ct, s.sid, s.point, l)) % Q
        return parcels

    def echo(s, parcels):
        got = {i: read(s.link, s.sid, i, s.point, p) for i, p in parcels.items()}
        s.xi = sum(point for point, _ in got.values()) % Q
        return {i: H("echo", k, s.sid, s.point) for i, (_, k) in got.items()}

    def release(s, tags):
        """Its share of psi, after T valid tags."""
        if sum(tag == H("echo", s.out[l], s.sid, l) for l, tag in tags.items()) >= s.need:
            return (s.xi + 8 * mul(sample_in_ball(s.sid), s.held[2])) % Q
        return None

    def show(s, pub, view, points, keys, cs):
        """Step 2 of A.7 for a set of attempts: one vector of shares, with a tag for each other member."""
        s.view, s.points, s.keys, s.cs = view, points, keys, cs
        s.own = shares(pub, s.held[2], points, cs)
        return s.own, {l: H("tag", k, view, s.own) for (i, l), k in keys.items() if i == s.point}

    def finish(s, pub, vectors, tags, w1):
        """The robust opening, step 3 and step 4: the share of m for the first accepted attempt."""
        if len(vectors) != s.f or s.point in vectors:
            return None
        xs, ys = list(vectors) + [s.point], list(vectors.values()) + [s.own]
        if 1 + sum(tag == H("tag", s.keys[i, s.point], s.view, interpolate(xs, ys, i)) for i, tag in tags.items()) < 2 * s.f + 1:
            return None
        opened = interpolate(xs, ys, 0)
        for a in range(W):
            if accepts(pub, opened[a, :L], opened[a, L:], w1[a], s.cs[a]):
                return a, s.points[a]["m"]
        return None


def read(seed, sid, i, l, parcel):
    k = decaps(seed, parcel[0])
    return (parcel[1] - stream(k, parcel[0], sid, i, l)) % Q, k


def shares(pub, s1, points, cs):
    rest = pub.t - apply(pub.A, s1)
    return np.stack([np.concatenate([p["xi"] + 8 * mul(c, s1), p["x"] - 16 * mul(c, rest)]) % Q for p, c in zip(points, cs)])


# The adversary's moves. keys maps points of the old record to the master seeds that it holds.
def shift(f, n, h, task, sid, view, log, keys, rng):
    """Adds a polynomial that vanishes at f untouched givers to f + 1 recorded parcels, and signs them again."""
    order = sorted(range(1, n + 1), key=lambda i: i not in keys)
    rest, delta = order[f + 1:2 * f + 1], rng.integers(0, Q, (L, N))

    def changed(i):
        _, digests, sig, parcels = log[i]
        ct, body = parcels[h - 1]
        body = (body + interpolate([0] + rest, [delta] + [0 * delta] * f, i)) % Q
        digests = digests[:h - 1] + [H(ct, body)] + digests[h:]
        return i, digests, sign(keys[i], "given", task["id"], sid, view, digests) if i in keys else sig, (ct, body)
    same = lambda i: log[i][:3] + (log[i][3][h - 1],)
    yield [changed(i) for i in order[:f + 1]] + [same(i) for i in rest]
    yield [changed(i) if i in keys else same(i) for i in order[:2 * f + 1]]
    yield [changed(i) if i in keys else same(i) for i in order]


def plant(f, n, h, task, sid, view, log, keys, rng):
    """Gifts of the share zero, under its own encapsulations."""
    order = sorted(range(1, n + 1), key=lambda i: i not in keys)

    def made(i):
        ct, k = encaps(task["new"][h - 1][1], rng.bytes(32))
        body = stream(k, ct, sid, view, i, h)
        digests = log[i][1][:h - 1] + [H(ct, body)] + log[i][1][h:]
        return i, digests, sign(keys[i], "given", task["id"], sid, view, digests) if i in keys else log[i][2], (ct, body)
    same = lambda i: log[i][:3] + (log[i][3][h - 1],)
    yield [made(i) for i in order[:2 * f + 1]]
    yield [made(i) if i in keys else same(i) for i in order[:2 * f + 1]]
    yield [same(i) for i in order]


def wraps(pub, psi, psi2, w1, c, m):
    """Which coefficients of psi near 0 or q wrapped: the one guess under which A z - c t meets psi'."""
    edge = list(zip(*np.nonzero((psi < 8 * BETA) | (psi >= Q - 8 * BETA))))
    right = 2 * GAMMA2 * w1 + (psi2 + w1) // 16 - V0 + mul(c, pub.t)
    for guess in itertools.product((0, 1), repeat=len(edge)):
        lifted = psi.copy()
        for g, e in zip(guess, edge):
            lifted[e] += g * (Q if psi[e] < Q // 2 else -Q)
        if (np.abs(centre(apply(pub.A, lifted // 8 - Y0 - m) - right)) <= 9).mean() > 0.99:
            return dict(zip(edge, guess))
    return None


def history(f, n, keeps_master, late, rng):
    """A move with newcomer n silent, a move to a record without it, and the proof to all but some late holders."""
    key = Key(rng)
    old, first, second = ([Host(i, f, rng, keeps_master) for i in range(1, n + 1)] for _ in range(3))
    record = lambda hosts: tuple(p.entry for p in hosts)
    for p, share in zip(old, deal(key.s1, f, n, rng).values()):
        p.held = (b"born", record(old), share)

    def move_to(new):
        task = dict(old=record(old), new=record(new), name=b"born", key=H(key.rho, key.t))
        task["id"] = H(*task.values())
        sid, view = rng.bytes(32), rng.bytes(32)
        v = [deal(rng.integers(0, Q, (L, N)), f, n, rng) for _ in range(f)]
        log = {p.point: p.give(task, sid, view, v) for p in old}
        return task, sid, view, log, lambda p: p.take(task, sid, view, [g[:3] + (g[3][p.point - 1],) for g in log.values()])

    task, sid, view, log, deliver = move_to(first)
    for p in first[:-1]:
        deliver(p)
    task2, sid2, view2, log2, deliver = move_to(second)
    acks = [deliver(p) for p in second]
    for p in old[f + late:]:
        p.erase(task2, sid2, view2, [log2[i][:3] for i in range(1, f + 2)], acks)
        assert p.held is None and p.link is None
    return key, old, first, task, sid, view, log


def holders(f, t, n, late, keeps_master, objects, seed):
    """Host n falls after it has erased. Gives how far the batch came, and whether the key was found."""
    rng = np.random.default_rng(seed)
    key, old, _, task, *_ = history(f, n, keeps_master, late, rng)
    task = dict(old=task["old"], name=b"born", id=H("sign", task["old"], b"born"))
    who, honest, spare = task["old"], old[f:f + late], rng.bytes(32)
    master = old[-1].master or rng.bytes(32)  # what the disk of host n shows, or a guess
    hellos = {p.point: p.hello(task, rng) for p in old[:f + late]}
    greets = {n: (H("ek", spare), sign(master, "hello", task["id"], n, H("ek", spare)))}
    objections = {(n, p.point): sign(master, "objection", who[-1][1], who[p.point - 1][0]) for p in honest if objects}
    for listed, among in ((hellos | greets, objections), (hellos, {})):
        dealt = {p.point: p.deal(task, t, listed, among, rng) for p in honest}
        if all(dealt.values()):
            break
    else:
        return "no list", False
    sid = H(task["id"], [(l, e[0]) for l, e in listed.items()], list(among))
    seeds = {p.point: p.link for p in old[:f]} | ({n: spare} if n in listed else {})
    got = {(i, l): read(seeds[l], sid, i, l, dealt[i][l]) for i in dealt for l in seeds}
    for i in seeds:  # the members that it plays deal zero
        made = {p.point: encaps(who[p.point - 1][1], rng.bytes(32)) for p in honest}
        dealt[i] = {l: (ct, stream(k, ct, sid, i, l)) for l, (ct, k) in made.items()}
    tags = {p.point: p.echo({i: dealt[i][p.point] for i in dealt}) for p in honest}
    tags |= {l: {p.point: H("echo", got[p.point, l][1], sid, l) for p in honest} for l in seeds}
    psi = honest[0].release({l: tags[l][f + 1] for l in tags})
    if psi is None:
        return "no echo", False
    xi = sum(interpolate(list(seeds), [got[p.point, l][0] for l in seeds], f + 1) for p in honest)
    share = divide(psi - xi, 8 * sample_in_ball(sid)) % Q
    s1 = centre(interpolate(range(1, f + 2), [p.held[2] for p in old[:f]] + [share], 0))
    return "psi opened", bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)


def play(f, n, move, falls, keeps_master, batches, seed):
    rng = np.random.default_rng(seed)
    key, old, first, task, sid, view, log = history(f, n, keeps_master, 0, rng)
    pub, bad, h = Public(key), range(1, f + 1), n
    keys = {p.point: p.master for p in old[:f + falls] if p.master}  # the f corrupt hosts, and those that fall now
    for gifts in move(f, n, h, task, sid, view, log, keys, rng):
        first[-1].take(task, sid, view, gifts)
    assert len({p.held[:2] for p in first}) == 1  # all hold one name and record, so all join
    out = dict(true=bool((interpolate(range(n - f, n + 1), [p.held[2] for p in first[-f - 1:]], 0) == key.s1 % Q).all()),
               signed=0, released=0, masks=0, edge=0, wrapped=0, read=0, key=False)

    for b in range(batches):
        message, view, box, w1, cs, cts = b"approved %d" % b, rng.bytes(32), [], [], [], []
        for a in range(W):
            xi, m, u = rng.integers(0, Q, (L, N)), rng.integers(-288, 288, (L, N)), rng.integers(0, 16, (K, N))
            x = (16 * (apply(key.A, xi // 8 - Y0 - m) + rng.integers(-9, 9, (K, N)) + V0) + u) % Q
            w1.append((u - x) % 16)
            ct, c = challenge(message_hash(key.pk, message), w1[a])
            box.append(dict(xi=xi, m=m, x=x)), cs.append(c), cts.append(ct)
        dealt = [{k: deal(v, f, n, rng) for k, v in one.items()} for one in box]
        points = {i: [{k: d[k][i] for k in d} for d in dealt] for i in range(1, n + 1)}
        pair = {(i, l): rng.bytes(32) for i in range(1, n + 1) for l in range(1, n + 1) if i != l}
        sent = {p.point: p.show(pub, view, points[p.point], {e: k for e, k in pair.items() if p.point in e}, cs) for p in first[f:]}

        # The coordinator, with the points, shares and keys of the corrupt members.
        mine = {i: shares(pub, first[i - 1].held[2], points[i], cs) for i in bad}
        true = interpolate(list(bad) + [f + 1], list(mine.values()) + [sent[f + 1][0]], 0)
        replies = {}
        for l in range(f + 1, n + 1):
            base = [i for i in range(f + 1, n) if i != l][:f]
            xs, ys = base + [l], [sent[i][0] for i in base + [l]]
            tags = {i: sent[i][1][l] for i in base} | {i: H("tag", pair[i, l], view, interpolate(xs, ys, i)) for i in bad}
            replies[l] = first[l - 1].finish(pub, {i: sent[i][0] for i in base}, tags, w1)
        mask = lambda l: centre(interpolate(list(bad) + [l], [points[i][replies[l][0]]["m"] for i in bad] + [replies[l][1]], 0))
        if replies[f + 1]:
            a = replies[f + 1][0]
            sig = finish(pub.A, pub.t1, w1[a], cts[a], cs[a], true[a, :L] // 8 - Y0 - mask(f + 1))
            out["signed"] += bool(sig and verify(pub.pk, message, sig))
        if b == 0:  # reads the share of psi from h as its point of xi
            xi = interpolate(list(bad) + [h], [points[i][0]["xi"] for i in bad] + [sent[h][0][0, :L]], 0)
            s1 = divide(true[0, :L] - xi, 8 * cs[0])
            out["key"] = bool((s1 == key.s1).all()) and forges(pub.pk, s1, rng)
        if replies[h]:
            a, m = replies[h][0], mask(h)
            seen = (pub, true[a, :L], true[a, L:], w1[a], cs[a])
            out["released"] += 1
            # The judge: the test on true values rejects this attempt, and m is its mask.
            cs1, xi = zmul(cs[a], key.s1), box[a]["xi"]
            psi, psi2 = (xi + 8 * cs1) % Q, (box[a]["x"] - 16 * zmul(cs[a], key.s2)) % Q
            if not accepts(pub, psi, psi2, w1[a], cs[a]) and (m == box[a]["m"]).all():
                edge = list(zip(*np.nonzero((psi < 8 * BETA) | (psi >= Q - 8 * BETA))))
                truth, told = {e: int(not 0 <= xi[e] + 8 * cs1[e] < Q) for e in edge}, wraps(*seen, m) or {}
                out["masks"] += 1
                out["edge"] += len(edge)
                out["wrapped"] += sum(truth.values())
                out["read"] += sum(told.get(e) == g for e, g in truth.items())
    return out


for f, n, batches in ((1, 4, 200), (2, 7, 60)):
    print(f"f = {f}, T = {2 * f + 1}, N = {n}; f + 1 keys shift the share; {batches} batches, one set of {W} attempts in each")
    for kind, text, falls, keeps in (("event", "master seeds kept, f + 1 keys", 1, True),
                                     ("control", "master seeds erased, all old hosts fall", n - f, False),
                                     ("control", "master seeds kept, f keys", 0, True)):
        o = play(f, n, shift, falls, keeps, batches, 1)
        report(kind, f"{text}: stored share {'true' if o['true'] else 'shifted'}; signatures of the others {o['signed']}; "
               f"the newcomer released {o['released']} masks, {o['masks']} of rejected attempts", o["masks"], ("shown", "none shown"))
        if kind == "event":
            print(f"          in these, {o['edge']} coefficients of psi near 0 or q, {o['wrapped']} wrapped; told rightly with the "
                  f"mask {o['read']}; the guess that none wrapped is right for {o['edge'] - o['wrapped']}")
    print(f"f = {f}, T = {2 * f + 1}, N = {n}; 2f + 1 keys plant a share; one batch")
    for kind, text, falls, keeps in (("event", "master seeds kept, 2f + 1 keys", f + 1, True),
                                     ("control", "master seeds erased, all old hosts fall", n - f, False),
                                     ("control", "master seeds kept, 2f keys", f, True)):
        runs = [play(f, n, plant, falls, keeps, 1, seed) for seed in range(5)]
        report(kind, f"{text}: stored share true in {sum(o['true'] for o in runs)} of 5; the key, which signs a fresh message, in "
               f"{sum(o['key'] for o in runs)} of 5", (all if kind == "event" else any)(o["key"] for o in runs))
    t = 2 * f + 1
    print(f"f = {f}, T = {t}, N = {n}; one key sits among holders that have not seen the proof; one batch")
    for kind, text, late, keeps, objects in (("event", "master seed kept, T - f - 1 late holders", t - f - 1, True, True),
                                             ("control", "master seed erased", t - f - 1, False, True),
                                             ("control", "master seed erased, T - f late holders", t - f, False, True),
                                             ("control", "master seed kept, no objection", t - f - 1, True, False),
                                             ("control", "master seed kept, no objection, T - f late holders", t - f, True, False)):
        runs = [holders(f, t, n, late, keeps, objects, seed) for seed in range(5)]
        report(kind, f"{text}: {', '.join(sorted({r[0] for r in runs}))}; the key, which signs a fresh message, in "
               f"{sum(r[1] for r in runs)} of 5", (all if kind == "event" else any)(r[1] for r in runs))
