"""Moves that specs/moulin-majority.md and specs/moulin-packed.md give as reasons for their rules.

Run, from code/calc/moulin: python3 majority-rules.py   (under a minute)

Shares lie on the real moduli, with short vectors. Pairwise keys, run keys, streams, pads and tags come from SHAKE256.
The KEM is ideal: the message of an encapsulation gives ciphertext and secret, and the receiver reads it. All parts but
the last run the form without the sealed layer. A batch is cut down to Admit, nonces, Deal of the mask of the key, the
echo dealt, the commit point, End and the key's entry, with shares sent in the clear. A packed batch deals four sources
in its place, and their squares are given to the coordinator. The check is left out but for one play (majority-engine.py runs
it). After the echo dealt, a key generation plays rounds 4 and 5 only, and a resharing step 4. Online rounds, the weights
of a resharing and the tag test start from ideal sharings and have no echo tags, and the tag test runs in the base field.
The adversary holds the coordinator and the cheaters, sees all messages, and has the one event that its line names. A
count is of runs with the gain that the line names, which a judge tests on the true secrets. A control runs the same move
under the rule, without the event, or with the one change that its label names.
"""
import copy
import itertools
import random

from _majority_shamir import *
from _moulin import CELL, SMALL, UNIT, VAR

rng = random.Random(4)
EXT.update({P: (16, 7), q: (32, 5)})  # the fields of a resharing
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
centred = lambda x, m: x % m if x % m < m // 2 else x % m - m
short = lambda n: [rng.randint(-4, 4) for _ in range(n)]
span = lambda n: list(range(1, n + 1))


class Deal:
    """Algorithm 1. A new party of a resharing has the number 128 + i and the point i."""

    def __init__(s, dealers, group, degree, f, count, name):
        s.dealers, s.group, s.degree, s.count, s.name, s.wd = dealers, group, degree, count, name, len(dealers) - f
        s.n = -(-count // s.wd)

    def seeded(s, i):
        ring = s.dealers if i in s.group else s.group
        return [ring[(s.dealers.index(i) + 1 + k) % len(ring)] for k in range(s.degree + 1)]

    def flow(s, keys, label, i, j, me):
        return stream(keys[j if me == i else i], (label, i, j, s.name), s.n, P)

    def poly(s, i, keys, x):
        return at_vec({j % 128: s.flow(keys, "point", i, j, i) for j in s.seeded(i)}, x, P)

    def send(s, i, keys):
        told = [j for j in s.group if j != i and j not in s.seeded(i)] if i in s.dealers else []
        return {j: add(s.poly(i, keys, j % 128), s.flow(keys, "deal", i, j, i), P) for j in told}

    def mix(s, part):
        return [sum(pow(i, h, P) * v[g] for i, v in part.items()) % P for g in range(s.n) for h in range(s.wd)][: s.count]

    def take(s, j, keys, got):
        point = lambda i: s.poly(j, keys, j) if i == j else sub(got[i], s.flow(keys, "deal", i, j, j), P) if i in got else s.flow(keys, "point", i, j, j)
        return s.mix({i: point(i) for i in s.dealers})


class Packed:
    """Algorithm 1 of the packed form, for one dealing of working values. The receiver sums the corrections, in place of the coordinator."""

    def __init__(s, group, f, k):
        s.group, s.wd, s.open = group, len(group) - f, group[: len(group) - f - k]

    def values(s, i, keys):
        loose = [j for j in s.open if j != i] if i in s.open else s.open[1:]
        v = {j: stream(k, ("point", i, j), 1, P)[0] for j, k in keys.items()}
        return v, {j: x for j, x in v.items() if j not in loose}

    def send(s, i, keys):
        v, fixed = s.values(i, keys)
        return {j: (at(fixed, j, P) - x) % P for j, x in v.items() if j not in fixed}

    def take(s, j, keys, got):
        own = {i: (stream(k, ("point", i, j), 1, P)[0] + got.get(i, 0)) % P for i, k in keys.items()}
        return [(pow(j, h, P) * at(s.values(j, keys)[1], j, P) + sum(pow(i, h, P) * x for i, x in own.items())) % P for h in range(s.wd)]


class Host:
    """A machine with its disk, hedge and source. The source gives hashes of a seed and a count."""

    def __init__(s, i, drop=None):
        s.i, s.drop, s.hedge, s.seed, s.count, s.dk = i, drop, rng.randbytes(32), rng.randbytes(32), 0, rng.randbytes(32)
        s.ek, s.T, s.share, s.pair = digest("ek", s.dk), None, None, {}

    def draw(s, purpose):
        s.count += 1
        return drawn(s.hedge if s.drop != "hedge" else b"", purpose if s.drop != "label" else "", s.seed, s.count)


drawn = lambda hedge, purpose, seed, count: digest(hedge, purpose, digest(seed, count))
MESSAGE = {}


def encaps(ek, m):
    MESSAGE[ek, digest("ct", ek, m)] = m
    return digest("ct", ek, m), digest("ss", ek, m)


def decaps(host, ct):
    return digest("ss", host.ek, MESSAGE[host.ek, ct]) if host.dk else b""


def pair_key(i, j, out, back, ct_out, ct_back):
    ctx = (ct_out, ct_back) if i < j else (ct_back, ct_out)
    return xor(digest(out, "pair", i, j, ctx), digest(back, "pair", j, i, ctx))


def committee(t, n, count=8, drop=None, changed={}):
    """Hosts after a key generation: pairwise keys from encapsulations, each host drawing its coins first, and ideal shares.
    Changed holds messages for ciphertexts that the network puts in place of true ones."""
    hosts, key = {i: Host(i, drop) for i in span(n)}, short(count)
    made = {(i, j): encaps(hosts[j].ek, h.draw("coins")) for i, h in hosts.items() for j in hosts if j != i}
    shares, ct = share_vec(key, (t - 1) // 2, span(n), P, rng), {p: ct for p, (ct, _) in made.items()}
    ct |= {(i, j): encaps(hosts[j].ek, m)[0] for (i, j), m in changed.items()}
    for i, h in hosts.items():
        h.T, h.share = t, shares[i]
        h.pair = {j: pair_key(i, j, made[i, j][1], decaps(h, ct[j, i]), made[i, j][0], ct[j, i]) for j in hosts if j != i}
    return hosts, [x % P for x in key], ct


run_keys = lambda pair, rid, group: {j: digest(k, "run", rid) for j, k in pair.items() if j in group}


class Batch:
    """One process in a batch. A step that refuses gives None."""

    def __init__(s, host, drop=None):
        s.host, s.i, s.drop, s.keys, s.mask = host, host.i, drop, None, None

    def task(s, task):
        t, group = task["T"] if s.drop == "T from the share" else s.host.T, task["S"]
        if len(group) < t:
            return None
        s.got, s.f, s.nonce = task, (t - 1) // 2, s.host.draw("nonce")
        s.deal = Packed(group, s.f, task["pack"]) if "pack" in task else Deal(group[: 2 * s.f + 1], group, s.f, s.f, len(s.host.share), "mask")
        return s.nonce

    def nonces(s, listed):
        if listed[s.i] != s.nonce and s.drop != "Own":
            return None
        s.rid = digest(s.got, listed)
        s.keys = run_keys(s.host.pair, s.rid, s.got["S"])
        return s.deal.send(s.i, s.keys)

    def dealt(s, got):
        s.mask = s.deal.take(s.i, s.keys, got)
        return {j: digest(s.host.pair[j], "dealt", s.i, j, s.rid) for j in s.keys}

    def echo(s, tags):
        """Signers test the tags. A helper of a packed batch tests none."""
        if not ("pack" in s.got and s.i > s.host.T or all(tags.get(j) == digest(s.host.pair[j], "dealt", j, s.i, s.rid) for j in s.keys)):
            s.keys = s.mask = None

    def end(s):
        keys, s.keys = s.keys, None
        s.mask = s.mask if keys is None else None
        return keys

    def commit(s):
        if s.keys is None:
            return None
        s.keys = None
        return {j: digest(s.host.pair[j], "committed", s.i, j, s.rid) for j in s.got["S"] if j != s.i}

    def enter(s, tags):
        good = sum(tags.get(j) == digest(k, "committed", j, s.i, s.rid) for j, k in s.host.pair.items() if j in s.got["S"])
        return sub(s.host.share, s.mask, P) if s.mask and good >= len(s.got["S"]) - 1 - (s.drop == "all tags") else None


def lead(hosts, task, drop=None, before=None):
    """A batch, with a move before the commit point. It gives the messages, or None if a party refuses the task."""
    ps = {i: Batch(hosts[i], drop) for i in task["S"]}
    nonces = {i: p.task(task) for i, p in ps.items()}
    if not all(nonces.values()):
        return None
    sent = {i: p.nonces(nonces) for i, p in ps.items()}
    to = {j: {i: m[j] for i, m in sent.items() if j in m} for j in ps}
    tags = {j: p.dealt(to[j]) for j, p in ps.items()}
    [p.echo({i: t[j] for i, t in tags.items() if i != j}) for j, p in ps.items()]
    moved = before and before(ps)
    held = {i: p.mask for i, p in ps.items()}
    tags = {i: p.commit() or {} for i, p in ps.items()}
    opened = {} if "pack" in task else {j: p.enter({i: t.get(j) for i, t in tags.items()}) for j, p in ps.items()}
    return dict(ps=ps, nonces=nonces, to=to, opened=opened, moved=moved, deal=ps[task["S"][0]].deal, rid=digest(task, nonces), held=held)


def with_cheaters(hosts, bad, f, i, run, keys):
    """The key from the shares of the cheaters and one more, which the run keys of i give beside its opened share."""
    if not (run and keys and run["opened"][i]):
        return None
    more = add(run["opened"][i], run["deal"].take(i, keys, run["to"][i]), P)
    return at_vec({**{c: hosts[c].share for c in bad}, i: more}, 0, P)


def lower_threshold(how, broken):
    hosts, key, _ = committee(5, 7)
    hosts[6].T = hosts[7].T = 3
    if how == "disk" and broken:
        hosts[1].T = 3
    run = lead(hosts, dict(T=3, S=[1, 6, 7]), "T from the share" if how == "task" and broken else None)
    return with_cheaters(hosts, (6, 7), 2, 1, run, run and {c: digest(hosts[c].pair[1], "run", run["rid"]) for c in (6, 7)}) == key


def quorum(broken):
    """Party 1 gets End, and the others pass without its tag."""
    hosts, key, _ = committee(5, 5)
    run = lead(hosts, dict(T=5, S=span(5)), "all tags" if broken else None, lambda ps: ps[1].end())
    if not run["opened"][2]:
        return False
    mask = {c: run["held"][c] for c in (4, 5)} | {1: run["deal"].take(1, run["moved"], run["to"][1])}
    gap = {c: sub(hosts[c].share, mask[c], P) for c in (4, 5)} | {2: run["opened"][2]}
    return add(at_vec(mask, 0, P), at_vec(gap, 0, P), P) == key


def again(host, task, nonces, drop=None):
    """A new process gets a recorded task, the recorded nonces and End. If it refuses them, it gets its own nonce in the list."""
    p = Batch(host, drop)
    own = p.task(task)
    if p.nonces(nonces) is None:
        p = Batch(host, drop)
        p.nonces({**nonces, host.i: p.task(task)})
    return p.end()


def disclosed(how, broken):
    hosts, key, _ = committee(5, 5)
    task, count = dict(T=5, S=span(5)), hosts[1].count
    run = lead(hosts, task, None, lambda ps: copy.copy(ps[1]) if how == "copy" and broken else ps[1])
    if how == "repeat" and broken:
        hosts[1].count = count
    keys = run["moved"].end() if how == "copy" else again(hosts[1], task, run["nonces"], "Own" if how == "list" and broken else None)
    return with_cheaters(hosts, (4, 5), 2, 1, run, keys) == key


PACKED = dict(T=3, S=span(5), pack=2)  # five parties, f = 1, two slots, three signers


def led(helper):
    """The coordinator alone leads helper 5, or signer 3, on nonces of its own, up to the echo committed. For step 5 of the check it builds
    lists through the three entries that the party sends, and the party tests Own, Fit and the equation."""
    p = Batch(committee(3, 5)[0][5 if helper else 3])
    p.nonces({**{i: rng.randbytes(32) for i in span(5)}, p.i: p.task(PACKED)}), p.dealt({}), p.echo({})
    if not p.mask:
        return False
    sent, coin = p.mask[:3], rng.randrange(1, P)  # three shares stand for those of x, y and Comb
    x, y, comb = ({i: at({0: 1, 129: 2, p.i: a}, i, P) for i in span(5)} for a in sent)
    x2, y2, z = (share(a, 1, span(3), P, rng) for a in (3, 5, coin + 4 * coin**2 + 15))
    equation = sum(coin ** (h + 1) * at(x, e, P) * at(y, e, P) for h, e in enumerate((0, 129))) + at(x2, 0, P) * at(y2, 0, P) - at(z, 0, P)
    passes = all(v[p.i] == a and fits(v, 2, P) for v, a in zip((x, y, comb), sent)) and all(fits(v, 1, P) for v in (x2, y2, z)) and equation % P == 0
    return passes and bool(p.commit())


def helpers(broken):
    """Nobody cheats. The points of helpers 4 and 5 pick the signs of each source among four."""
    hosts, _, _ = committee(3, 5)
    run = lead(hosts, PACKED)
    true = [[at({i: run["held"][i][h] for i in span(5)}, x, P) for x in (0, 129)] for h in range(4)]
    roots = [[min(x, P - x) for x in row] for row in true]  # the roots of the squares that the coordinator has read
    four, five = (run["deal"].take(i, again(hosts[i], PACKED, run["nonces"], "Own" if broken else None), run["to"][i]) for i in (4, 5))
    return all([[a, b] for a in (x, P - x) for b in (y, P - y) if at({0: a, 129: b, 4: four[h]}, 5, P) == five[h]] == [true[h]] for h, (x, y) in enumerate(roots))


def old_pair_keys(broken):
    """After a batch the hosts erase their shares, with or without their pairwise keys. Three of five are read later."""
    hosts, key, _ = committee(5, 5)
    run = lead(hosts, dict(T=5, S=span(5)))
    for h in hosts.values():
        h.share, h.pair = None, h.pair if broken else dict.fromkeys(h.pair, b"")
    got = {i: add(run["opened"][i], run["deal"].take(i, run_keys(hosts[i].pair, run["rid"], span(5)), run["to"][i]), P) for i in span(3)}
    return at_vec(got, 0, P) == key


def known_source(broken, every):
    """All sources are known, or that of party 1 alone, whose incoming ciphertexts the network then changes."""
    mine = {} if every else {(j, 1): rng.randbytes(32) for j in (2, 3)}
    hosts, _, ct = committee(3, 3, drop="hedge" if broken else None, changed=mine)
    m = {(i, j): drawn(b"", "coins", hosts[i].seed, k) for i in (hosts if every else [1]) for k, j in enumerate([j for j in hosts if j != i], 1)} | mine
    ss = {(i, j): encaps(hosts[j].ek, x)[1] for (i, j), x in m.items()}
    return all(pair_key(i, j, ss[i, j], ss[j, i], ct[i, j], ct[j, i]) == hosts[i].pair[j] for i, j in ss if every or i == 1)


def restart(broken):
    """The sources of 1 and 2 start again from their first bytes, which fed the coins between them. Party 3 cheats."""
    hosts, key, ct = committee(3, 3, drop="label" if broken else None)
    hosts[1].count = hosts[2].count = 0
    run = lead(hosts, dict(T=3, S=span(3)))
    ss = {(i, j): encaps(hosts[j].ek, run["nonces"][i])[1] for i, j in ((1, 2), (2, 1))}
    pair = {2: pair_key(1, 2, ss[1, 2], ss[2, 1], ct[1, 2], ct[2, 1]), 3: hosts[3].pair[1]}
    return with_cheaters(hosts, (3,), 1, 1, run, run_keys(pair, run["rid"], span(3))) == key


class KeyRun:
    """One process in a key run, up to the echo dealt. Lasting holds the pairwise keys that it has already."""

    def __init__(s, host, number, others, lasting={}):
        s.host, s.i, s.lasting, s.r = host, number, lasting, 1
        s.nonce = host.draw("nonce")
        s.out = {j: encaps(ek, host.draw("coins")) for j, ek in others.items()}

    def reply(s, rid, cts):
        """The reply to round 1. It gives the tags of the echo dealt."""
        if s.r != 1:
            return None
        s.r, s.rid = 3, rid
        s.pair = {**s.lasting, **{j: pair_key(s.i, j, s.out[j][1], decaps(s.host, ct), s.out[j][0], ct) for j, ct in cts.items()}}
        s.keys = run_keys(s.pair, rid, s.pair)
        return {j: digest(k, "dealt", s.i, j, rid) for j, k in s.pair.items()}

    def auth(s, tags):
        return s.r == 3 and all(tags.get(j) == digest(k, "dealt", j, s.i, s.rid) for j, k in s.pair.items())


def pad(i, keys, group, label, n):
    return total((scale(1 if i < j else -1, stream(keys[j], label, n, P), P) for j in group if j != i), P)


def public(key):
    """A matrix (A, I) with 12 rows on 22 coefficients, near the ratio of ML-DSA-65, and t."""
    a = [[rng.randrange(q) for _ in range(10)] + [int(r == c) for c in range(12)] for r in range(12)]
    return a, [sum(x * centred(k, P) for x, k in zip(row, key)) % q for row in a]


def step_four(old, ps, deal, rid):
    """The sum of the messages of the old parties in step 4 of Algorithm 14."""
    padded = {i: {j: digest(k, "pad", rid) for j, k in old[i].pair.items()} for i in old}
    term = lambda i: sub(scale(weight(span(3), i, 0, P), old[i].share, P), deal.mix({i: deal.poly(i, ps[i].keys, 0)}), P)
    return total((add(term(i), pad(i, padded[i], old, "d", 22), P) for i in old), P)


def without_dealer_three(d, a, t):
    """The key from t and from key less the part of dealer 3, whose value drops out of 3 d_0 - d_1 in each dealing."""
    pairs = [[3 * (c == k) - (c == k + 1) for c in range(22)] for k in range(0, 22, 2)]
    s = solve(pairs + a[:11], [centred(3 * d[k] - d[k + 1], P) for k in range(0, 22, 2)] + t[:11], q)
    return s and [centred(x, q) % P for x in s]


def old_kem_keys(broken):
    """An honest resharing, 3 of 3 to 3 of 3, on new keys. Both committees erase shares and pairwise keys. The ML-KEM keys of two new hosts leak, and the
    disks of two old hosts, which have kept these keys or erased them."""
    old, key, _ = committee(3, 3, 22)
    new = {128 + j: Host(j) for j in span(3)}
    ps = {i: KeyRun(h, i, {j: x.ek for j, x in new.items()}, h.pair) for i, h in old.items()}
    ps |= {j: KeyRun(h, j, {i: x.ek for i, x in {**old, **new}.items() if i != j}) for j, h in new.items()}
    rid, deal, ct = digest([p.nonce for p in ps.values()]), Deal(span(3), list(new), 1, 1, 22, "mask"), lambda i, j: ps[i].out[j][0]
    [p.reply(rid, {j: ct(j, i) for j in p.out}) for i, p in ps.items()]
    d = step_four(old, ps, deal, rid)
    for h in old.values():
        h.share, h.pair, h.dk = None, {}, h.dk if broken else None
    for i in (1, 2):
        keys = run_keys({j: pair_key(i, j, decaps(new[j], ct(i, j)), decaps(old[i], ct(j, i)), ct(i, j), ct(j, i)) for j in (130, 131)}, rid, new)
        sent = deal.send(i, ps[i].keys)  # the recorded messages of round 2
        points = {j - 128: sub(sent[j], deal.flow(keys, "deal", i, j, i), P) if j in sent else deal.flow(keys, "point", i, j, i) for j in keys}
        d = add(d, deal.mix({i: at_vec(points, 0, P)}), P)
    return without_dealer_three(d, *public(key)) == key


def resharing_repeat(broken):
    """3 of 3 to 3 of 3. Old party 1 cheats. Coins of old party 2 toward line 3 reach a cheater in a first target, and an honest party in a second one."""
    old, key, _ = committee(3, 3, 22)
    (first, new), count = ({128 + j: Host(j) for j in span(3)} for _ in range(2)), old[2].count
    ct = KeyRun(old[2], 2, {j: h.ek for j, h in first.items()}, old[2].pair).out[131][0]
    m = MESSAGE[first[131].ek, ct]  # the cheater at line 3 of the first target reads it
    old[2].count = count if broken else old[2].count
    ps = {i: KeyRun(h, i, {j: x.ek for j, x in new.items()}, h.pair) for i, h in old.items()}
    ps |= {j: KeyRun(h, j, {i: x.ek for i, x in {**old, **new}.items() if i != j}) for j, h in new.items()}
    rid, (own, back) = digest([p.nonce for p in ps.values()]), encaps(old[2].ek, rng.randbytes(32))
    tags = {i: p.reply(rid, {j: own if (j, i) == (131, 2) else ps[j].out[i][0] for j in p.out}) for i, p in ps.items()}
    known = pair_key(2, 131, encaps(new[131].ek, m)[1], back, ps[2].out[131][0], own)
    tags[131][2] = digest(known, "dealt", 131, 2, rid)
    if not all(ps[i].auth({j: x[i] for j, x in tags.items() if j != i}) for i in old):
        return False
    deal = Deal(span(3), list(new), 1, 1, 22, "mask")
    part = lambda i, keys: deal.mix({i: deal.poly(i, keys, 0)})
    d = total((step_four(old, ps, deal, rid), part(1, ps[1].keys), part(2, run_keys({129: ps[129].pair[2], 131: known}, rid, new))), P)  # line 1 of the second target cheats
    s = without_dealer_three(d, *public(key))
    return bool(s) and at_vec({0: s, 1: old[1].share}, 2, P) == old[2].share


class KeyGen(KeyRun):
    """Rounds 4 and 5 of a key generation at 3 of 3, which make the trits."""

    def square(s):
        s.r, s.w = 4, weight(span(3), s.i, 0, P)
        s.a, s.hat = (Deal(span(3), span(3), 1, 1, 16, name).take(s.i, s.keys, {}) for name in ("source", "mask"))
        return add([s.w * (a * a - m) % P for a, m in zip(s.a, s.hat)], pad(s.i, s.keys, span(3), "square", 16), P)

    def cube(s, sums):
        if s.r != 4:
            return None
        s.r = 5
        return add([s.w * a * (m + z) % P for a, m, z in zip(s.a, s.hat, sums)], pad(s.i, s.keys, span(3), "cube", 16), P)


def from_sources(a):
    """The key from the sources of its trits."""
    unity = pow(7, (P - 1) // 3, P)
    z = [x * inv(pow(x, 3 * pow(3, -1, (P - 1) // 3), P), P) % P for x in a]
    j = [centred((x - x * x) * inv(unity - unity * unity, P), P) for x in z]
    return [3 * x + y for x, y in zip(j[::2], j[1::2])]


def keygen_copy(broken, cheater):
    """Copies of party 3, and of party 2 if nobody cheats, get each sum of round 4 plus one. The two answers differ by the share of the source."""
    hosts = {i: Host(i) for i in span(3)}
    ps = {i: KeyGen(h, i, {j: x.ek for j, x in hosts.items() if j != i}) for i, h in hosts.items()}
    rid = digest([p.nonce for p in ps.values()])
    tags = {i: p.reply(rid, {j: ps[j].out[i][0] for j in p.out}) for i, p in ps.items()}
    assert all(p.auth({j: x[i] for j, x in tags.items() if j != i}) for i, p in ps.items())
    sums = total((p.square() for p in ps.values()), P)
    twins = {i: copy.copy(ps[i]) if broken else ps[i] for i in ((3,) if cheater else (2, 3))}
    true, false = {i: p.cube(sums) for i, p in ps.items()}, {i: p.cube(add(sums, [1] * 16, P)) for i, p in twins.items()}
    if not all(false.values()):
        return False
    got = {i: scale(inv(weight(span(3), i, 0, P), P), sub(false[i], true[i], P), P) for i in twins} | ({1: ps[1].a} if cheater else {})
    return from_sources(at_vec(got, 0, P)) == from_sources(at_vec({i: p.a for i, p in ps.items()}, 0, P))


def admitted(v):
    ends = [((v - CELL * j) % P, (v - min(CELL * (j + 1), P) + 1) % P) for j in range(120)]
    return [int(SMALL[0] <= low <= top < SMALL[1]) for top, low in ends]


def rejected(how, signers=5, true_w=False):
    """Rounds 2 to 5 on an attempt that fails the test for the challenge that the parties hold, or for that of the true w. It gives b as listed, or None if Fit fails.
    Cheaters 1 and 2 put their entries on the polynomial through those of 3, 4 and 5. Three values stand for each vector, and a hash of w gives c."""
    s, dot = span(signers), lambda x, y: sum(a * b for a, b in zip(x, y)) % P

    def opened(entries):
        listed = {**entries, **{c: at({i: entries[i] for i in (3, 4, 5)}, c, P) for c in (1, 2)}}
        return listed if fits(listed, 2, P) else None

    def open_long(x, wrong):
        """The second round, with one wrong value at party 3."""
        got = opened({j: (sum(a * j**e for e, a in enumerate(x)) + (rng.randrange(1, P) if wrong and j == 3 else 0)) % P for j in s})
        return got and solve([[j**e for e in range(3)] for j in (3, 4, 5)], [got[j] for j in (3, 4, 5)], P)

    while True:
        x, key, r = [round(rng.gauss(0, VAR**0.5)) << 15 for _ in range(3)], short(3), rng.randrange(P)
        masked, hat = int(min(rng.expovariate(1), 4.65) * UNIT) + r, [rng.randrange(P) for _ in key]
        w0 = [rng.randrange(P) for _ in range(3)]
        gap, w = open_long(sub(key, hat, P), how == "s"), open_long(w0, how == "w")
        if not (gap and w):
            return None
        c, judged = ([2 * a - 1 for a in stream(digest(u), "c", 3, 2)] for u in (w, w0 if true_w else w))
        if not admitted((masked + sum(a * b * k for a, b, k in zip(judged, x, key))) % P)[r // CELL]:
            break
    xs, us, rest = share_vec(x, 2, s, P, rng), share_vec([a * b for a, b in zip(x, hat)], 2, s, P, rng), share(masked, 2, s, P, rng)
    cell = share_vec([int(r // CELL == j) for j in range(120)], 2, s, P, rng)
    v = opened({i: (rest[i] + sum(a * (u + y * g) for a, u, y, g in zip(c, us[i], xs[i], gap)) + (xs[i][0] if how == "factor" and i == 3 else 0)) % P for i in s})
    if not v:
        return None
    cells = admitted(at(v, 0, P))
    b = opened({i: (dot(cells, cell[i]) + (cell[i][cells.index(0)] if how == "cell" and i == 3 else 0)) % P for i in s})
    return b and at(b, 0, P)


def fault(broken):
    """Party 3 uses a challenge with one changed coefficient in round 6. Place and sign are guessed, and a short key confirms the guess."""
    s, n = span(5), 16
    key, c, place, sign = short(n), [rng.choice((-1, 0, 1)) for _ in range(n)], rng.randrange(n), rng.choice((-1, 1))
    s1, y = share_vec(key, 2, s, q, rng), share_vec([rng.randrange(q) for _ in range(n)], 2, s, q, rng)
    used = lambda i: [x + (sign if broken and i == 3 and k == place else 0) for k, x in enumerate(c)]
    sent = {i: add(y[i], negacyclic(used(i), s1[i], q), q) for i in s}
    gap = sub(sent[3], at_vec({i: sent[i] for i in (1, 2, 4)}, 3, q), q)
    for k, e in itertools.product(range(n), (1, -1)):
        got = at_vec({1: s1[1], 2: s1[2], 3: scale(e, gap[k:] + [-x for x in gap[:k]], q)}, 0, q)
        if all(abs(centred(x, q)) <= 4 for x in got):
            return got == [x % q for x in key]
    return False


def weights(broken, m):
    """Old parties weigh entry k by power k + 1 of the coin, and new ones by power k. Nobody cheats. Each failed run gives 32 equations modulo q, or 16 modulo P."""
    e = EXT[m][0]
    n, key, rows, sides = 2 * e, short(2 * e), [], []
    for _ in range(2):
        rand = lambda n: [rng.randrange(m) for _ in range(n)]
        g, w = rand(e), [[1] + [0] * (e - 1)]
        while len(w) <= n:
            w.append(ext_mul(w[-1], g, m))
        old, new, hat, b, b2 = w[1:], w[:-1] if broken else w[1:], rand(n), rand(e), rand(e)
        weigh = lambda ws, x: total((scale(a, u, m) for a, u in zip(x, ws)), m)
        listed = lambda ws, x, blind: at_vec({i: add(weigh(ws, v[:n]), v[n:], m) for i, v in share_vec(x + blind, 1, span(3), m, rng).items()}, 0, m)
        sides += sub(sub(listed(old, key, b), listed(new, hat, b2), m), add(sub(b, b2, m), weigh(new, sub(key, hat, m)), m), m)
        rows += [[(u[k] - v[k]) % m for u, v in zip(old, new)] for k in range(e)]
    return solve(rows, sides, m) == [x % m for x in key]


def decoded(whole):
    """Among five signers at f = 2 one cheater lists a false share. The decoder finds it on all five shares, and gives up when an honest one is missing."""
    listed = {i: (x + (rng.randrange(1, P) if i == 5 else 0)) % P for i, x in share(rng.randrange(P), 2, span(5), P, rng).items() if whole or i != 1}
    meets = lambda base: sum(at(base, i, P) == x for i, x in listed.items())
    return any(len(listed) - meets({i: listed[i] for i in c}) <= (len(listed) - 3) // 2 for c in itertools.combinations(listed, 3))


def writer(broken):
    """A store with a tag under a key of the host. A writer puts each value in one byte, and sees whether the load passes. The control stops at the first refused load."""
    k, body, refused = rng.randbytes(32), rng.randbytes(16), []
    tag = digest(k, body)

    def loads(x):
        if (broken or not refused) and digest(k, x) == tag:
            return True
        refused.append(x)

    return bytes(next((v for v in range(256) if loads(body[:n] + bytes([v]) + body[n + 1 :])), 0) for n in range(16)) == body


class Sealed:
    """A process in a resharing of helped Moulin under the sealed layer, from the reply to round 4 on. Old parties tag up to the round last."""

    def __init__(s, i, pair, last, held=None):
        s.i, s.pair, s.last, s.held, s.r, s.th, s.seen = i, pair, last, held, 4, b"", []

    def tags(s, ours):
        return {j: digest(k, "view", *((s.i, j) if ours else (j, s.i)), s.th) for j, k in s.pair.items() if j > 128 or s.r <= s.last}

    def reply(s, common, tags):
        """It tests the sum of view tags, and gives its next message under the seal, with its own tags."""
        if s.r > 4 and tags != xors(s.tags(False).values()) or s.i < 128 and s.r == s.last:
            return None
        s.r, s.th, s.seen = s.r + 1, digest(s.th, common), s.seen + [common]
        body = [0] + (s.inner() if s.i > 128 else [])
        return add(body, stream(digest(s.th, s.i, xors(s.tags(False).values())), "seal", len(body), P), P), s.tags(True)

    def inner(s):
        """Steps 2 to 4 of the tag test, on mask plus opened sum. The stored vector is x, the MAC key and the tags."""
        h, (d, c1), n = s.held, s.seen[0], len(s.held["mask"]) // 2
        x = add(h["mask"], d, P)
        if s.r == 5:
            return [h["r"]]
        weigh = lambda v: sum(pow(s.seen[1][0], j + 1, P) * a for j, a in enumerate(v))
        if s.r == 6:
            return [(x[n] - h["a1"]) % P, (weigh(x[:n]) - h["b1"]) % P]
        o1, o2 = s.seen[2]
        return [(o1 * (o2 + h["b1"]) + o2 * h["a1"] + h["m1"] + c1 - weigh(x[n + 1 :]) - h["b2"]) % P]


def xors(tags):
    out = bytes(32)
    for t in tags:
        out = xor(out, t)
    return out


def tag_key(last):
    """Nobody cheats. Copies of all three new parties get another sum in the reply to round 4, beside the recorded tags of the old parties."""
    old, new, n = span(3), [129, 130, 131], 4
    keys, x, mac = pair_keys(old + new, rng), [rng.randrange(P) for _ in range(n)], rng.randrange(P)
    value = {k: rng.randrange(P) for k in ("r", "a1", "b1", "m1", "b2")}
    mask, shares = [rng.randrange(P) for _ in range(2 * n + 1)], {k: share(v, 1, span(3), P, rng) for k, v in value.items()}
    held = {128 + i: dict(mask=m, **{k: v[i] for k, v in shares.items()}) for i, m in share_vec(mask, 1, span(3), P, rng).items()}
    ps = {i: Sealed(i, {j: keys[min(i, j), max(i, j)] for j in old + new if j != i}, last, held.get(i)) for i in old + new}
    twins = {j: copy.copy(ps[j]) for j in new}
    d, c1 = sub(x + [mac] + scale(mac, x, P), mask, P), (value["a1"] * value["b1"] - value["m1"]) % P

    def branch(ps, d, recorded):
        common, sums, th, log = (d, c1), {}, b"", []
        for r in (5, 6, 7):
            sent = {i: m for i, p in ps.items() for m in [p.reply(common, sums.get(i))] if m}
            if not set(new) <= set(sent):
                return None, log
            sent, th = {**(recorded[r - 5] if recorded else {}), **sent}, digest(th, common)
            sums = {i: xors(t[i] for j, (_, t) in sent.items() if i in t) for i in sent}
            body = {j: sub(sent[j][0], stream(digest(th, j, sums[j]), "seal", len(sent[j][0]), P), P) for j in new}
            common = at_vec({j - 128: b[1:] for j, b in body.items()}, 0, P)
            log.append((sent, common))
        return common[0], log

    one, log = branch(ps, d, None)
    two, _ = branch(twins, add(d, [0, 1] + [0] * (2 * n - 1), P), [{i: m for i, m in sent.items() if i in old} for sent, _ in log])
    return two is not None and (two - one) * inv(log[0][1][0] ** 2, P) % P == mac


def ground(context):
    """The hash of a tag on failed, cut from 64 bytes to 4. A cheater makes a table of false tags and then grinds its nonce, each 2^17 times."""
    k, cut = rng.randbytes(32), lambda rid, tag: hashlib.shake_256((rid if context else b"") + tag).digest(4)
    table = {cut(bytes(4), tag): tag for tag in (n.to_bytes(48, "little") for n in range(2**17))}
    for n in range(2**17):
        rid = n.to_bytes(4, "little")
        true = cut(rid, hashlib.shake_256(k + rid).digest(48))
        if true in table and cut(rid, table[true]) == true:
            return True
    return False


if __name__ == "__main__":
    report = Report()
    print("Six rounds, five signers and two cheaters: b opens as 1 on a rejected attempt")
    for text, how in (("one party differs in a public factor of v", "factor"), ("one wrong value in the second round of OpenLong, on s less its mask", "s")):
        hits = sum(rejected(how) == 1 for _ in range(500))
        report.bad += not 240 < hits < 320
        print(f"  {text}: {hits} of 500")
        report.line("  control, six signers", 50, lambda: rejected(how, 6) == 1, False)
    report.line("control, no difference", 100, lambda: rejected(None) == 1, False)
    report.line("one wrong value on the mask of w, rejected for the false challenge that all then hold", 100, lambda: rejected("w") == 1, False)
    hits = sum(rejected("w", 5, True) == 1 for _ in range(500))
    report.bad += not 0 < hits < 50
    print(f"    the same, rejected for the challenge of the true w: {hits} of 500")
    report.line("one party admits one more cell", 100, lambda: rejected("cell") == 1, False)
    report.line("  the same, the list fits and b is neither 0 nor 1", 100, lambda: rejected("cell") not in (None, 0, 1), True)
    report.line("  control, six signers", 50, lambda: rejected("cell", 6) not in (None, 0, 1), False)
    for head, rows in (
        ("Admit, at 5 of 7 with two cheaters: the key", (
            ("a party reads T from the task", lambda b: lower_threshold("task", b)), ("a share is written again under T = 3", lambda b: lower_threshold("disk", b)))),
        ("The commit point, at 5 of 5 with two cheaters: the key", (
            ("the echo counts with one tag missing", quorum), ("a copy of one party before the echo", lambda b: disclosed("copy", b)),
            ("a repeated nonce of one party", lambda b: disclosed("repeat", b)), ("no test of Own on the nonces", lambda b: disclosed("list", b)))),
        ("Helpers of a packed batch, beside the coordinator alone", (
            ("it leads a helper up to the echo committed (control: a signer)", led), ("no test of Own on the nonces of two helpers: the sources of all signs", helpers))),
        ("Lasting keys and draws", (
            ("shares are erased and pairwise keys stay, at f + 1 parties: the key, from a recorded batch", old_pair_keys),
            ("known sources and no hedge: all pairwise keys", lambda b: known_source(b, True)),
            ("one known source, no hedge and changed ciphertexts: all pairwise keys of this party", lambda b: known_source(b, False)),
            ("two sources repeat across a restart, no label: the key beside one cheater", restart))),
        ("Key runs at 3 of 3", (
            ("one repeat in a resharing, one cheater in each committee: the share", resharing_repeat),
            ("one copy in a key generation, one cheater: the key", lambda b: keygen_copy(b, True)), ("copies of two parties, no cheater: the key", lambda b: keygen_copy(b, False)),
            ("ML-KEM keys stay at two old and two new parties: the key, from a recorded resharing", old_kem_keys))),
        ("Faults and unequal builds", (
            ("one changed coefficient of c in round 6, two cheaters of five: the key", fault),
            ("other weights at old and new parties, two resharings: 64 values modulo q", lambda b: weights(b, q)), ("the same: 32 values modulo P", lambda b: weights(b, P)))),
        ("Lists and stores", (
            ("a list of five lacks an honest share: the decoder gives up on a false one", lambda b: not decoded(not b)),
            ("a writer sees whether loads pass (control: a stop at the first refused load): the stored bytes", writer))),
        ("The sealed layer", (
            ("old parties of a helped resharing tag up to round 4 (control: 6), all new ones are copied: the tag key", lambda b: tag_key(4 if b else 6)),
            ("the same (control: 5)", lambda b: tag_key(4 if b else 5)),
            ("the hash of an expected tag has no context and is cut to 32 bits: a false tag meets it", lambda b: ground(not b)))),
    ):
        print(head)
        for text, play in rows:
            runs = 3 if "tag meets" in text or "other weights" in text else 10
            report.line(text, runs, lambda: play(True), True)
            report.line("  control", runs, lambda: play(False), False)
    report.end()
