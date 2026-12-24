"""Descriptions, key generation, stores and verifiers of proofs/pingo-keys.md, as parties that take messages (Tables A and B)."""
from functools import lru_cache, wraps
from itertools import combinations
from math import lcm

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA87PrivateKey

from _inputs_kit import Net, Party, Refused, step
from _nearer_keys import H, coins, holder_sets, mask_of, sized, unpack, xor
from _pingo import rime
from _shared_keys import BLOCKS, COVERS, RAMP, ROWS as PRINTED, energy, kappa, permutation, statistic, steps, widths

ml, st = rime("_mldsa"), rime("_steer")
PS, Q, N1, N2, CERTIFY = ml.SETS[65], ml.Q, 1280, 1536, b"pingo/certify"
ALL, INV, IMG, FRAC, PADDED, BARE = N1 + N2, pow(1024, -1, Q), 4416, 3520, 1, 2
NUMBERS = ("f", "first", "second", "B", "level", "chain")
LEVELS = ((107, 12), (114, 12), (90, 12), (117, 12), (160, 14), (115, 12), (154, 13), (135, 13), (169, 14), (202, 15),
          (173, 14), (134, 13), (152, 13), (184, 14), (212, 15), (286, 17))  # the design's Table 5
KIND = {"family": {5: "four sets", 7: "Fano plane", 9: "affine plane"}}
ROWS = {(KIND[r[0]][r[2]] if r[0] in KIND else r[0].replace("cover", "covering"), r[1], r[2], r[4]): dict(zip(NUMBERS, (r[3], *r[5:], *x))) for r, x in zip(PRINTED, LEVELS)}
FIELDS = {"version", "kind", "T", "N", "active", "list", "keys", *NUMBERS}
FAMILIES, OPEN = ("four sets", "Fano plane", "affine plane"), ("stock", "Fano plane", "affine plane")
zero = lambda: np.zeros(ALL, np.int64)


def image(A, x): return (ml.mat_vec(A, x[:N1] % Q, ml.ZETAS) + x[N1:]) % Q


def listed(kind, n, a):
    """The numbers of a ramp, the blocks of a family or the sets of a covering, as the text prints them."""
    if kind in FAMILIES:
        return tuple(tuple(int(p) + 1 for p in b) for b in BLOCKS[n][0].split())
    return {"ramp": RAMP.get((n, a)), "covering": COVERS.get(n)}.get(kind)


@lru_cache(None)
def places(n, a, sets, maps=None):
    """For each coefficient and each listed set, the parties outside its image."""
    every = mask_of(range(1, n + 1))
    return np.array([[every & ~mask_of(p[x] + 1 for x in range(n) if u >> x & 1) for u in sets] for p in (maps or permutation(n, a, k) for k in range(ALL))], np.int64)


class World(Net):
    """The KEM shows its coins to the holder of the secret key, as ML-KEM does. A play may cut seeds to fewer bits, so that a search over them runs."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.plain, n.seed_bits = {}, 256

    def encaps(n, ek, m):
        ct, ss = super().encaps(ek, m)
        n.plain[ek, ct] = m
        return ct, ss


class Machine:
    """Two lasting keys, a disk and a log that the adversary reads. Two parties of one host share a disk."""

    def __init__(m, net, disk=None):
        m.sk, (m.dk, ek), m.lasting = MLDSA87PrivateKey.from_seed_bytes(net.rng.bytes(32)), net.pair("kem"), net.rng.bytes(64)
        m.public, m.disk, m.log, m.did, m.late, m.runs = (m.sk.public_key().public_bytes_raw(), ek), {} if disk is None else disk, [], None, None, []

    def wipe(m):
        for r in m.runs:
            r.at = None
        m.runs = []

    def restart(m):
        m.wipe()
        m.late = None


class Holder(Party):
    """What a run, a process and a verifier share: the test of a description, and all that a party forms from it."""

    build = 0  # two builds differ only where a rule is dropped

    def base(s, ok, what):
        """The general rules on fields, counts and lengths, and further tests that no play drops."""
        if not s.corrupt and not ok:
            raise Refused("base " + what)

    def forms(s, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def read(s, d, tests=True, form=None):
        n, row = d["N"], ROWS.get((d["kind"], d["T"], d["N"], d["active"]))
        s.base(FIELDS <= d.keys() <= FIELDS | {"maps"} and d["version"] in (PADDED, BARE) and len(d["keys"]) == n and all(len(k[0]) == 2592 and len(k[1]) == 32 for k in d["keys"]), "description")
        if tests:
            s.need(line=row is not None, numbers=lambda: all(d[x] == (row or d)[x] for x in NUMBERS), lists=lambda: d["list"] == listed(d["kind"], n, d["active"]),
                   permutations="maps" not in d, distinct=all(len({k[e] for k in d["keys"]}) == n for e in (0, 1)))
        s.d, s.did, s.n, s.f, s.a, s.kind, s.all, s.bare = d, H("description", d), n, d["f"], d["active"], d["kind"], range(1, n + 1), d["version"] == BARE
        s.g, s.ramp, s.row = n - s.a + 1, s.kind == "ramp", (s.kind, d["T"], n, s.f, s.a, d["first"], d["second"], d["B"])
        s.open = s.kind in OPEN if s.forms("form") or form is None else form == "open"
        s.masks, s.dealer = holder_sets(n, s.g)
        s.size = 288 + FRAC * s.ramp + IMG

    def pieces(s):
        """The holders and the carrier of each piece, in order."""
        if s.kind not in FAMILIES:
            return [(tuple(j for j in s.all if u >> j & 1), int(c)) for u, c in zip(s.masks, s.dealer)]
        least = not s.forms("carrier") and s.build
        return [(u, u[0 if least else m % len(u)]) for m, b in enumerate(s.d["list"]) for u in [tuple(j for j in s.all if j not in b)]]

    def length(s, j): return IMG * sum(c == j for _, c in s.pieces()) if s.open else IMG + FRAC * s.ramp

    def hold(s, i):
        s.i, s.own, s.memo, s.drawn = i, s.masks >> i & 1 == 1, {}, None
        s.held, s.others = s.masks[s.own], [j for j in s.all if j != i]

    def root(s, group, seeds=None):
        m = mask_of(group)
        return H("root", s.forms("sid in roots") and s.sid, s.forms("name in root") and m, (s.seeds if seeds is None else seeds)[s.held & m == m])

    def sigma(s, group): return H("sigma", s.kid, mask_of(group), s.root(group), size=32)
    def kept(s, group): return (places(s.n, s.a, tuple(s.d["list"]), s.d.get("maps")) == mask_of(group)).any(axis=1)

    def draw(s, label, group, root=None):
        name = (label, s.forms("salt") and s.salt, s.forms("name in piece") and (mask_of(group) if label == "noise" else mask_of(s.all) & ~mask_of(group)), root or s.root(group))
        if s.ramp:
            return np.rint(coins(*name).standard_normal(ALL) * np.sqrt(np.repeat(steps(s.d["list"][1 + (label == "noise")]), [N1, N2]).astype(float))).astype(np.int64)
        half = unpack(H(*name, size=2900), 4)
        x = 4 - half[half < 9][:ALL]
        return x * s.kept(group) if s.kind == "covering" else x

    def derive(s):
        if s.drawn is None:
            mine = [u for u, _ in s.pieces() if s.i in u]
            s.drawn = mine, np.array([s.draw("piece", u) for u in mine], np.int64).reshape(-1, ALL)
            if s.ramp:
                s.groups = [x for x in combinations(s.all, s.d["list"][0]) if s.i in x]
                s.noises = np.array([s.draw("noise", x) for x in s.groups])
                s.estimates = np.array([[set(x) <= set(u) for u in mine] for x in s.groups], float) @ s.drawn[1] + s.noises
        return s.drawn

    def actives(s):
        need = [mask_of(u) for u, _ in s.pieces()] if s.kind in FAMILIES else []
        return [x for x in combinations(s.all, s.a) if all(mask_of(x) & u for u in need)]

    def split(s, sets):
        """D times the shares and D times the rests of this party in these active sets, and D."""
        mine, p = s.derive()
        scale = lcm(*range(1, min(s.g, s.a) + 1))
        whole = (scale // np.array([[sum(j in u for j in x) for u in mine] for x in sets]).reshape(len(sets), -1)) @ p.astype(float)
        if not s.ramp:
            return whole, whole, scale
        acc = np.array([[s.d["list"][3][len(set(x) & set(y)) - 1] for y in s.groups] for x in sets], float) @ s.estimates
        return whole, whole - np.floor(scale * acc / 2**20 + 0.5), 1024 * scale

    def passes(s, sets=None):
        """The key check, in floats, on these sets, or on all sets that can be active and hold this party."""
        sets = sets or [x for x in s.actives() if s.i in x]
        if not sets:
            return True
        _, rests, scale = s.split(sets)
        return bool(statistic(kappa(energy((rests / scale).reshape(-1, 11, 256), s.row))[1]**2).max() <= widths(s.row)[2]**2)

    def signed(s, kid, j): return kid + j.to_bytes(2, "little") * s.forms("place in the signature")

    def certified(s, kid, cert):
        """(V9)."""
        s.base(isinstance(cert, (list, tuple)), "certificate")
        s.need(count=len(cert) == s.n)
        keys = lambda j: [s.d["keys"][j - 1]] if s.keeps("key of the place") else s.d["keys"]
        return sized(cert, 4627) and all(any(ml.stock_verify(ml.SETS[87], k[0], CERTIFY, s.signed(kid, j), x) for k in keys(j)) for j, x in zip(s.all, cert))

    def parse(s, rec):
        s.rec, s.kid, s.sid, s.salt, s.rho, s.t = rec, H("id", rec), rec[64:128], rec[192:256], rec[256:288], unpack(rec[-IMG:], 23)
        s.phi, s.A = unpack(rec[288:-IMG], 10) if s.ramp else zero(), ml.expand_a(PS, s.rho)
        s.t1, s.t0 = ml.power2round(s.t % Q)
        s.pk = ml.pk_encode(s.rho, s.t1)


def undone(rule):
    """A step that answers each time. At a refusal the party takes back the state that it had before the message."""
    def mark(f):
        @wraps(f)
        def run(s, **msg):
            before = dict(vars(s))
            try:
                return f(s, **msg)
            except Refused:
                if s.keeps(rule):
                    vars(s).clear()
                    vars(s).update(before)
                raise
        return run
    return mark


class Verifier(Holder):
    @step("description", "kid", "record", "certificate")
    @undone("refused record")
    def take(s, description, kid, record, certificate):
        s.read(description, s.keeps("V1 at a reader"))
        s.base(len(record) == s.size, "record")
        s.parse(record)
        s.need(did_at_a_verifier=record[:64] == s.did, t_below_q=(s.t < Q).all(), kid_formed=s.kid == kid)
        s.base(s.certified(kid, certificate), "V9")
        return s.pk


class Run(Holder):
    """One run of key generation, in the memory of a machine."""

    def __init__(s, net, m, corrupt=False, build=0):
        super().__init__(net, None, corrupt)
        s.m, s.at, s.build, s.fooled = m, 1, build, {}  # fooled: seeds as a cheater dealt them to one party
        if m:
            m.runs.append(s)

    def turn(s, r):
        at = s.at
        s.at = None if s.keeps("refusal ends") else at
        s.need(once=at != r + 1)
        s.base(at in (r, r + 1), "order")

    def ended(s):
        """The host drops a run that failed or stalled."""
        if not s.keeps("never shown"):
            s.m.log.append((s.held.copy(), s.seeds.copy()))
        s.at = s.seeds = None

    def value(s, kind, index, size):
        return H("draw", s.run, s.forms("kind of a draw") and kind, index if kind not in (1, 2) or s.forms(("index of a seed", "index of Encaps")[kind - 1]) else 0, size=size)

    def between(s, dealer, j): return (s.dealer[s.own] == dealer) & (s.held >> j & 1 == 1)
    def parts(s, a, b, cm, kem): return s.did, a, b, s.forms("cm in parcels") and cm, *kem

    def seal(s, a, b, cm, kem, seeds):
        box = xor(seeds, H("pad", *s.parts(a, b, cm, kem), size=len(seeds)))
        return kem[0], box, H("tag", *s.parts(a, b, cm, kem), box, size=32)

    def same(s, a, b, kem, root=None):
        root, j = root or s.root((a, b), s.fooled.get(b)), a + b - s.i
        return H("same", s.sid, s.forms("ends in V4") and (a, b), kem if s.forms("directed key in V4") else sorted((s.out[j], s.got[j])), s.forms("root in V4") and root, size=32)

    @step("description", "place?", "form?")
    def one(s, description, place=None, form=None):
        s.turn(1)
        s.read(description, True, form)
        own = [j for j, k in zip(s.all, description["keys"]) if k[0] == s.m.public[0]]
        s.base(own and s.m.dk, "own keys")
        s.hold(place if place in own else own[0])
        s.name = s.i
        s.need(own_KEM_key=description["keys"][s.i - 1][1] == s.m.public[1], one_description=s.m.did in (None, s.did))
        s.m.did = s.m.did or s.did
        s.run = H("run", s.m.lasting, s.did, s.i, s.fresh(64))
        s.coin, s.seeds = s.value(0, 0, 64), np.zeros((len(s.held), 32), np.uint8)
        for k in np.flatnonzero(s.dealer[s.own] == s.i):
            s.seeds[k] = np.frombuffer((int.from_bytes(s.value(1, int(k), 32), "little") % 2**s.net.seed_bits).to_bytes(32, "little"), np.uint8)
        s.cm, s.out, s.at = H("coin", s.did, s.i, s.coin), {j: s.net.encaps(description["keys"][j - 1][1], s.value(2, j, 32)) for j in s.others}, 2
        return s.deal()

    def deal(s): return s.cm, {j: s.seal(s.i, j, s.cm, s.out[j], s.fooled.get(j, s.seeds)[s.between(s.i, j)].tobytes()) for j in s.others}

    @step("digests", "parcels")
    def two(s, digests, parcels):
        s.turn(2)
        s.base(len(digests) == s.n and sized(digests, 64) and sorted(parcels) in (s.others, list(s.all)), "round 2")
        s.need(own_parcel=s.i not in parcels, own_cm=digests[s.i - 1] == s.cm)
        s.cms, s.sid, s.got = digests, H("view", s.did, digests), {}
        for j, (ct, box, tag) in parcels.items():
            s.got[j], at = (ct, s.net.decaps(s.m.dk, ct)), s.between(j, s.i)
            s.base(len(box) == 32 * at.sum(), "box")
            s.need(tag=tag == H("tag", *s.parts(j, s.i, digests[j - 1], s.got[j]), box, size=32))
            s.seeds[at] = np.frombuffer(s.seal(j, s.i, digests[j - 1], s.got[j], box)[1], np.uint8).reshape(-1, 32)
        for x in s.fooled.values():
            x[s.dealer[s.own] != s.i] = s.seeds[s.dealer[s.own] != s.i]
        s.at = 3
        return s.coin, {j: s.same(s.i, j, s.got[j]) for j in s.others}

    def toss(s, tosses):
        x = H("toss", s.sid, tosses, size=96)
        s.rho, s.salt, s.drawn = x[:32], x[32:], None
        s.A = ml.expand_a(PS, s.rho)

    @step("tosses", "tags")
    def three(s, tosses, tags):
        s.turn(3)
        s.base(len(tosses) == s.n and sized(tosses, 64) and sorted(tags) == s.others and sized(tags.values(), 32), "round 3")
        opens = lambda j: H("coin", s.did, j, tosses[j - 1]) == s.cms[j - 1]
        s.need(own_coin=opens(s.i), coins=all(map(opens, s.others)), V4=lambda: all(tags[j] == s.same(j, s.i, s.out[j]) for j in s.others))
        s.toss(tosses)
        s.need(V5=s.passes)
        piece = dict(zip(*s.derive()))
        mine = [piece[u] for u, c in s.pieces() if c == s.i]
        s.at = 4
        return s.commit(b"".join(ml.pack(image(s.A, p), 23) for p in mine) if s.open else s.masked(sum(mine, zero())))

    def shift(s, j):
        """The masks that this party adds for its pair with j."""
        root, sign = s.root((s.i, j)), (1 if j > s.i else -1) * s.forms("masks")
        return [sign * coins(label, s.salt, mask_of((s.i, j)), root).integers(0, m, k) for label, m, k in (("fraction", 1024, ALL), ("mask", Q, N2))]

    def masked(s, p):
        frac, img = (x + sum(y) for x, y in zip((p, image(s.A, p % Q * (INV if s.ramp else 1) % Q)), zip(*map(s.shift, s.others))))
        return ml.pack(frac % 1024, 10) * s.ramp + ml.pack(img % Q, 23)

    def cover(s, j, sd, size):
        x = H("commit", s.sid, s.forms("place in commit") and j, sd, size=64 + size)
        return x[:64], x[64:] if s.forms("pad") else bytes(size)

    def commit(s, op):
        s.op, s.sd = op, s.value(3, s.root((s.i,)) + s.fresh() * s.corrupt, 64)
        if s.bare:
            s.sd = op + s.sd[:32]
            s.sent = H("commit", s.sid, s.i, s.sd), b""
        else:
            com, pad = s.cover(s.i, s.sd, len(op))
            s.sent = com, xor(op, pad)
        return s.sent

    @step("pairs")
    def four(s, pairs):
        s.turn(4)
        s.base(len(pairs) == s.n and sized([c for c, _ in pairs], 64) and all(len(v) % IMG == 0 or not s.open for _, v in pairs), "round 4")
        if s.open and not s.bare:
            s.need(lengths=all(len(v) == s.length(j) for j, (_, v) in zip(s.all, pairs)))
        else:
            s.base(all(len(v) == s.length(j) * (not s.bare) for j, (_, v) in zip(s.all, pairs)), "round 4")
        s.need(own_com=pairs[s.i - 1][0] == s.sent[0], own_cov=pairs[s.i - 1][1] == s.sent[1])
        s.pairs, s.at = pairs, 5
        return s.sd

    def opened(s, pairs, strings):
        """The digest that each string gives, and each opening."""
        if s.bare:
            return [(H("commit", s.sid, j, x), x[:-32]) for j, x in zip(s.all, strings)]
        return [(c, xor(v, pad)) for j, sd, (_, v) in zip(s.all, strings, pairs) for c, pad in [s.cover(j, sd, len(v))]]

    @step("strings")
    def five(s, strings):
        s.turn(5)
        s.base(len(strings) == s.n and all(len(x) == (s.length(j) + 32 if s.bare else 64) for j, x in zip(s.all, strings)), "round 5")
        got = s.opened(s.pairs, strings)
        imgs, opens = [unpack(op[FRAC * s.ramp:], 23).reshape(-1, N2) for _, op in got], lambda j: got[j - 1][0] == s.pairs[j - 1][0]
        s.need(**{"own opening" if s.bare else "own sd": opens(s.i)}, com=all(map(opens, s.others)), images_below_q=all((x < Q).all() for x in imgs))
        if s.open:
            piece, at = dict(zip(*s.drawn)), lambda u, c: [v for v, x in s.pieces() if x == c].index(u)
            s.need(V8=lambda: all((imgs[c - 1][at(u, c)] == image(s.A, piece[u])).all() for u, c in s.pieces() if u in piece))
        phi = sum(unpack(op[:FRAC], 10) for _, op in got) % 1024 if s.ramp else zero()
        t = (sum(x.sum(axis=0) for x in imgs) - image(s.A, phi * INV % Q)) % Q
        lst = H("list", s.sid, s.pairs if s.forms("cov in lst") else [c for c, _ in s.pairs])
        s.parse(s.did + s.sid + lst + s.salt + s.rho + ml.pack(phi, 10) * s.ramp + ml.pack(t, 23))
        store = filed(s, s.kid, s.i), dict(description=s.d, string=s.i.to_bytes(2, "little") + s.rec + s.seeds.tobytes() + H("store", s.kid, s.i, s.seeds, size=32))
        if s.keeps("write first") or s.corrupt:
            s.m.disk.update([store])
        else:
            s.m.late = store  # written at the last delivery
        s.at = 6
        return s.m.sk.sign(s.signed(s.kid, s.i), CERTIFY)


def filed(s, kid, i): return s.forms("filed under kid") and kid, s.forms("filed under the number") and i


class Process(Holder):
    """A process on the disk of a machine: step 19, a start, values that it keeps, and the words that drop or erase."""

    def __init__(s, net, m, corrupt=False):
        super().__init__(net, None, corrupt)
        s.m, s.store = m, None

    @step("kid", "number", "certificate?")
    @undone("refused start")
    def start(s, kid, number, certificate=None):
        s.m.disk.update([s.m.late] if s.m.late else [])
        s.m.late = None
        store = s.m.disk.get(filed(s, kid, number))
        s.base(store and (certificate or "certificate" in store), "no store")
        x, cert = store["string"], certificate or store["certificate"]
        s.read(store["description"], s.keeps("V1 at a reader"))
        s.hold(int.from_bytes(x[:2], "little"))
        s.base(len(x) == 34 + s.size + 32 * len(s.held), "string")
        s.parse(x[2:2 + s.size])
        s.base((s.t < Q).all(), "t")
        s.seeds = np.frombuffer(x[2 + s.size:-32], np.uint8).reshape(-1, 32)
        s.need(did_at_a_start=s.rec[:64] == s.did, name_of_the_store=(s.kid, s.i) == (kid, number), V9_at_a_start=lambda: s.certified(s.kid, cert), V10=x[-32:] == H("store", s.kid, s.i, s.seeds, size=32))
        s.store = store
        store["certificate"] = cert
        return True

    def tag(s, kind, group, x): return H("kept", s.kid, s.i, s.root((s.i,)), s.forms("kind in the tag") and kind, s.forms("set in the tag") and mask_of(group), x, size=32)

    def made(s, kind, group):
        return dict(zip(*s.derive()))[group] if kind == "piece" else s.split([group])[kind == "rest"][0].astype(np.int64)

    def value(s, kind, group):
        """A piece, share or rest, from the store if it was kept there."""
        s.base(s.store, "no start")
        if (kind, group) not in s.store:
            x = s.made(kind, group)
            s.store[kind, group] = x, s.tag(kind, group, x)
        x, tag = s.store[kind, group]
        s.need(kept_tag=tag == s.tag(kind, group, x))
        return x

    @step("kind", "group")
    def use(s, kind, group): return H("used", s.value(kind, group))

    @step("group")
    def serve(s, group):
        """Step 3 of the design, for one active set. It stops if the rest fails the key check."""
        s.base(s.store and s.i in group and s.passes([group]), "key check at use")
        return True

    @step()
    def hand(s):
        """Gives record and certificate to anyone. A build without this step refuses."""
        s.base(s.forms("hand out") and s.store, "no such step, or no start")
        return s.rec, s.store["certificate"]

    @step()
    def timeout(s):
        s.m.wipe()
        for k in [k for k, v in s.m.disk.items() if "certificate" not in v and not s.keeps("a string stays")]:
            del s.m.disk[k]
        return True

    @step("kid", "number", "sender")
    def tidy(s, kid, number, sender):
        """Drops other strings, erases the key of the KEM and wipes all runs. The field sender stands for the channel on which the word comes."""
        name, place, did = filed(s, kid, number), s.keeps("own strings only"), s.keeps("own description only")
        s.need(kid_from_the_group=sender == "caller", own_load_first="certificate" in s.m.disk.get(name, ()))
        head = s.m.disk.get(name, {}).get("string", b"")[2:66]  # the did of the kid in use
        own = lambda x: (int.from_bytes(x[:2], "little") == number or not place) and (x[2:66] == head or not did)
        for k in [k for k, v in s.m.disk.items() if k != name and own(v["string"])]:
            x = s.m.disk.pop(k)["string"]
            if not s.keeps("dropped strings are wiped"):
                s.m.log.append((s.held, np.frombuffer(x[2 + s.size:-32], np.uint8).reshape(-1, 32)))
        if s.keeps("runs are wiped"):
            s.m.wipe()
        s.m.dk = s.m.lasting = None
        return True


def describe(row, machines, version=PADDED, **change):
    kind, t, n, a = row
    return dict(version=version, kind=kind, T=t, N=n, active=a, list=listed(kind, n, a), keys=[m.public for m in machines], **ROWS[row]) | change


ROUNDS = (("two", ("digests", "parcels")), ("three", ("tosses", "tags")), ("four", ("pairs",)), ("five", ("strings",)))


def rounds(net, d, machines, corrupt=(), builds={}, ask={}, move=lambda name, runs, sent, views: None, need=None):
    """The coordinator relays five rounds. move may change what cheaters sent and what each party is shown. Gives the runs and their last replies."""
    runs = [Run(net, m, i in corrupt, builds.get(i, 0)) for i, m in enumerate(machines, 1)]
    sent = [r.one(description=d, **ask, **({"place": i} if need == "place" else {})) for i, r in enumerate(runs, 1)]
    for name, fields in ROUNDS:
        if None in sent or move(name, runs, sent, None) or None in sent:
            break
        views = [[[x[0] for x in sent], {j: x[1][r.i] for j, x in enumerate(sent, 1) if j != r.i}] if len(fields) == 2 else [list(sent)] for r in runs]
        move(name, runs, sent, views)
        sent = [getattr(r, name)(**dict(zip(fields, v))) for r, v in zip(runs, views)]
    return runs, sent


def generate(net, d, machines, corrupt=(), tries=4, again=("V5",), **more):
    """Starts again after a failed key check. Gives runs, record and certificate if a verifier takes the key."""
    for _ in range(tries):
        before = len(net.refused)
        runs, sent = rounds(net, d, machines, corrupt, **more)
        if None not in sent:
            rec = next(r for r in runs if not r.corrupt).rec
            if Verifier(net, "v").take(description=d, kid=H("id", rec), record=rec, certificate=sent):
                return runs, rec, sent
        if not {x[2] for x in net.refused[before:]} <= set(again):
            return None
