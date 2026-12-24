"""Key generation of proofs/glaze-helpers-whole.md as messages, with the tests of Table A, and the signers of both forms on its stores."""
import importlib
import sys
from math import comb, lcm
from pathlib import Path

from _ahead_powers import *
from _helped_rows import energy, widths
from _shared_keys import kappa, statistic, steps

sys.path.insert(0, str(Path(__file__).absolute().parents[1] / "rime"))
M, steer = importlib.import_module("_mldsa"), importlib.import_module("_steer")
PS, Q = M.SETS[65], M.Q
rng_of = lambda *x: np.random.default_rng(num(flow(32, *x)))
RULES = set()  # the names that the script fills in: only these tests can be dropped


class Real:
    """Keys at true sizes. Rounded normals stand for Sample."""
    q, n, m, grid = Q, 2816, 1536, 1024

    def expand(s, rho): return M.expand_a(PS, rho)
    def normal(s, g, var): return np.rint(g.standard_normal(2816) * np.sqrt(np.repeat(np.array(steps(var), float), [1280, 1536]))).astype(np.int64)
    def piece(s, g, x): return s.normal(g, x["v"]) if x["gauss"] else g.integers(-4, 5, 2816)
    def image(s, A, x): return (M.mat_vec(A, x[:1280] % Q, M.ZETAS) + x[1280:]) % Q
    def parts(s, x): return [("fraction", 2816, 10)] * x["gauss"] + [("image", 1536, 23)] + [("wide", 2816, 32)] * bool(x["w0"])
    def pack(s, v, bits): return np.packbits((v[:, None] >> np.arange(bits) & 1).astype(np.uint8), bitorder="little").tobytes()
    def unpack(s, b, n, bits): return np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little")[:n * bits].reshape(n, bits).astype(np.int64) @ (1 << np.arange(bits))

    def passes(s, rests, Tp, x):
        row = (0, 0, 0, 0, Tp, *x["dev"], x["B"], 0, 0, 0, x["bits"])
        return bool(statistic(kappa(energy(np.array(rests).reshape(-1, 11, 256), row))[1]**2).max() <= widths(row)[2]**2)

    def public(s, rho, A, t, shift, x):
        t1, t0 = M.power2round(t)
        return dict(A=A, t=t, t1=t1, t0=t0, pk=M.pk_encode(rho, t1), shift=shift[:1280], hidden=x["dev"][1])


class Tiny:
    """A key of one residue, for the small attempt of _pingo_small.py."""
    q, n, m, grid = Small.q, 1, 1, 1

    def expand(s, rho): return None
    def piece(s, g, x): return obj([int(g.integers(s.q))])
    def image(s, A, x): return Small.G * x % s.q
    def parts(s, x): return [("image", 1, 64)]
    def pack(s, v, bits): return int(v[0]).to_bytes(8, "little")
    def unpack(s, b, n, bits): return obj([num(b)])
    def passes(s, rests, Tp, x): return True
    def public(s, rho, A, t, shift, x): return dict(t=int(t[0]))


class Keyed(Holder):
    """A holder with lasting keys, runs of key generation in memory and stores on disk."""

    def __init__(s, net, i, corrupt):
        super().__init__(net, i, corrupt)
        (s.dk, s.ek), (s.sk, s.vk), s.K, s.gen, s.disk, s.desc = net.pair("kem"), net.pair("sig"), net.keys, {}, {}, None
        s.served = None  # the did that the lasting keys serve, on the disk

    def keeps(s, rule): return super().keeps(rule) if rule in RULES else not s.corrupt
    def holds(s, rule): return super().holds(rule) if rule in RULES else True
    def ours(s): return s.store["desc"]["protocol"] == "online"

    @step("desc", "level?")
    def describe(s, desc, level=None):
        (N, T, f, Tp, kind, form), (protocol, forms), listed = desc["row"], desc["version"], desc["numbers"]["forms"]
        teams, every = desc["teams"] or (), [j for t in desc["teams"] or () for j in t]
        s.need(no_other_field=set(desc) == {"version", "row", "numbers", "teams", "ek", "vk"} | ({"T0"} if protocol == "online" else set()) | ({"a"} if form == "dealt" else set()),
               table=(desc["row"][:5], desc["numbers"]) in s.net.rows, row_lists_the_form=listed == "base" or dict(seeds="o", dealt="d", ahead="a")[form] in listed,
               base_rows_on_seeds=listed != "base" or form == "seeds", form_of_the_version=(form == "ahead") == (protocol == "ahead"))
        if form == "dealt":
            s.need(size_a=1 <= desc["a"] <= f)
        if protocol == "online":
            s.need(approvers_above_f=desc["T0"] > f, approvers_at_most_N=desc["T0"] <= N)
        if kind == "teams":
            s.need(count_of_teams=len(teams) == Tp, no_empty_team=all(teams))
        if kind == "triangle":
            s.need(pairs_and_triangle=[len(set(t)) for t in teams] == [2] * (f - 1) + [3])
        if teams:
            s.need(members_are_holders=set(every) <= set(range(1, N + 1)), disjoint=len(set(every)) == len(every), all_holders=set(every) >= set(range(1, N + 1)))
        s.need(count_of_keys=len(desc["ek"]) == len(desc["vk"]) == N, distinct_keys=len(set(desc["ek"][:N])) == len(set(desc["vk"][:N])) == N, own_keys=(desc["ek"][s.i - 1], desc["vk"][s.i - 1]) == (s.ek, s.vk))
        s.did = H("description", {a: v for a, v in desc.items() if a not in ("T0", "a", "teams") or s.holds("did over all fields")})
        s.raw, s.x_, s.N = desc, desc["numbers"], N
        s.desc = desc = desc | dict(protocol=protocol, forms=forms, window=s.net.window, blind=True, sets={})  # what the steps of signing read
        s.g = max(max(map(len, holders(desc))), desc["a"] + 1 if form == "dealt" else T - f) if level is None or s.holds("level from the row") else level
        s.listed_ = list(combinations(range(1, N + 1), s.g))
        s.dealer, s.others = {G: G[m % s.g] for m, G in enumerate(s.listed_)}, [j for j in range(1, N + 1) if j != s.i]
        return True

    def run(s, h, turn):
        o = s.gen.get(h)
        base(s, o)
        s.need(once_and_in_order=o["turn"] == turn)
        o["turn"] = None
        return o

    def root(s, o, G):
        s.need(no_larger_root=1 <= len(G) <= s.g)
        return H("root", o["sid"] if s.holds("sid in a root") else 0, G, [o["seeds"].get(x) for x in s.listed_ if set(G) <= set(x)])

    def due(s, a, b): return [G for G, d in s.dealer.items() if d == a and b in G]
    def sealed(s, did, a, b, cm, ct, ss): return did if s.holds("did in a parcel") else 0, (a, b) if s.holds("ends in a parcel") else 0, cm if s.holds("cm in a parcel") else 0, ct, ss

    def seal(s, o, j, ek, seeds):
        ct, ss = s.net.encaps(ek, s.fresh())
        key = s.sealed(o["did"], s.i, j, o["cm"], ct, ss)
        box = xor(seeds, flow(len(seeds), "pad", key))
        return (ct, ss), (ct, box, H("tag", key, box))

    def same(s, o, a, b, kem):
        return H("same", o["sid"], (a, b, kem) if s.holds("ends and key in same") else 0, s.root(o, tuple(sorted((a, b)))) if s.holds("root in same") else 0)

    @step("did")
    def deals(s, did):
        base(s, s.desc)
        s.need(own_description=did == s.did, one_description=s.served in (None, s.did))
        s.served = s.served or s.did
        o = dict(turn="compare", did=did, coin=s.fresh(64), seeds={G: s.fresh() for G, d in s.dealer.items() if d == s.i}, out={})
        o["cm"], parcels = H("coin", did, s.i, o["coin"]), {}
        for j in s.others:
            o["out"][j], parcels[j] = s.seal(o, j, s.desc["ek"][j - 1], b"".join(o["seeds"][G] for G in s.due(s.i, j)))
        s.gen[o["cm"]] = o
        return dict(cm=o["cm"], parcels=parcels)

    @step("h", "cms", "parcels")
    def compare(s, h, cms, parcels):
        o, got = s.run(h, "compare"), {}
        s.need(count_of_digests=len(cms) == s.N, own_cm=cms[s.i - 1] == o["cm"], one_parcel_each=sorted(parcels) == s.others)
        for j, (ct, box, tag) in parcels.items():
            got[j] = ct, s.net.decaps(s.dk, ct)
            key = s.sealed(o["did"], j, s.i, cms[j - 1], *got[j])
            s.need(length_of_a_box=len(box) == 32 * len(s.due(j, s.i)), tag_of_a_parcel=tag == H("tag", key, box))
            seeds = xor(box, flow(len(box), "pad", key))
            o["seeds"].update((G, seeds[32 * k:32 * k + 32]) for k, G in enumerate(s.due(j, s.i)) if len(seeds) >= 32 * k + 32)
        o.update(turn="commits", cms=cms, sid=H("view", o["did"], cms))
        return dict(coin=o["coin"], same={j: s.same(o, s.i, j, kem) for j, kem in got.items()})

    def label(s, use): return use if s.holds("labels apart") else dict(centre="noise", wide="mask").get(use, use)
    def stream(s, o, use, G, name=None): return rng_of(s.label(use), o["salt"], name or G, s.root(o, G))

    def carries(s, m, G):
        """With the rule dropped, two builds read it in two ways."""
        ramp = s.desc["row"][4] == "ramp"
        return s.i == (G[m % len(G)] if ramp == (s.holds("the carrier") or s.i % 2 == 1) else min(G))

    def draws(s, o):
        x, every = s.x_, range(1, s.N + 1)
        o["pieces"] = [(m, G, s.K.piece(s.stream(o, "piece", G, tuple(j for j in every if j not in G)), x)) for m, G in enumerate(holders(s.desc)) if s.i in G]
        o["estimates"] = {G: s.K.normal(s.stream(o, "noise", G), w) + sum(p for _, held, p in o["pieces"] if set(G) <= set(held))
                          for size, (w, _) in x["sizes"].items() if s.K.grid > 1 for G in combinations(every, size) if s.i in G}

    def active(s):
        N, _, _, Tp, kind, _ = s.desc["row"]
        return [A for A in combinations(range(1, N + 1), Tp) if s.i in A and (kind != "teams" or all(len(set(t) & set(A)) == 1 for t in s.desc["teams"])) and all(set(A) & set(G) for G in holders(s.desc))]

    def parts_of(s, o, A):
        """The share modulo q, and the rest as reals."""
        unit, x, count = s.K.grid if s.x_["gauss"] else 1, s.x_, lambda G: len(set(G) & set(A))
        share = sum(p % s.K.q * inv(s.K.q, unit * count(G)) % s.K.q for _, G, p in o["pieces"]) % s.K.q
        if s.K.grid == 1:
            return share, share
        D = lcm(*range(1, max(map(len, holders(s.desc))) + 1))
        acc = sum(x["sizes"][len(G)][1][count(G) - 1] * e for G, e in o["estimates"].items())
        return share, (sum((p / count(G) for _, G, p in o["pieces"]), np.zeros(s.K.n)) - ((D * acc + 2**19) >> 20) / D) / unit

    def contribution(s, o):
        K, x = s.K, s.x_
        p = sum((v for m, G, v in o["pieces"] if s.carries(m, G)), 0 * o["pieces"][0][2] if o["pieces"] else np.zeros(K.n, np.int64))
        o["p"], out = p, {}
        for use, n, bits in K.parts(x):
            m = K.q if use == "image" else 2**bits
            if use == "wide":
                o["psi"] = K.normal(s.stream(o, "centre", (s.i,)), x["w0"]) * s.holds("noise in the third part")
            v = p + o["psi"] if use == "wide" else p if use == "fraction" else K.image(o["A"], p % K.q * inv(K.q, K.grid if x["gauss"] else 1) % K.q)
            for j in s.others if s.holds("masks on " + dict(fraction="fractions", image="images", wide="the third part")[use]) else ():
                v = v + (1 if j > s.i else -1) * s.pair_mask(o, use, j, n, m)
            out[use] = v % m
        return out

    def pair_mask(s, o, use, j, n, m):
        g = s.stream(o, dict(image="mask").get(use, use), tuple(sorted((s.i, j))))
        if s.K.grid == 1:
            return obj([int(g.integers(m))])
        if s.holds("labels apart") or use == "fraction":
            return g.integers(m, size=n)
        size = 4 if use == "wide" else 3  # one stream for both, read at four bytes a value, or at three with rejection on 23 bits
        v = np.frombuffer(g.bytes(4 * 2816), np.uint8)[:size * 2816].reshape(-1, size).astype(np.int64) @ (1 << 8 * np.arange(size)) % 2**(32 if use == "wide" else 23)
        return v[v < m][:n]

    def bound(s): return [x for x in s.K.parts(s.x_) if x[0] != "wide" or s.holds("one commitment")]
    def cover(s, o, j, sd, size): return (y := flow(64 + size, "commit", o["sid"], j, sd))[:64], y[64:] if s.holds("pad") else bytes(size)

    def close(s, o, op):
        o["op"], o["sd"], raw = op, s.fresh(64), b"".join(s.K.pack(op[use], bits) for use, _, bits in s.bound())
        com, pad = s.cover(o, s.i, o["sd"], len(raw))
        o["sent"] = com, xor(raw, pad)
        return o["sent"]

    @step("h", "coins", "sames")
    def commits(s, h, coins, sames):
        o = s.run(h, "commits")
        s.need(count_of_coins=len(coins) == s.N, each_coin_opens=all(H("coin", o["did"], j, c) == cm for j, (c, cm) in enumerate(zip(coins, o["cms"]), 1)),
               same=all(sames.get(j) == s.same(o, j, s.i, o["out"][j]) for j in s.others))
        toss = flow(96, "toss", o["sid"], coins)
        o.update(rho=toss[:32], salt=toss[32:], A=s.K.expand(toss[:32]), turn="opens")
        s.draws(o)
        s.need(key_check=lambda: not s.active() or s.K.passes([s.parts_of(o, A)[1] for A in s.active()], s.desc["row"][3], s.x_))
        return s.close(o, s.contribution(o))

    @step("h", "listed")
    def opens_key(s, h, listed):
        o, size = s.run(h, "opens"), sum(-(-n * bits // 8) for _, n, bits in s.bound())
        s.need(count_of_commitments=len(listed) == s.N, length_of_cov=all(len(cov) == size for _, cov in listed), own_com=listed[s.i - 1][0] == o["sent"][0], own_cov=listed[s.i - 1][1] == o["sent"][1])
        o.update(turn="certify", listed=listed, lst=H("list", o["sid"], listed if s.holds("cov in lst") else [com for com, _ in listed]))
        return dict(sd=o["sd"], **({} if s.holds("one commitment") or not s.x_["w0"] else dict(wide=o["op"]["wide"])))

    def read(s, o, j, sd):
        (com, cov), out, at_ = o["listed"][j - 1], {}, 0
        true, pad = s.cover(o, j, sd, len(cov))
        raw = xor(cov, pad)
        for use, n, bits in s.bound():
            size = -(-n * bits // 8)
            out[use], at_ = s.K.unpack(raw[at_:at_ + size].ljust(size, b"\0"), n, bits), at_ + size
        return true == com, out

    def form_key(s, o, ops):
        K, zero = s.K, np.zeros(s.K.n, np.int64)
        phi = sum(op["fraction"] for op in ops) % 1024 if "fraction" in ops[0] else zero
        e = (sum(op["wide"] for op in ops) + 2**31) % 2**32 - 2**31 if s.x_["w0"] and K.grid > 1 else None
        shift = (phi * inv(K.q, K.grid) + (zero if e is None else (e - phi + 512) >> 10)) % K.q if K.grid > 1 else obj([0])
        return phi, e, shift, (sum(op["image"] for op in ops) - K.image(o["A"], shift)) % K.q

    @step("h", "sds", "wides?")
    def certify(s, h, sds, wides=None):
        o = s.run(h, "certify")
        s.need(count_of_strings=len(sds) == s.N and (wides is None or len(wides) == s.N))
        got = [s.read(o, j, sd) for j, sd in enumerate(sds, 1)]
        s.need(each_string_opens=all(ok for ok, _ in got), images_below_q=all(max(op["image"]) < s.K.q for _, op in got))
        ops = [op if wides is None or s.holds("one commitment") else dict(op, wide=w) for (_, op), w in zip(got, wides or sds)]
        phi, e, o["shift"], t = s.form_key(o, ops)
        record = dict(did=o["did"], sid=o["sid"], lst=o["lst"], salt=o["salt"], rho=o["rho"], phi=phi, t=t, e=e)
        kid = o["kid"] = s.name_of(record)
        o["string"] = dict(record=record, seeds=dict(o["seeds"]), tag=H("store", kid, s.i, o["seeds"]))
        if s.holds("store before the signature"):
            s.disk[kid] = o["string"]
        return dict(kid=kid, sig=s.net.sign(s.sk, "certify", kid, s.i if s.holds("place in a signature") else 0))

    def name_of(s, record): return H("id", {a: v for a, v in record.items() if a != "e" or s.holds("centre in the record")})
    def signed(s, kid, sigs): return len(sigs) == s.N and all(s.net.valid(vk, y, "certify", kid, j if s.holds("place in a signature") else 0) for j, (vk, y) in enumerate(zip(s.desc["vk"], sigs), 1))

    @step("kid", "sigs")
    def last_delivery(s, kid, sigs):
        s.disk.update({o["kid"]: o["string"] for o in s.gen.values() if o.get("kid") == kid and kid not in s.disk})
        base(s, kid in s.disk and (s.holds("last delivery from disk") or any(o.get("kid") == kid for o in s.gen.values())))
        s.need(kid_from_the_record=s.name_of(s.disk[kid]["record"]) == kid, each_signature=s.signed(kid, sigs), tag_of_the_store=s.disk[kid]["tag"] == H("store", kid, s.i, s.disk[kid]["seeds"]))
        s.disk[kid]["cert"] = sigs
        return True

    @step("record", "sigs")
    def take_key(s, record, sigs):
        """A verifier or coordinator, which holds the description."""
        sizes = [len(record[a]) if record[a] is not None else 0 for a in ("phi", "t", "e")]
        s.need(did_of_a_record=record["did"] == s.did, lengths_of_a_record=sizes == [s.K.n, s.K.m, s.K.n * bool(s.x_["w0"] and s.K.grid > 1)], signatures_at_a_verifier=s.signed(s.name_of(record), sigs))
        return True

    def restart(s): s.gen, s.pools, s.store, s.kept = {}, {}, None, {}

    @step("kid")
    def load(s, kid):
        base(s, kid in s.disk)
        x = s.disk[kid]
        s.need(did_at_a_start=x["record"]["did"] == s.did, kid_from_the_record=s.name_of(x["record"]) == kid, tag_of_the_store=x["tag"] == H("store", kid, s.i, x["seeds"]), a_certificate_stands="cert" in x)
        o = s.key_ = dict(x["record"], seeds=x["seeds"], A=s.K.expand(x["record"]["rho"]))
        s.draws(o)
        shift = (o["phi"] * inv(s.K.q, s.K.grid) + (0 if o["e"] is None else (o["e"] - o["phi"] + 512) >> 10)) % s.K.q
        s.store, s.kept = dict(kid=kid, desc=s.desc, pk=s.K.public(o["rho"], o["A"], o["t"], shift, s.x_), pair=False), {}
        return True

    def sigma(s, G):
        if G not in s.kept:
            s.kept[G] = H("sigma", s.store["kid"] if s.holds("kid in a seed") else 0, G, s.root(s.key_, G))
        return s.kept[G]

    def both(s, A): return s.kept.setdefault(("set", frozenset(A)), None) or s.kept.update({("set", frozenset(A)): s.parts_of(s.key_, A)}) or s.kept["set", frozenset(A)]
    def share(s, A): return s.both(A)[0]

    def rest(s, A):
        """A signer stops if its rest fails the key check."""
        s.need(Shape=lambda: s.K.passes([s.both(A)[1]], s.desc["row"][3], s.x_))
        return s.both(A)[1]


class Online(Keyed, Signer): pass
class Early(Keyed, Powered): pass


class Birth:
    """The coordinator of one key generation. edit(birth, stage, receiver, message) changes what it sends."""

    def __init__(b, K, edit=None): b.K, b.edit, b.got, b.h = K, edit or (lambda b, stage, i, m: m), {}, {}

    def ask(b, stage, make, who=None):
        out = b.got[stage] = {}
        for i in sorted(who or b.K, key=lambda i: b.K[i].corrupt):  # cheaters move last
            m = b.edit(b, stage, i, make(i))
            if m is not None and (y := getattr(b.K[i], stage)(**m)) is not None:
                out[i] = b.edit(b, stage + " sent", i, y)
        return out

    def o(b, i): return b.K[i].gen[b.h[i]]

    def go(b, until=None):
        """Gives the name of the key once all honest holders have loaded it."""
        K, row = b.K, lambda x, a=None: [x[j] if a is None else x[j][a] for j in sorted(b.K)]
        full = lambda stage, x: len(b.edit(b, stage + " all", 0, x)) == len(K) and stage != until
        one = b.ask("deals", lambda i: dict(did=K[i].did))
        b.h = {i: m["cm"] for i, m in one.items()}
        if not full("deals", one): return None
        two = b.ask("compare", lambda i: dict(h=b.h[i], cms=row(one, "cm"), parcels={j: m["parcels"][i] for j, m in one.items() if j != i}))
        if not full("compare", two): return None
        three = b.ask("commits", lambda i: dict(h=b.h[i], coins=row(two, "coin"), sames={j: m["same"][i] for j, m in two.items() if i in m["same"]}))
        if not full("commits", three): return None
        return b.finish(row(three), until)

    def finish(b, listed, until=None):
        K, row = b.K, lambda x, a: [x[j][a] for j in sorted(b.K)]
        full = lambda stage, x: len(b.edit(b, stage + " all", 0, x)) == len(K) and stage != until
        four = b.ask("opens_key", lambda i: dict(h=b.h[i], listed=listed))
        if not full("opens_key", four): return None
        five = b.ask("certify", lambda i: dict(h=b.h[i], sds=row(four, "sd"), **({"wides": row(four, "wide")} if all("wide" in m for m in four.values()) else {})))
        if not full("certify", five): return None
        b.ask("last_delivery", lambda i: dict(kid=five[i]["kid"], sigs=row(five, "sig")))
        good = [i for i in K if not K[i].corrupt]
        done = b.ask("load", lambda i: dict(kid=five[i]["kid"]))
        return five[good[0]]["kid"] if all(i in done for i in good) else None
