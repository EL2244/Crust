"""Hosts, a holder and a verifier for gyre_options_inputs.py, with the tests of Tables A to C in section 10 of proofs/gyre.md. Each step reads its message and the record of its host.

A test by need(), keeps() or part() has a name and a row. A test by base() has no name of its own and refuses as base. A dropped rule can still change what it compares, and in valid() and Holder.mask() a drop relaxes the test itself.
"""
import copy
import itertools

import numpy as np

from _gyre_twins import decode, field, lag, mul, p, root, vals
from _inputs_kit import H, Net, Party, Refused, flow, rising, step, wire, xor

n1 = n2 = 3
BITS, SPARE, LOW, ZERO, WEIGHTS = 4 * (n1 + n2), 2, 4, bytes(64), np.array([1, 2, 4, 1])
def matrix(rho, fault=0): return (vals(n2 * n1, "ExpandA", rho).reshape(n2, n1) + fault * np.eye(n2, n1, dtype=np.int64)) % p
def public(rho, t): return rho, tuple(int(x) >> LOW for x in t)
def at0(pts): return mul(lag(tuple(pts), (0,)), np.array(list(pts.values())))[0]
def passes(psi): return int(psi[0]) < p // 2
def sets(r): return list(itertools.combinations(range(1, r["N"] + 1), r["f"]))
def maker(r, U): return min(set(range(1, r["N"] + 1)) - set(U))
def weight(U, j): return int(lag((0, *U), (j,))[0][0])
def small(bits): return (bits.reshape(-1, 4) * WEIGHTS).sum(1) % p


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.seen, n.log = [], []

    def part(n, rule, x):
        """A part of an input, which all parties leave out if the rule is dropped."""
        n.met.add(rule)
        return None if rule in n.drop else x

    def keys(n, kind, sk): n.sks[flow(32, kind, sk)] = sk; return flow(32, kind, sk)
    def form(n, r): return n.part("form in strings", r["form"])
    def purpose(n, r): return H(n.form(r), "purpose", r["label"], r["src"], r["N"], r["T"], r["f"], r["vk"], "setting" in r["form"] and n.part("setting hashed", r["setting"]))
    def record(n, r): return H(n.form(r), "record", n.purpose(r), [ek for ek, _ in r["links"]])
    def task(n, t): return H(n.form(t["rec"]), "task", t["kind"], t["B"], t["W"], t["setting"], n.record(t["rec"]), t["name"], t["key"], t["new"] and n.record(t["new"]), t["holder"] and t["holder"][:2])
    def stream(n, K, ct, sid, V, i, j, tid, size): return vals(size, "give" if j else "give holder", K, ct, sid, V, i, j, tid)
    def masked(n, d, sid, V, key): return "masked bits", n.part("sid in d", sid), n.part("V in d", V), n.part("key in d", key), d
    def kappa(n, k, rec, U): return H("kappa", k, rec, U)
    def cover(n, K, ct, rec, U, i, l, kappa): return H("seed mask", K, ct, n.part("record in mask", rec), n.part("U in mask", U), i, l, n.part("hash in mask", kappa))
    def trial(n, fresh): return (b"import " if n.part("context of its own", 1) else b"application ") + fresh
    def link(n, seed, ek): return n.encaps(ek, H("link-coins", seed, ek))


class Host(Party):
    """A machine with its caller. source is "fresh", "open" (the adversary sees each draw), "again" (draws repeat after a start) or "stuck"."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.disk, s.source, s.gen, s.fault, s.crash = dict(at={}, notes={}, words=set(), secret=net.rng.bytes(64), whole=True, boots=0, left=[], took=set()), "fresh", net.rng.bytes(32), None, False
        s.start()

    def base(s, ok):
        if not (ok or s.corrupt):
            raise Refused("base")

    def start(s): s.mem, s.draws, s.raised = {}, 0, False

    def draw(s, use):
        s.draws += 1
        x = flow(64, s.gen, s.draws) if s.source == "again" else flow(64, s.gen) if s.source == "stuck" else s.net.rng.bytes(64)
        s.source == "open" and s.net.seen.append((s.name, use, x))
        return x

    def read(s): return copy.deepcopy(s.disk)
    def takes(s, option, form): return option in form or s.keeps(option + " binds the host") and option in s.disk["took"]
    def sign(s, e, *m): return s.net.sign(e["master"][:32], *m)

    # Words of the caller.
    @step("label", "src", "N", "T", "f", "form", "setting", "callers", "pk", "holder", "old")
    def note(s, label, **noted): s.disk["notes"].setdefault(label, dict(noted, keys={}))

    @step("label", "point")
    def born(s, label, point):
        d, x = s.disk, s.disk["notes"][label]
        s.base(label not in d["at"])
        master = s.draw("master")
        d["took"] |= {"hedge", "counter"} & set(x["form"])      # a host takes these options with the first label of its own that lists them
        if s.takes("hedge", x["form"]):
            s.need(secret_checked=d["whole"])
            s.keeps("bytes wiped") or d["left"].append(master)
            master = flow(64, "master", s.net.part("secret in master", d["secret"] if d["whole"] else ZERO), s.net.part("label in master", label), master)
            d["secret"] = flow(64, "next", d["secret"]) if s.keeps("secret replaced") else d["secret"]
        d["at"][label] = dict(master=master, point=point, vk=s.net.keys("sig", master[:32]), link=None, share=None, seeds={})
        return d["at"][label]["vk"]

    @step("label", "point", "vk", "frm", "key?")
    def learn(s, label, point, vk, frm, key=None):
        """frm is the caller at the other end of the authentic channel. The holder has the point 0."""
        x = s.disk["notes"][label]
        if point:
            s.base(x["callers"][point - 1] == frm)
        else:
            s.need(holder_caller=x["holder"] == frm, rho_of_key=key[0] == x["pk"][0], t_gives_t1=field(np.array(key[1]), n2) and public(*key)[1] == x["pk"][1])
            vk = vk, key
        x["keys"].setdefault(point, vk)

    def fields(s, label):
        x = s.disk["notes"][label]
        s.base(all(j in x["keys"] for j in range(not x["pk"], x["N"] + 1)))
        r = dict({k: x[k] for k in ("N", "T", "f", "form", "setting")}, label=label, vk=[x["keys"].get(j) for j in range(1, x["N"] + 1)])
        return dict(r, src=("import", H(x["keys"][0][1]), H(x["keys"][0][0])) if x["pk"] else x["src"])

    @step("label")
    def seed(s, label):
        e, r, n = s.disk["at"][label], s.fields(label), s.net
        if r["src"] and r["src"][0] == "import":
            s.need(key_at_no_point=s.disk["notes"][label]["keys"][0][0] not in r["vk"])
        if not e["link"]:
            e["link"] = flow(64, "link-seed", e["master"][32:], e["vk"], n.purpose(r), s.draw("link"))
            e["ek"] = n.keys("kem", H("kem", e["link"]))
        return e["ek"], s.sign(e, "link", n.purpose(r), e["ek"])

    def valid(s, r, rule=None):
        ok = all(s.net.valid(v, g, "link", s.net.purpose(r), ek) for v, (ek, g) in zip(r["vk"], r["links"], strict=True))
        s.base(1 <= r["f"] and 2 * r["f"] < r["T"] <= r["N"] == len(set(r["vk"])) == len({ek for ek, _ in r["links"]}) and (ok or rule and not s.keeps(rule)))

    def fits(s, t):
        """The tests on a task at a word, a join, a take and an erasure."""
        n, r, kind = s.net, t["rec"], t["kind"]
        for c in filter(None, (r, t["new"])):
            s.valid(c)
            "setting" in c["form"] and s.need(setting_in_task=c["setting"] == t["setting"])
        s.base(kind != "move" or t["new"]["src"] == ("move", t["name"], n.record(r)))
        s.base(kind != "make" or r["src"] is None)
        if kind == "import":
            vk, ek, sig = t["holder"]
            s.base(r["src"] == ("import", H(t["key"]), H(vk)))
            s.need(KEM_key_signed=n.valid(vk, sig, "link", n.purpose(r), ek), no_link_key=ek not in [x for x, _ in r["links"]])

    @step("kind", "t")
    def word(s, kind, t):
        s.fits(t)
        c = t["new"] or t["rec"]
        if t["kind"] != "sign":
            mine = s.fields(c["label"])
            s.base(all(c[k] == mine[k] for k in mine if k != "setting"))
            "setting" in c["form"] and s.need(setting_noted=c["setting"] == mine["setting"])
            t["kind"] == "import" and s.need(setting_of_an_import=t["setting"] == mine["setting"])
            s.base(kind != "take" or t["rec"]["form"] == s.disk["notes"][c["label"]]["old"])
        s.disk["words"].add((kind, s.net.task(t)))

    @step("rec", "name", "msg")
    def approve(s, rec, name, msg): s.disk["words"].add(("message", rec, name, msg))

    @step("r", "name", "fresh", "frm")
    def approve_test(s, r, name, fresh, frm):
        """The message that shows a holder that the group signs."""
        s.need(bytes_from_the_holder=s.disk["notes"][r["label"]]["holder"] == frm)
        s.disk["words"].add(("message", s.net.record(r), name, s.net.trial(fresh)))

    def entry(s, r):
        e = s.disk["at"].get(r["label"])
        if not (e and e["link"] and (r["vk"][e["point"] - 1], r["links"][e["point"] - 1][0]) == (e["vk"], e["ek"])):
            raise Refused("base")
        return e

    def erase(s, label):
        e = s.disk["at"][label]
        e["seeds"] and not s.keeps("shared seeds go") and s.disk["left"].append(e["seeds"])
        s.mem = {a: x for a, x in s.mem.items() if x.e is not e}
        s.disk["at"][label] = dict(master=None, link=None, share=None, seeds={}, point=e["point"])

    def store(h, e, **share):
        if e["share"] or not e["link"]:
            raise Refused("base")
        e["share"] = share
        h.mem = {a: x for a, x in h.mem.items() if h.corrupt or not (x.e is e and x.t["kind"] in ("make", "import"))}

    def gifts(s, t, e, sid, V, gifts, j, size, tid):
        n, old, vec = s.net, t["rec"], {}
        for i, (sums, sig, (ct, enc)) in gifts.items():
            if 1 <= i <= old["N"] and n.valid(old["vk"][i - 1], sig, "given", n.task(t), sid, V, sums) and sums[j] == H(ct, enc) and field(enc, size):
                vec[i] = (enc - n.stream(n.decaps(H("kem", e["link"]), ct), ct, sid, V, i, j, tid, size)) % p
        return vec

    def listing(s, t): return "seeds" in t["new" if s.net.part("form of the next record", 1) else "rec"]["form"]
    def acknowledged(s, name, t, digest): return "stored", name, s.net.record(t["new"]), s.listing(t) and s.net.part("list in an acknowledgement", digest)

    @step("t", "sid", "V", "gifts", "tid?", "hashes?")
    def take(s, t, sid, V, gifts, tid=None, hashes=None):
        n, e = s.net, s.entry(t["new"])
        s.fits(t)
        s.base(("take", n.task(t)) in s.disk["words"])
        mine = "gift" in t["rec"]["form"] and n.part("task in gift", n.task(t) if s.keeps("task formed") or not tid else tid) or None
        vec = s.gifts(t, e, sid, V, gifts, e["point"], n1, mine)
        good, name = decode(vec, t["rec"]["f"]), H("name", sid, V, t["key"])
        s.base(good)
        new, rec = t["new"], n.record(t["new"])
        if s.listing(t):
            s.base(sorted(hashes) == sets(new))
            mine = lambda U: n.kappa(e["seeds"][rec, U][0], rec, U) if s.keeps("hash formed at a store") else e["seeds"][rec, U][1]
            s.need(seeds_before_a_store=all((rec, U) in e["seeds"] and s.disk.get("torn") != U and mine(U) == hashes[U] for U in hashes if e["point"] not in U))
        s.store(e, name=name, rec=rec, key=t["key"], setting=t["setting"], s=at0({i: vec[i] for i in good or vec}), hashes=hashes and n.part("list stored", hashes))
        return s.sign(e, *s.acknowledged(name, t, H(hashes)))

    @step("r", "name")
    def show_list(s, r, name):
        held = s.entry(r)["share"]
        s.base(held and held["name"] == name)
        return held and held["hashes"]

    @step("t", "sid", "V", "gifts", "acks", "lists")
    def proof(s, t, sid, V, gifts, acks, lists):
        """lists holds the digest of a list for each acknowledgement."""
        n, old, new = s.net, t["rec"], t["new"]
        s.fits(t)
        e = s.entry(old)
        s.base(sum(1 <= i <= old["N"] and n.valid(old["vk"][i - 1], g[1], "given", n.task(t), sid, V, g[0]) for i, g in gifts.items()) > old["f"] and (not e["share"] or e["share"]["name"] == t["name"])
               and all(n.valid(v, acks.get(j), *s.acknowledged(H("name", sid, V, t["key"]), t, lists.get(j))) for j, v in enumerate(new["vk"], 1)))
        s.listing(t) and s.need(one_list=len(set(lists.values())) == 1)
        s.corrupt or s.erase(old["label"])

    # Table C.
    def handing(s, t, which):
        r = t[which]
        s.need(word_to_hand=lambda: ("join" if which == "rec" else "take", s.net.task(t)) in s.disk["words"])
        s.valid(r, "records at a handing")
        return r, s.entry(r), s.net.record(r)

    def own(s, e, rec, U): return H("shared seed", s.net.part("link seed in seed", e["link"]), s.net.part("record in seed", rec), s.net.part("U in seed", U))

    @step("t", "which", "sets?", "to?")
    def hand(s, t, which, sets=None, to=None):
        (r, e, rec), n, out = s.handing(t, which), s.net, {}
        i = e["point"]
        for U in sets if sets and not s.keeps("least maker") else [U for U in globals()["sets"](r) if maker(r, U) == i]:
            k = s.own(e, rec, U)
            kappa, parcels = n.kappa(k, rec, U), {}
            for l in to if to and not s.keeps("receivers outside U") else set(range(1, r["N"] + 1)) - set(U) - {i}:
                ct, K = n.link(e["link"], r["links"][l - 1][0])
                parcels[l] = ct, xor(k, n.cover(K, ct, rec, U, i, l, kappa))
            sums = {l: H(x) for l, x in parcels.items()}
            e["seeds"][rec, U] = k, kappa
            out[U] = dict(kappa=kappa, sums=sums, sig=s.sign(e, "handed", rec, U, kappa, sums), parcels=parcels)
        return out

    @step("t", "which", "U", "kappa", "sums", "sig", "parcel", "frm?")
    def handed(s, t, which, U, kappa, sums, sig, parcel, frm=None):
        (r, e, rec), n = s.handing(t, which), s.net
        l, i = e["point"], frm if frm and not s.keeps("maker formed") else maker(r, U)
        s.base(U in sets(r) and l not in U)
        s.need(first_stands=(rec, U) not in e["seeds"], maker_signed=n.valid(r["vk"][i - 1], sig, "handed", rec, U, kappa, sums) and sums.get(l) == H(parcel))
        k = xor(parcel[1], n.cover(n.decaps(H("kem", e["link"]), parcel[0]), parcel[0], rec, U, i, l, kappa))
        s.need(hash_at_take=n.kappa(k, rec, U) == kappa)
        e["seeds"][rec, U] = k, kappa
        return True


class Holder(Host):
    """The holder of a stock key. beside is the member's host of the same operator."""

    def __init__(s, net, name, corrupt=False, beside=None):
        super().__init__(net, name, corrupt)
        rho, key = net.rng.bytes(32), net.rng.integers(-4, 5, n1 + n2)
        s.disk["stock"], s.beside = dict(rho=rho, s=key, t=tuple(map(int, (mul(matrix(rho), key[:n1] % p) + key[n1:]) % p))), beside

    def key(s): return s.disk["stock"]["rho"], s.disk["stock"]["t"]

    @step("label")
    def own_key(s, label):
        """A word of the caller. Gives the identity key, rho and t."""
        noted = s.disk["notes"][label]["setting"]
        s.need(one_setting=s.disk.setdefault("setting", noted) == noted)
        s.born(label=label, point=0)
        e = s.disk["at"][label]
        if s.beside and not s.keeps("own master seed"):
            e.update({k: s.beside.disk["at"][label][k] for k in ("master", "vk")})
        s.disk["notes"][label]["keys"][0] = e["vk"], s.key()
        return e["vk"], s.key()

    @step("label")
    def own_seed(s, label):
        out, e = s.seed(label=label), s.disk["at"][label]
        if out and s.beside and not s.keeps("own link seed"):
            e.update({k: s.beside.disk["at"][label][k] for k in ("link", "ek")})
            out = e["ek"], s.sign(e, "link", s.net.purpose(s.fields(label)), e["ek"])
        return out

    def mine(s, t):
        e = s.disk["at"].get(t["rec"]["label"])
        if not (e and e["link"] and s.disk["stock"]):
            raise Refused("base")
        s.need(task_approved=("hold", s.net.task(t)) in s.disk["words"], own_KEM_key=t["holder"][:2] == (e["vk"], e["ek"]))
        return e

    @step("t", "sid", "V", "gifts")
    def mask(s, t, sid, V, gifts):
        e, f = s.mine(t), t["rec"]["f"]
        vec = s.gifts(t, e, sid, V, gifts, 0, BITS, "gift" in t["rec"]["form"] and s.net.part("task in gift", s.net.task(t)) or None)
        good = decode(vec, f) if s.keeps("2f + 1 at the holder") or len(vec) > 2 * f else len(vec) > f and list(vec)
        s.base(good)
        r = at0({i: vec[i] for i in good})
        s.need(bits_at_the_holder=bool((r < 2).all()))
        key = s.disk["stock"]["s"]
        s.need(stock_key_tested=bool((abs(key) <= 4).all()) and H((t["key"][0], tuple(map(int, (mul(matrix(t["key"][0]), key[:n1] % p) + key[n1:]) % p)))) == t["rec"]["src"][1])
        v = key + 4
        top = v == 8 if s.keeps("one writing") else (v == 8) | (v > 0) & (s.net.rng.integers(0, 2, len(v)) == 1)
        b = np.stack([(v - top) & 1, (v - top) >> 1 & 1, (v - top) >> 2, top.astype(int)], 1).reshape(-1)
        d = (b + r - 2 * b * r) % p
        s.keeps("bits go") or s.disk["left"].append(r)
        return d, s.sign(e, *s.net.masked(d, sid, V, s.key()))

    @step("label")
    def challenge(s, label):
        e = s.disk["at"][label]
        return e.setdefault("fresh", s.draw("message")[:32] if s.keeps("fresh bytes") else bytes(32))

    @step("t", "certs", "msg", "signed", "keys?")
    def finish(s, t, certs, msg, signed, keys=None):
        """certs lists point, name and signature. signed stands for the stock verifier's word on the message."""
        e, r, n = s.mine(t), t["rec"], s.net
        vk = keys if keys and not s.keeps("keys of the record") else r["vk"]
        good = [(j, name) for j, name, g in certs if 1 <= j <= len(vk) and n.valid(vk[j - 1], g, "certificate", n.task(t), public(*s.key()), name)]
        good = set(good) if s.keeps("distinct points") else good
        most = max([sum(x == name or not s.keeps("one name") for _, x in good) for _, name in good] + [0])
        told = ("few", r["label"]) in s.disk["words"] or not s.keeps("word on N")
        s.need(holders_counted=most >= (min(r["T"] + r["f"], r["N"]) if told else r["T"] + r["f"]), group_signed=signed == H("stock", public(*s.key()), msg) and msg == n.trial(e.get("fresh", b"")))
        s.disk["stock"] = None
        [s.drop(label, "seeds go") for label in list(s.disk["at"]) if label == r["label"] or s.keeps("other imports go")]
        return True

    def drop(s, label, rule):
        e = s.disk["at"][label]
        s.keeps(rule) or s.disk["left"].append(e["link"])
        s.keeps("master seed goes") or s.disk["left"].append(e["master"])
        s.erase(label)

    @step("label")
    def few(s, label):
        """The caller's word that at most N - T parties are corrupt."""
        s.disk["words"].add(("few", label))

    @step("label")
    def stop(s, label): s.keeps("stop erases") and s.drop(label, "stop erases")


class Verifier(Party):
    """It knows a committee and asks for a key generation."""

    def __init__(s, net, known): super().__init__(net, "verifier"); s.known = known

    @step("t", "pk", "name", "certs")
    def trust(s, t, pk, name, certs):
        r, n = t["rec"], s.net
        if any(r[x] != s.known[x] for x in ("label", "N", "T", "f", "vk", "form")) or sum(1 <= j <= r["N"] and n.valid(r["vk"][j - 1], g, "certificate", n.task(t), pk, name) for j, g in certs.items()) <= r["f"]:
            raise Refused("base")
        s.need(verifier_kind=t["kind"] == "make", verifier_purpose=r["src"] is None)
        return True
