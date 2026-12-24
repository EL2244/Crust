"""The holder of sets_machinery_inputs.py: Table A of proofs/other-sets-machinery.md, on ideal hashes, KEMs and signatures.

Link keys, pair keys, values, strings, seeds of sets and MACs have the lengths of the column. Digests, and the keys of KEMs and signatures, have 32 bytes.
A value counts as known to the attacker once it was sent in the clear, handed over or read, or once all secret inputs of the call that forms it are known.
A pad and the value under it give each other, and the receiver of a ciphertext reads its coins.
"""
import functools
from collections import Counter
from itertools import combinations

from _inputs_kit import H, Net, Party, Refused, flow, rising, step, xor

COL = {"lean": (26, 20, 64), "spec": (32, 32, 64), "large": (36, 32, 72), "fourth": (36, 36, 80)}      # bytes of a key, of a MAC and of the fresh secret that start() draws
PAIRS = {(44, "lean"), (44, "spec"), (65, "spec"), (87, "large"), (87, "fourth")}
SETUP = "seed-engine/setup"


def four(st=87, col="large", relays=True, auth=None, two=False, hs=(), streams="keccak"): return (st, col, (relays, auth, two, tuple(hs)), streams)
def lo(a, b): return (min(a, b), max(a, b))
def near(j, a, b): return a if (a + b + j) % 2 == 0 else b
def far(lst, j, v): return [p for p in combinations(lst, 2) if j not in p and v in p and near(j, *p) != v]
def schemes(form): return (1, 2) if form[2] else (1,)


def leaves(x):
    if isinstance(x, dict):
        return leaves(list(x.values()))
    return [x] if isinstance(x, bytes) else [z for y in x for z in leaves(y)] if isinstance(x, (list, tuple, set)) else []


class World(Net):
    """hand(scheme, sender, receiver) says which ciphertexts between honest holders the attacker breaks: it gets their coins."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.hand, n.formed, n.bytes = (lambda x, j, l: False), [], None

    def law(n, rule):
        """A rule on how a value is formed. All parties form it alike."""
        n.met.add(rule)
        return rule not in n.drop

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        n.rule((n.sks[ek], ct), coins)                                           # the receiver reads the coins
        return ct, ss

    def mix(n, size, label, public, secrets):
        out = flow(size, label, public, secrets)
        n.rule([x for x in secrets if x], out)
        return out

    def cover(n, value, pad):
        """value under pad. The result is public, so each of the two gives the other."""
        n.rule((pad,), value), n.rule((value,), pad)
        return xor(value, pad)

    def know(n, x):
        """What the attacker can put where x is due."""
        if x in n.close():
            return x
        n.tell(y := n.rng.bytes(len(x)))
        return y

    def digest(n, lst, ent):
        part = lambda e: (e["ek"].get(1), n.law("digest: second keys") and e["ek"].get(2), n.law("digest: keys for signing") and e["vk"], n.law("digest: keys of links") and e["link"],
                          n.law("digest: ciphertexts") and
                          [(x, l, d) for (x, l), d in sorted(e["cd"].items()) if l in lst])
        return H("holders", [(j, part(ent[j])) for j in lst])


def ends(f):
    """A refusal ends the run."""
    @functools.wraps(f)
    def run(s, **m):
        try:
            s.base(s.run is not None and s.run["next"] == f.__name__)
            return f(s, **m)
        except Refused:
            s.end(s.keeps("erase at a stop"))
            raise
    return run


class Holder(Party):
    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.run, s.left, s.link = j, None, [], net.pair("sig")[1]
        s.disk = dict(seed={}, kept={}, string={}, stored={}, keys={}, admitted=set())

    def base(s, ok):
        if not (ok or s.corrupt):
            raise Refused("base")

    def pk(s, kind, sk):
        s.net.sks[flow(32, kind, sk)] = sk
        return flow(32, kind, sk)

    def fit(s, four):
        st, col, (relays, auth, two, hs), streams = four
        s.need(pair=(st, col) in PAIRS, plain_AES=st != 87 or streams != "aes", lasting_with_relays=relays or auth != "lasting")
        s.base(rising(hs) and (col in ("large", "fourth") or not relays) and (relays or not (auth == "signed" or two)) and (st != 65 or not (hs or auth))
               and not (auth == "dealt" and (relays or hs)))

    def reads(s, four):
        """Row 30. If dealt is no form of its own, the four of a deal are those of the set-up as specified."""
        return four if four[2][1] != "dealt" or s.net.law("dealt is a form") else four[:2] + ((False, None, False, ()), four[3])

    def encaps(s, x, l, ek, coin):
        if s.corrupt or s.net.hand(x, s.j, l):
            s.net.tell(coin)
        return s.net.encaps(ek, coin)

    def coin(s, x, public, fresh, seed=True):
        n, D = s.net, s.disk
        own = D["seed"][x if n.law("coin on its own seed") else 1]
        return n.mix(32, "coin", (n.law("coin label") and x, public), (own if seed else b"", fresh))

    @step("four", "link")
    def take(s, four, link):                                                     # rows 1 to 3
        s.fit(four := s.reads(four))
        D = s.disk
        D["link"] = link
        s.base("three" not in D)
        if four[2][1] == "dealt":
            D["three"], D["sig"] = four[:3], None
            return s.entry()
        D["seed"][1], D["sig"], D["three"] = s.fresh(), s.fresh() if four[2][1] == "signed" else None, four[:3]
        if four[2][2]:
            D["seed"][2] = s.fresh() if s.keeps("own seed") else s.net.F(D["seed"][1], "second")
        return s.entry()

    def entry(s):
        D = s.disk
        return dict(ek={x: s.pk("kem", k) for x, k in D["seed"].items()}, vk=D["sig"] and s.pk("sig", D["sig"]), cd={},
                    link=D["link"] if D["three"][2][3] or D["three"][2][1] == "dealt" else None)

    @step("keys")
    def lasting(s, keys):                                                        # row 4
        n, out, fresh = s.net, {}, s.net.bytes or s.fresh(72)
        s.base(len(set(keys.values())) == len(keys))
        for (x, l), ek in keys.items():
            if (x, l, ek) not in s.disk["kept"]:
                s.disk["kept"][x, l, ek] = s.encaps(x, l, ek, s.coin(x, (s.j, l, n.law("coin holds the key") and ek), fresh, n.law("coin holds the seed")))
            out[x, l] = s.disk["kept"][x, l, ek][0]
        return out

    def slot(s, l, e): return (s.j, l, s.net.law("string filed under the ML-KEM key") and e["ek"][1], s.net.law("string filed under the link") and e["link"])

    @step("other", "entry")
    def draw(s, other, entry):                                                   # row 5, at the lower end
        k, D = COL[s.disk["three"][1]][0], s.disk
        s.base(s.j < other)
        new = s.fresh(k) if s.keeps("string for one pair") else D.setdefault("one", s.fresh(k))
        return D["string"].setdefault(s.slot(other, entry), new if s.keeps("string fresh") else s.net.mix(k, "a phrase", (s.j, other), ()))

    @step("other", "entry", "string")
    def carry(s, other, entry, string):                                          # row 5, at the upper end
        s.base(s.j > other and len(string) == COL[s.disk["three"][1]][0])
        s.disk["string"].setdefault(s.slot(other, entry), string)
        return True

    @step("kid", "four", "numbers", "digests")
    def profile(s, kid, four, numbers, digests):                                 # rows 1 and 2, and the digests of row 23
        s.fit(four := s.reads(four))
        s.need(cap_of_the_profile=numbers <= 4)
        s.disk["keys"][kid] = dict(four=four, numbers=numbers, digests=digests)
        return True

    @step("terms", "salt", "k", "seeds", "own", "ent")
    def dealt(s, terms, salt, k, seeds, own, ent):                               # row 30. own holds the terms of its caller's record.
        s.fit(terms["four"])
        s.base(terms == own and terms["four"][2][1] == "dealt" and s.net.digest(terms["list"], ent) == terms["digest"] and ent[s.j] == s.entry())
        name = H("dealt", terms, salt)
        s.disk["stored"][name] = dict(four=s.reads(terms["four"]), digest=terms["digest"], list=terms["list"], k=k, seeds=seeds, ent=ent, run=None)
        return name

    def counted(s, form, lst, f): return not form[3] or len(set(form[3]) & set(lst)) > f

    @step("terms", "ent", "cts")
    def start(s, terms, ent, cts):                                               # rows 7 to 11
        n, D, j, lst, (st, col, form, _) = s.net, s.disk, s.j, terms["list"], terms["four"]
        others, mine = [l for l in lst if l != j], s.entry()
        s.fit(terms["four"])
        s.need(kept_form=terms["four"][:3] == D["three"])
        if not D["seed"]:                                                        # with a dealer nobody has made ML-KEM keys
            raise Refused("base")
        s.base(j in lst and set(ent) == set(lst) and 0 <= terms["f"] and len(lst) > 2 * terms["f"] and all(len({ent[l]["ek"][x] for l in lst}) == len(lst) for x in schemes(form)) and all(ent[j]["ek"][x] == mine["ek"][x] for x in schemes(form))
               and ent[j]["link"] == mine["link"])
        kept = lambda x, l: D["kept"].get((x, l, ent[l]["ek"][x]), (b"", b""))
        last = [(x, l) for x in schemes(form) for l in others] if form[1] == "lasting" else []
        s.need(digest=n.digest(lst, ent) == terms["digest"], own_key_for_signing=form[1] != "signed" or ent[j]["vk"] == mine["vk"],
               own_ciphertexts=all(H("ct", kept(x, l)[0]) == ent[j]["cd"][x, l] for x, l in last),
               ciphertexts_toward_it=all(H("ct", cts.get(p)) == ent[p[1]]["cd"][p[0], j] for p in last))
        sent = {p: s.own(p, ent) for p in last}
        has = [l for l in others if {j, l} & set(form[3])]
        held = {l: s.string(l, ent[l]) for l in has}
        s.need(string_held=all(held.values()), strings_at_f_and_one=terms["kind"] == "pairs" or not form[0] or s.counted(form, lst, terms["f"]),
               strings_at_all_pairs=form[0] or not form[3] or len(set(lst) - set(form[3])) <= 1)
        s.end(True)
        s.run = dict(terms=terms, ent=ent, next="named", s=s.fresh(COL[col][2]), got=dict(cts) if last else {}, sent=sent, held=held, others=others, coins=[])
        return H("salt", s.run["s"])

    # It finds the secret of an own lasting ciphertext by the digest that the record gives at the place. The test of row 9 makes this the one under l and the key of l.
    def own(s, p, ent): return next((v for v in s.disk["kept"].values() if H("ct", v[0]) == ent[s.j]["cd"][p]), (b"", b""))
    def string(s, l, e): return s.disk["string"].get(s.slot(l, e), b"")
    def decaps(s, x, ct): return s.net.decaps(s.disk["seed"][x], ct)
    def signed(s, j, name, digs): return (SETUP, s.net.law("signature names the run") and name, j, [digs[x] for x in sorted(digs) if x == 1 or s.net.law("signature on both schemes")])

    @step("salts")
    @ends
    def named(s, salts):                                                         # rows 12 and 13
        n, r, j = s.net, s.run, s.j
        t, form = r["terms"], r["terms"]["four"][2]
        s.base(set(salts) == set(t["list"]) and salts[j] == H("salt", r["s"]))
        r["name"] = s.name_of(t, salts)
        if t["kind"] == "joined":
            del r["s"]
            return s.seeds()
        if form[1] != "lasting":
            for x in schemes(form):
                for l in r["others"]:
                    r["coins"].append(s.coin(x, (r["name"], j, l), r["s"]))
                    r["sent"][x, l] = s.encaps(x, l, r["ent"][l]["ek"][x], r["coins"][-1])
        del r["s"]
        r["next"] = "one"
        fresh = {p: v[0] for p, v in r["sent"].items()} if form[1] != "lasting" else {}
        digs = {x: {l: H("ct", fresh[x, l]) for l in r["others"]} for x in schemes(form)} if form[1] == "signed" else {}
        return dict(cts=fresh, digs=digs, sig=n.sign(s.disk["sig"], *s.signed(j, r["name"], digs)) if digs else None)

    def name_of(s, t, salts):
        keys = [(e["ek"], e["vk"], e["link"]) for l in t["list"] for e in [s.run["ent"][l]]]
        return H("name", t if s.net.law("name holds the terms") else t["list"], s.net.law("name holds the keys") and keys, [salts[l] for l in t["list"]])

    def true(s, digs, sigs):
        r, j = s.run, s.j
        at = lambda l: {x: digs[l][x] | ({j: H("ct", r["got"][x, l])} if s.keeps("own digest in the list") else {}) for x in digs[l]}
        return all(s.net.valid(r["ent"][l]["vk"], sigs[l], *s.signed(l, r["name"], at(l))) for l in r["others"])

    def label(s, word, *a): return (word, s.net.law("labels name the run") and s.run["name"]) + a
    def value(s, lam, j, p): return s.net.F(lam, *s.label("relay", j, *(p if s.net.law("value names the pair") else (near(j, *p),))), size=s.k)
    def pad(s, lam, j, v, i): return s.net.F(lam, *s.label("relay-send", *((j, v) if s.net.law("pad names the direction") else lo(j, v)), i), size=s.k)
    def mac(s, lam, j, v, body): return s.net.F(lam, *s.label("relay-mac", *((j, v) if s.net.law("MAC names the direction") else lo(j, v)), H("list", body)), size=COL[s.run["terms"]["four"][1]][1])
    k = property(lambda s: COL[s.run["terms"]["four"][1]][0])

    @step("cts", "digs", "sigs")
    @ends
    def one(s, cts, digs, sigs):                                                 # rows 14 to 17. digs may hold a copy at the own place, which is dropped.
        n, r, j = s.net, s.run, s.j
        form, want = r["terms"]["four"][2], {(x, l) for x in schemes(r["terms"]["four"][2]) for l in r["others"]}
        if form[1] == "lasting":
            s.need(no_ciphertexts_if_lasting=not cts)
        r["got"] |= cts
        s.base(set(r["got"]) == want)
        r["got"] = {p: r["got"].get(p, b"") for p in want}
        r["late"] = form[1] == "signed" and (digs, sigs)
        if r["late"] and s.keeps("signatures first"):
            s.need(signatures=lambda: s.true(*r.pop("late")))
        r["e"], r["lam"] = {p: s.decaps(p[0], c) for p, c in r["got"].items()}, {}
        for l in r["others"]:
            both = lambda mine, theirs: [v for x in schemes(form) for v in ((mine(x), theirs(x)) if j < l else (theirs(x), mine(x)))]
            cs, es = both(lambda x: r["sent"][x, l][0], lambda x: r["got"][x, l]), both(lambda x: r["sent"][x, l][1], lambda x: r["e"][x, l])
            es = es if n.law("both secrets") else es[::2]
            r["lam"][l] = n.mix(s.k, "link", (n.law("link names the run") and r["name"], lo(j, l), form[0] and n.law("link holds ciphertexts") and cs),
                                es + [r["held"].get(l, b"") if n.law("link holds the string") else b""])
        if not form[0]:
            return s.formed(dict(r["lam"]))
        r["next"], out = "two", {}
        for v in r["others"]:
            body = [n.cover(s.value(r["lam"][near(j, *p)], j, p), s.pad(r["lam"][v], j, v, i)) for i, p in enumerate(far(r["terms"]["list"], j, v))]
            out[v] = (body, s.mac(r["lam"][v], j, v, body))
        return out

    @step("parts")
    @ends
    def two(s, parts):                                                           # rows 18 to 20
        n, r, v = s.net, s.run, s.j
        lst = r["terms"]["list"]
        if r.get("late"):
            s.need(signatures=lambda: s.true(*r["late"]))
        s.need(all_parts=set(parts) == set(r["others"]), count=lambda: all(len(b) == len(far(lst, j, v)) for j, (b, _) in parts.items()),
               MAC=lambda: all(m == s.mac(r["lam"][j], j, v, b) for j, (b, m) in parts.items()))
        val = r["val"] = {}
        for j in r["others"]:
            for i, (p, c) in enumerate(zip(far(lst, j, v), parts.get(j, ([], 0))[0])):
                val[p, j] = xor(c, pad := s.pad(r["lam"][j], j, v, i))
                n.cover(val[p, j], pad)
            val |= {(p, j): s.value(r["lam"][j], j, p) for p in combinations(lst, 2) if v in p and j not in p and near(j, *p) == v}
        keys = {}
        for l in r["others"]:
            p = lo(v, l)
            fields = [n.F(r["lam"][l], *s.label("direct", *p), size=s.k)] + [val.get((p, j), b"") for j in lst if j not in p]
            if not n.law("a field for each value"):
                odd = [x for x, c in Counter(fields).items() if x and c % 2]
                fields = [functools.reduce(xor, odd, bytes(s.k))]
                n.rule(odd, fields[0])
            keys[l] = n.mix(s.k, "pair", (r["name"], p), fields)
        return s.formed(keys)

    def formed(s, keys):
        r = s.run
        s.net.formed += [(s, l, k, r["terms"]["four"]) for l, k in keys.items()]
        for rule, fields in (("erase secrets", ("e", "sent")), ("erase link keys", ("lam",)), ("erase values", ("val",)), ("erase coins", ("coins",))):
            gone = [r.pop(x, None) for x in fields]
            s.left += [] if s.keeps(rule) else leaves(gone)
        r["k"], r["held"] = keys, {}
        if r["terms"]["kind"] != "pairs":
            return s.seeds()
        r["next"], r["seeds"] = "store", {}
        return {l: s.echoed(s.j, l) for l in r["others"]}

    def makers(s):
        t = s.run["terms"]
        for U in combinations(t["list"], t["f"]):
            rest = [j for j in t["list"] if j not in U]
            if s.j in rest:
                yield U, rest[sum(U) % len(rest)], rest[(sum(U) + 1) % len(rest)], rest

    def seeds(s):                                                                # row 21: steps 3 to 5 of the base
        n, r, j = s.net, s.run, s.j
        r["next"], r["seeds"], out = "echo", {}, {l: {} for l in r["others"]}
        for U, a, b, rest in s.makers():
            if j in (a, b):
                r["seeds"][U] = n.F(r["k"][a + b - j], "key", r["name"], U, size=s.k)
            for v in rest if j == a else ():
                if v not in (a, b):
                    out[v][U] = n.cover(r["seeds"][U], n.F(r["k"][v], "send", r["name"], U, j, v, size=s.k))
        return out

    def echoed(s, a, b):
        r = s.run
        both = [H("seed", k, r["name"], U) for U, k in sorted(r["seeds"].items()) if a not in U and b not in U]
        return s.net.F(r["k"][a + b - s.j], "echo", r["name"], a, b, H(both), size=COL[r["terms"]["four"][1]][1])

    @step("parts")
    @ends
    def echo(s, parts):
        n, r, j = s.net, s.run, s.j
        for U, a, b, _ in s.makers():
            if j not in (a, b):
                s.base(U in parts.get(a, {}))
                r["seeds"][U] = xor(parts.get(a, {}).get(U, bytes(s.k)), pad := n.F(r["k"][a], "send", r["name"], U, a, j, size=s.k))
                n.cover(r["seeds"][U], pad)
        r["next"] = "store"
        return {l: s.echoed(j, l) for l in r["others"]}

    @step("parts")
    @ends
    def store(s, parts):
        r, t = s.run, s.run["terms"]
        s.base(all(parts.get(l) == s.echoed(l, s.j) for l in r["others"]))
        s.disk["stored"][r["name"]] = dict(four=t["four"], digest=t["digest"], list=t["list"], k=r["k"], seeds=r["seeds"], ent=r["ent"], run=t.get("run"))
        s.run = None
        return r["name"]

    @step("terms", "ent")
    def join(s, terms, ent):                                                     # row 22
        on, lst, form = s.disk["stored"].get(terms["run"]), terms["list"], terms["four"][2]
        s.fit(terms["four"])
        s.need(kept_form=terms["four"][:3] == s.disk["three"])                   # row 8 again
        s.need(digest_at_a_join=s.net.digest(lst, ent) == terms["digest"])
        s.base(on and len(lst) > 2 * terms["f"] and all(l in on["list"] and on["ent"][l]["ek"].get(1) == ent[l]["ek"].get(1) for l in lst))
        part = lambda e: (e["ek"], e["vk"], e["link"], {p: d for p, d in e["cd"].items() if p[1] in lst})
        s.need(run_at_a_join=on["four"] == terms["four"], entries_of_the_run=all(part(on["ent"][l]) == part(ent[l]) for l in lst),
               strings_at_a_join=not form[0] or s.counted(form, lst if s.keeps("strings among holders") else on["list"], terms["f"]))
        s.end(True)
        others = [l for l in lst if l != s.j]
        s.run = dict(terms=terms, ent=ent, next="named", s=s.fresh(64), others=others, k={l: on["k"][l] for l in others})
        return H("salt", s.run["s"])

    @step("kid", "name")
    def admit(s, kid, name):                                                     # row 23
        key, su = s.disk["keys"].get(kid), s.disk["stored"].get(name)
        s.base(key and su and su["seeds"])
        s.need(digest_at_admission=su["digest"] in key["digests"])
        run = s.disk["stored"].get(su["run"], su)
        s.need(admit=su["four"] == key["four"], run_at_admission=not su["run"] or run["four"] == key["four"])
        s.disk["admitted"].add((kid, name))
        return True

    @step("kid")
    def report(s, kid):                                                          # row 24
        names = [name for k, name in s.disk["admitted"] if k == kid]
        s.base(names)
        su = s.disk["stored"][names[0]]
        return dict(kid=kid, name=names[0], four=su["four"], run=s.disk["stored"].get(su["run"], su)["four"], digest=su["digest"])

    def end(s, erase):                                                           # row 27
        s.left += [] if erase else leaves({k: v for k, v in (s.run or {}).items() if k != "ent"})
        s.run = None

    def restart(s):                                                              # row 28
        s.run, s.left = None, []
        for su in s.disk["stored"].values() if not s.net.law("stored form holds the four") else ():
            su["four"] = None
        if s.keeps("a load needs the four"):
            s.disk["stored"] = {name: su for name, su in s.disk["stored"].items() if su["four"]}

    def move(s):                                                                 # row 29
        D = s.disk
        s.end(s.keeps("a move ends runs"))
        for rule, part in (("erase kept secrets", D["kept"]), ("erase strings", D["string"]), ("erase the second seed", D["seed"].get(2))):
            s.left += [] if s.keeps(rule) else leaves(part)
        s.old, s.disk = D, {}

    def read(s): s.net.tell(*leaves([s.left, s.disk, s.run and {k: v for k, v in s.run.items() if k != "ent"}]))


class Puppet(Holder):
    """The attacker in the place of an honest holder. It holds what it has learned of this holder's secrets, and keys of its own where a list names them."""

    def __init__(s, real):
        super().__init__(real.net, real.j, True)
        s.real, s.D = real, getattr(real, "old", real.disk)
        s.disk |= dict(seed={x: s.fresh() for x in (1, 2)}, sig=s.fresh(), three=s.D["three"], link=s.link)

    def own(s, p, ent):
        mine = super().own(p, ent)
        theirs = next((v for v in s.D["kept"].values() if H("ct", v[0]) == ent[s.j]["cd"][p]), None)
        return mine if mine[0] or not theirs else (theirs[0], s.net.know(theirs[1]))

    def string(s, l, e):
        x = s.disk["string"].get(l) or s.D["string"].get(s.slot(l, e), b"")
        return x and s.net.know(x)

    def decaps(s, x, ct):
        return s.net.know(next((e for (_, c), e in s.net.kem.items() if c == ct), bytes(32)))      # the secret that the sender holds


class Outsider(Party):
    def __init__(s, net, lst, four, digest):
        super().__init__(net, "outsider")
        s.lst, s.four, s.digest = lst, four, digest

    @step("reports")
    def publish(s, reports):                                                     # row 25
        if set(reports) != set(s.lst) or None in reports.values() or len({(r["kid"], r["name"]) for r in reports.values()}) != 1 or any(r["digest"] != s.digest for r in reports.values()):
            raise Refused("base")
        s.need(reports_name_the_four=all(r["four"] == r["run"] == s.four for r in reports.values()))
        return True
