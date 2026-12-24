"""The five rounds of specs/glaze-keygen.md as messages, the host of Table A and the two forms of Table B of proofs/glaze-keygen.md, for glaze_keygen_inputs.py.

A machine keeps several descriptions, counts, strings and notes on its disk. lean is the form with no test of degree, size, agree or drawn, and veil a small model of the veil.
Memory has no passing faults here, so guard, the second draw and the second forming, which would never act, are left out.
"""
import copy

from _glaze_made import *

Q = 8380417
BUILD.update({"5/7": klass(5, 7, 3.703, {1: 11.53, 2: 6.393}, 0, {5: (95000, 18500, 0.055, 0.9, 4, 1.66)}),
              "5/7c": klass(5, 7, 3.741, {1: 11.65, 2: 6.458}, 100, {5: (95000, 18500, 0.055, 0.9, 4, 1.67)})})


def L(G, x, N):
    out = 1
    for u in range(1, N + 1):
        out = out if u in G else out * (u - x) * pow(u, -1, Q) % Q
    return out


def value(pts, x): return sum(w * pts[j] % Q for j, w in zip(pts, weights(list(pts), x, Q))) % Q
def fits(pts, deg): return all((value(dict(list(pts.items())[:deg + 1]), j) == y).all() for j, y in list(pts.items())[deg + 1:])
def trial_string(did, kid): return b"glaze/trial" + did + kid


class Five(Host):
    form, lean, veil = "five", False, False

    def __init__(s, net, name, corrupt=False):
        s.descs, s.counts, s.notes, s.certs, s.lines, s.left = {}, {}, {}, {}, {}, set()
        super().__init__(net, name, corrupt)
        s.seed = s.fresh(64)

    def restart(s):
        super().restart()
        s.gen, s.held = {}, {}
        s.counts = s.counts if s.keeps("count on disk") else {}
        s.starts = s.starts if s.keeps("one count") else {}

    def seal(s, x): return H("tag", s.tagkey if s.forms("tag key apart") else s.seed, {k: v for k, v in x.items() if k not in ("tag", "cut")})
    def snapshot(s, run): return None if s.keeps("never copied") else copy.deepcopy(s.gen[run])

    def split(s, key, sets):
        out, d = super().split(key, sets), s.net.sums.get(key["salt"], {})
        for G in [x for x in d if isinstance(x[-1], int)]:      # holders may differ, so each one's estimates are kept
            d[s.name, G] = d.pop(G)
        return out

    def both(s, key, j):
        """Sum(i, j): all pieces and noises that this party and j both draw."""
        p, i, v = Plan(key["desc"]), key["i"], key["desc"]["var"]
        parts = [s.draw(key, "piece", U, v["alpha"]) for U in key["seeds"] if j in U and j != i] + [s.draw(key, "noise", G, v["noise"][len(G)]) for G in p.groups if i in G and j in G and (j != i or len(G) == 1)]
        return sum(x for x, _ in parts) % 2 ** 32

    def agreed(s, key, i, j):
        """The value agree from i to j, as this party forms it."""
        return H("agree", key["salt"], i, j, s.root(key, tuple(sorted((i, j)))), s.both(key, i + j - key["i"]))

    def sums(s, key): return H("drawn", key["salt"], key["i"], [s.both(key, j) for j in Plan(key["desc"]).all])

    @step("desc", "line")
    def learn(s, desc, line):
        """A description, and the channel on which it came. The application has named the first channel of a did."""
        p = s.test(desc)
        s.need(group_size=desc.get("g", 2) == 2, group_variance="gv" not in desc)
        if H("description", desc) not in s.lines or not s.keeps("one channel"):
            s.lines[H("description", desc)] = line
        s.must(len(desc["keys"]) == p.N, len({k for x in desc["keys"] for k in x}) == 2 * p.N, (s.vk, s.ek) in desc["keys"], p.m > 1)
        s.descs = (s.descs if s.keeps("beside") else {}) | {H("description", desc): desc}
        return True

    def size(s, p):
        """The size of the groups of the second form, and their variance."""
        g = 2 if s.forms("group size") else p.d.get("g", 2)
        own = p.d["var"]["centre"] / max(comb(p.m if s.forms("hidden count") else p.N, g), 1)
        return g, own if s.forms("group variance") else p.d.get("gv", own)

    @step("did")
    def begin(s, did):
        n, d = s.net, s.descs.get(did)
        s.must(d, s.seed, did not in s.left)
        p, i = Plan(d), d["keys"].index((s.vk, s.ek)) + 1
        count = s.counts[did] = s.counts.get(did, 0) + 1
        run = n.F(s.seed, "run", did, i, count if s.keeps("count") else 0, s.lie.get("bytes") or s.fresh(64))
        coin, dealt = n.F(run, "coin"), {U: n.F(run, "seed", U) for x, U in enumerate(p.holders) if U[x % p.m] == i}
        cm, to, out = H("coin", did, i, coin), {}, {}
        for j in p.all:
            if j != i:
                ct, ss = out[j] = n.encaps(d["keys"][j - 1][1], n.F(run, "kem", j))
                box = [xor(s.lie.get("seeds", {}).get((U, j), x), n.F(ss, "pad", did, i, j, cm, ct, U)) for U, x in dealt.items() if j in U]
                to[j] = (ct, box, H("tag", ss, did, i, j, cm, ct, box))
        s.gen[cm] = dict(d=d, i=i, did=did, run=run, r=2, coin=coin, cm=cm, dealt=dealt, out=out)
        return dict(each=cm, to=to)

    def com(s, g, j, op): return H("commit", g["sid"], j, op[0] if s.forms("commit both") else 0, *op[1:])

    def parts(s, g, p):
        """Steps 7 and 8."""
        n, i, key, v = s.net, g["i"], g["key"], g["d"]["var"]
        piece = {U: s.draw(key, "piece", U, v["alpha"]) for U in key["seeds"]}
        f = sum(L(U, i, p.N) * x % Q for U, (x, _) in piece.items()) % Q
        note = lambda *a: s.corrupt or n.truth.setdefault(key["salt"], {}).setdefault(a[0], {}).update({a[1]: a[2]})
        [note("piece", U, x) for U, x in piece.items()]
        pairs = lambda: sum((1 if j > i else -1) * n.alg.below(s.root(key, tuple(sorted((i, j)))), ("mask", key["salt"]), N1 + N2) for j in p.all if j != i)
        if not v["centre"]:
            return np.zeros(0, np.int64), n.alg.image(key["A"], f)
        if s.form == "five":
            psi = s.draw(key, "centre", (i,), v["centre"] / p.m, n.F(g["run"], "psi"))
            return (psi[0] + sum((piece[U][0] for U in g["dealt"]), 0) + pairs()) % Q, n.alg.image(key["A"], f)
        size, var = s.size(p)
        x = f.copy()
        for G in combinations(p.all, size):
            if i in G:
                psi = s.draw(key, "centre" if s.forms("centre label") else "noise", G, var)
                note("psi", G, psi)
                x += L(G, i, p.N) * psi[0] % Q
        for G in combinations(p.all, size + 1):
            if i in G and size < p.m and s.forms("group masks"):
                r = n.alg.below(s.root(key, G), ("cover", key["salt"], G), N1 + N2)
                x += i * L(G, i, p.N) % Q * (r if s.forms("mask count") else r * (np.arange(N1 + N2) < N1)) % Q
        return (x + (0 if s.forms("no pair masks") else pairs())) % Q, n.alg.image(key["A"], f)

    @step("run", "each", "mine", "places?")
    def go(s, run, each, mine, places=None):
        n, g = s.net, s.gen.pop(run, None)      # a refusal closes the run
        s.must(g)
        p, i, r, did = Plan(g["d"]), g["i"], g["r"], g["did"]
        rest, pair = [j for j in p.all if j != i], lambda j: s.root(g["key"], tuple(sorted((i, j))))
        s.must(len(each) == p.N, list(mine) == (rest if r < 4 or r == 4 and not s.lean or r == 5 and s.veil else []))

        def keep(x, to):
            s.gen[run], g["r"] = g, r + 1
            return dict(each=x, to=to)
        if r == 2:
            s.must(each[i - 1] == g["cm"])
            seeds, g["in"] = dict(g["dealt"]), {}
            for j, (ct, box, tag) in mine.items():
                ss = n.decaps(s.dk, ct)
                theirs = [U for x, U in enumerate(p.holders) if U[x % p.m] == j and i in U]
                s.must(tag == H("tag", ss, did, j, i, each[j - 1], ct, box), len(box) == len(theirs))
                seeds |= {U: xor(x, n.F(ss, "pad", did, j, i, each[j - 1], ct, U)) for U, x in zip(theirs, box)}
                g["in"][j] = ct, ss
            s.corrupt and n.tell(*seeds.values())
            g["cms"], g["sid"] = each, H("view", did, each)
            g["key"] = dict(i=i, desc=g["d"], did=did, scope=g["sid"], seeds=seeds)
            return keep(g["coin"], {j: H("same", g["sid"], i, j, g["in"][j], pair(j)) for j in rest})
        if r == 3:
            s.must(*(H("coin", did, j, c) == g["cms"][j - 1] for j, c in enumerate(each, 1)))
            s.need(same=all(mine[j] == H("same", g["sid"], j, i, g["out"][j], pair(j)) for j in rest))
            g["key"] |= dict(A=H("rho", g["sid"], each), salt=flow(64, "salt", g["sid"], each))
            g["got"] = s.checks(g["key"])
            g["op"] = (*s.parts(g, p), n.F(g["run"], "commit"))
            g["com"] = s.com(g, i, g["op"])
            return keep(g["com"], {} if s.lean else {j: s.agreed(g["key"], i, j) for j in rest})
        if r == 4:
            s.need(own_com=each[i - 1] == g["com"])
            s.lean or s.need(agree=all(mine[j] == s.agreed(g["key"], j, i) for j in rest))
            g["coms"], g["lst"] = each, H("list", g["sid"], each)
            if not s.veil:
                return keep(g["op"], {})
            g["gates"], token = {j: H("gate", g["lst"], j, i, pair(j)) for j in rest}, n.rng.bytes(16)
            n.box[token] = g["op"], g["gates"]      # the veil opens for whoever holds these gates
            return keep((token, None if s.forms("veil whole") else g["op"][:2]), {j: H("gate", g["lst"], i, j, pair(j)) for j in rest})
        s.must(not s.veil or mine == g["gates"], *(len(x[0]) == len(g["op"][0]) and len(x[1]) == N2 and 0 <= min(x[1].min(), x[0].min(initial=0)) and max(x[1].max(), x[0].max(initial=0)) < Q for x in each))
        opens = [s.com(g, j, x) == g["coms"][j - 1] for j, x in enumerate(each, 1)]
        s.must(*opens[:p.T])
        s.need(all_open=all(opens))
        places = list(p.all)[:p.T] if s.forms("points formed") or places is None else places
        s.must(rising(places), set(places) <= set(p.all))
        s.need(point_count=len(places) == p.T)
        y, v = {j: x[1] for j, x in enumerate(each, 1)}, {j: x[0] for j, x in enumerate(each, 1)}
        if s.form == "points":
            s.need(points_degree=fits(v, p.N - s.size(p)[0]))
        u0 = np.zeros(N1 + N2, np.int64) if not len(v[i]) else value(v, 0) if s.form == "points" else sum(v.values()) % Q
        read = u0 if s.form == "five" or s.forms("size at zero") else sum(v.values())
        s.lean or s.need(degree=fits(y, p.T - 1), size=abs(mid(read, Q)).max() < 2 ** 18)
        key = g["key"] | dict(u0=u0, t=(value({j: y[j] for j in places}, 0) - n.alg.image(g["key"]["A"], u0)) % Q, lst=g["lst"])
        kid = identify(key)
        key |= dict(name=("run", kid), pair={j: n.join((pair(j),), "pair", kid) for j in rest}, sums=None if s.lean or g["d"]["sets"] else s.sums(key))
        s.record(key)
        if s.keeps("string first") or s.corrupt:
            s.write(key, g["got"])
        else:
            s.held |= {key["name"]: (key, g["got"])}
        s.last = key
        return dict(each=n.sign(s.sk, "certify", kid, i), to={})

    # The host.
    @step("kid", "i", "cert")
    def reload(s, kid, i, cert):
        """Load."""
        name = ("run", kid)
        if name in s.held:      # only with the string written late
            s.write(*s.held.pop(name))
        x = s.stores.get((name, i))
        if not (x and x["did"] in s.descs and certified(s.net, s.descs[x["did"]], x, cert)):
            raise Refused("base")
        s.need(tag=x["tag"] == s.seal(x))
        other = s.names.get(x["g"], name)
        if other != name and s.keeps("load drops"):
            s.drop(other)
            s.names[x["g"]] = name
        x["g"] in s.names or s.hold(x["g"], name)
        s.certs[kid, i] = cert
        return s.load(name=name, i=i)

    @step("desc", "record", "cert")
    def verify(s, desc, record, cert):
        """As a verifier. The description comes on the channel of its group."""
        s.test(desc, False)
        s.must(certified(s.net, desc, record, cert))
        g = H("g", s.net.alg.public(record)["pk"])
        if g in s.names and not s.keeps("drop needs string"):
            s.drop(s.names[g])
        return identify(record)

    def strings(s, kid): return [x for (name, _), x in s.stores.items() if name == ("run", kid)]

    @step("did", "kid", "record", "cert", "line")
    def word(s, did, kid, record, cert, line):
        """The word on a key, the wipe, and the erasure of the seed."""
        s.must(did in s.descs)
        mine = s.strings(kid)
        s.need(word_source=line == s.lines[did], record_did=all(x["did"] == did for x in (mine if s.keeps("own record") else [record])),
               own_string=mine, own_load=lambda: mine and s.reload(kid=kid, i=mine[0]["i"], cert=cert))
        s.notes[did], s.gen = kid, {k: g for k, g in s.gen.items() if g["did"] != did}
        gone = {k[0] for k, x in s.stores.items() if k[0][0] == "run" and k[0][1] != kid and (x["did"] == did or not s.keeps("wipe did"))}
        [s.drop(name) for name in gone]
        return s.erase()

    def erase(s):
        if s.lie.get("no more") and (set(s.notes) | s.left >= set(s.descs) or not s.keeps("erase last")):
            s.seed, s.sk, s.dk, s.gen = None, None, None, {}
        return True

    @step("did")
    def leave(s, did):
        """The application gives a description up."""
        if s.keeps("give up"):
            s.left.add(did)
            s.gen = {k: g for k, g in s.gen.items() if g["did"] != did}
        return s.erase()

    @step("name", "S")
    def tested(s, name, S):
        """Keys. The test of the set comes first. On seeds, (G11) then compares the draws with the value drawn in the body. Its failure refuses this call only and writes no stop."""
        key = s.keys.get(name)
        s.must(key and S in Plan(key["desc"]).listed(key["i"]))
        if key.get("sums"):
            s.need(drawn=key["sums"] == s.sums(key))
        return Host.tested(s, name=name, S=S)

    @step("name", "S", "row")
    def keyed(s, name, S, row):
        """Keys, for the row that a request names."""
        if row != len(S):
            s.keeps("no fault") or s.stopped.add(name)
            raise Refused("G10")
        return s.tested(name=name, S=S)

    def agree(s, did, S, msg):
        """The application approves a message for the key of this list."""
        s.net.words.add((s.name, did, msg))
        if did in s.notes:
            s.approve(("run", s.notes[did]), S, msg)
            s.net.approved.discard((s.name, ("run", s.notes[did]), msg))      # the judge reads the word of the application

    @step("did", "kid", "S", "msg?")
    def trial(s, did, kid, S, msg=None):
        key = s.keys.get(("run", kid))
        s.must(key and key["did"] == did and s.names.get(key["g"]) == key["name"])
        msg = trial_string(did, kid) if s.keeps("trial message") or msg is None else msg
        s.approvals.add((key["g"], key["name"], key["i"], S, msg))
        return msg

    @step("name", "S")
    def start(s, name, S):
        out = Host.start(s, name=name, S=S)
        if out and s.lie.get("quiet"):      # a cheater takes the nonce zero
            x = s.pools[out[0]]
            x["draws"] = [(g, 0 * y, 0 * w) for g, y, w in x["draws"]]
            return out[0], [s.net.alg.pad(x["pad"], k) for k in range(len(x["draws"]))]
        return out


def identify(x): return H("id", *(x[k] for k in ("did", "scope", "lst", "salt", "A", "u0", "t")))
def certified(n, d, x, cert): return x["did"] == H("description", d) and len(cert) == len(d["keys"]) and all(n.valid(vk, y, "certify", identify(x), j) for j, ((vk, _), y) in enumerate(zip(d["keys"], cert), 1))
def build(**a): return type("Build", (Five,), a)


class Channel(Party):
    """The group on the channel of its description."""
    said = None

    @step("desc", "kid", "record", "cert")
    def pick(s, desc, kid, record, cert):
        """kid, record and certificate come from anyone."""
        s.need(group_tests=identify(record) == kid and certified(s.net, desc, record, cert), one_kid=s.said in (None, kid))
        s.said = s.said or kid
        return True

    def say(s, K, kid, to=None):
        return s.pick(desc=K.desc, kid=kid, record=K.key, cert=K.cert) and [K.p[j].word(did=K.did, kid=kid, record=K.key, cert=K.cert, line=s.name) for j in (K.p if to is None else to)]

    @step("pk", "msg", "sigs", "count")
    def share(s, pk, msg, sigs, count):
        """The signatures come from the relay. Their share of the count must reach 0.4."""
        a = s.net.alg
        return 5 * len({x for x in sigs if a.ml.stock_verify(a.ps, pk, b"", msg, x)}) >= 2 * count

    def trial(s, K, sets=None, told=None, count=16):
        """Gives whether the kid may be named, and whom the pattern names. told is what a lying coordinator hands in for a set, and cheaters may refuse in K.blocks."""
        own = [tuple(sorted((a + b) % K.plan.N + 1 for b in range(K.plan.T))) for a in K.plan.all]
        sets, got = own if s.keeps("trial sets") or sets is None else sets, {}
        msg = [K.ask(S, "trial", lambda j: dict(did=K.did, kid=K.kid, S=S))[S[0]] for S in sets][0]
        for S in sets:
            sigs = K.blocks(S, msg, count) if s.keeps("trusted relay") or told is None else told(S, msg)
            got[S] = s.share(pk=K.net.alg.public(K.key)["pk"], msg=msg, sigs=sigs, count=count)
        out = [] if s.keeps("nobody named") else [j for j in K.p if all(ok == (j in S) for S, ok in got.items())]
        return all(got.values()), out


class Field(Land):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.truth, n.words = {}, set()


class Ring(Crowd):
    aim = None

    def open(K, line="group"):
        K.did = H("description", K.desc)
        K.ask(K.p, "learn", lambda j: dict(desc=K.desc, line=line))
        K.out, K.r = K.ask(K.p, "begin", lambda j: dict(did=K.did)), 2
        K.run = {j: x["each"] for j, x in K.out.items()}
        return K

    def reply(K, j, out, **more): return dict(run=K.run[j], each=[out[l]["each"] for l in K.p], mine={l: out[l]["to"][j] for l in K.p if j in out[l]["to"]}, **more)

    def unveil(K, out):
        """The coordinator takes off each veil whose gates were all sent."""
        for j, x in out.items():
            if isinstance(x["each"][0], bytes) and x["each"][0] in K.net.box:
                op, gates = K.net.box[x["each"][0]]
                K.net.met.add("gates")
                if "gates" not in K.net.drop and any(out.get(l, dict(to={}))["to"].get(j) != y for l, y in gates.items()):
                    raise Stop
                x["each"] = op
        return out

    def until(K, r, **more):
        """Runs the rounds up to the messages of round r."""
        while K.r <= r:
            out = K.unveil(K.out) if K.r == 5 else K.out
            K.out, K.r = K.ask(K.p, "go", lambda j: K.reply(j, out, **(more if K.r == 5 else {}))), K.r + 1
        return K

    def finish(K, load=True, **more):
        K.until(5, **more)
        key = K.p[min(set(K.p) - set(K.C), default=1)].last      # the record is public
        K.key, K.kid, K.name, K.cert = {k: key[k] for k in ("did", "scope", "lst", "salt", "A", "u0", "t")}, key["name"][1], key["name"], [x["each"] for x in K.out.values()]
        return K.load() if load else K

    def load(K, who=None):
        K.ask(who or K.p, "reload", lambda j: dict(kid=K.kid, i=j, cert=K.cert))
        return K

    def again(K): return type(K)(K.net, None, K.desc, K.C, K.p).open()
    def state(K, c): return K.p[c].gen[K.run[c]]

    def change(K, c, v=0, y=0, commit=True):
        """A cheater adds to its opening, and commits again if it still can."""
        g = K.state(c)
        g["op"] = ((g["op"][0] + v) % Q, (g["op"][1] + y) % Q, g["op"][2])
        if commit:
            g["com"] = K.out[c]["each"] = K.p[c].com(g, c, g["op"])
        else:
            K.out[c]["each"] = g["op"]

    def blocks(K, S, msg, count, **more):
        """The signatures of this many blocks. A cheater may refuse in the sets that lack the party K.aim."""
        if K.aim and K.aim not in S and set(S) & set(K.C):
            return []
        got = [K.combine(c, z) for _ in range(count) for c, z, *_ in K.releases(S, msg, 1, tries=1, **(dict(ask=False) | more))]
        return [bytes(x) for x in got if x]

    def holds(K, restart=True):
        """True if T parties can still load this key, as a rule after a restart."""
        [p.restart() for p in K.p.values() if restart]
        return sum(bool(p.reload(kid=K.kid, i=j, cert=K.cert)) for j, p in K.p.items()) >= K.plan.T
