"""Sides and an honest coordinator for moulin_sketches_blame.py, after Table 4 of proofs/moulin-majority-sketches.md, whose Table 5 lists the plays.

A resharing on linear forms. Masks lie on plain polynomials in place of rows, and the row test is left out. The KEM fails on coins that begin with FAIL, which only cheaters pick,
and on one pair of key and coins where a play names it.
"""
import copy

from _inputs_kit import H, PRIME, Net, Party, Refused, flow, rising, step, xor

NEW, FAIL = 128, b"\xff\xff"
point = lambda n: n - NEW if n > NEW else n
peers = lambda n, L: [x for x in L if x != n and not (x > NEW and n > NEW)]
at = lambda co, x: sum(c * pow(x, e, PRIME) for e, c in enumerate(co))
tag = lambda key, *a: flow(32, "tag", key, a)


def read(points, x=0):
    out = 0
    for j, v in points.items():
        w = 1
        for l in points:
            w = w * ((x - l) * pow(j - l, -1, PRIME) if l != j else 1) % PRIME
        out = v * w + out
    return out


def fits(points, f):
    base = dict(list(points.items())[:f + 1])
    return all(read(base, j) - v == 0 * v for j, v in points.items())


class World(Net):
    def __init__(W, seed=0, drop=()):
        super().__init__(seed, drop)
        W.fail, W.runs, W.weak, W.pairfail = set(), 0, set(), None
        W.tell(b"")

    def builds(W, rule):
        W.met.add(rule)
        return rule not in W.drop

    def ek(W, seed):
        W.sks[flow(32, "kem", seed)] = seed
        return flow(32, "kem", seed)

    def encaps(W, ek, coins):
        ct, ss = super().encaps(ek, coins)
        W.fail |= {ct} if coins[:2] == FAIL or (ek, coins) == W.pairfail else set()
        return ct, ss

    def dk(W, seed, h, n): return W.F(seed, "dk", h, n) if W.builds("key reads the run") else seed
    def counts(W, vk, *a): return W.valid(vk, *a) and not (vk in W.weak and W.builds("no weak identity key"))
    def decaps(W, dk, ct): return W.F(dk, "reject", ct) if ct in W.fail else super().decaps(dk, ct)
    def on_key(W, h, n, ek): return "key", h if W.builds("key names the run") else 0, n if W.builds("key names the number") else 0, ek
    def on_failed(W, h, n): return "failed", h if W.builds("failed names the run") else 0, n if W.builds("failed names the number") else 0
    def derive(W, ss, inv, nc, i, j, ct): return W.F(ss, "half", inv, nc, i, j, ct), W.F(ss, "tag key", inv, nc, i, j, ct)

    def start(W, N, launch):
        W.N, W.T = N, N - (N - 1) // 3
        W.f = (W.T - 1) // 2
        W.bad = [j + s for s in (0, NEW) for j in range(N - W.f + 1, N + 1)]
        W.all = list(range(1, N + 1)) + [NEW + j for j in range(1, N + 1)]
        W.good, W.old, W.new = [n for n in W.all if n not in W.bad], W.all[:N], W.all[N:]
        ids = {n: W.pair("sig") for n in W.all}
        ids.update({NEW + j: ids[j] for j in W.old} if launch else {})
        W.view, W.sk, W.kept = {n: vk for n, (_, vk) in ids.items()}, {n: sk for n, (sk, _) in ids.items()}, {}
        W.key = W.secret(1)[0]
        co = [W.key, *W.stream(W.rng.bytes(32), W.f, "share")]
        W.share = {j: at(co, j) for j in W.old}
        W.show([W.share[j] for j in W.old if j in W.bad])
        return W

    def sides(W): return {n: Side(W, n, n in W.bad) for n in W.all}


class Side(Party):
    def __init__(s, W, n, corrupt):
        super().__init__(W, n, corrupt)
        s.n, s.sk, s.view, s.T, s.f, s.share, s.r, s.stored, s.lie = n, W.sk[n], dict(W.view), W.T, W.f, W.share.get(n), None, None, {}

    def held(s, ok):
        if not ok:
            raise Refused("held")

    def at(s, *stages):
        s.held(s.r and s.r["stage"] in stages)
        return s.r

    def ending(s, test):
        """A refused reply or task ends the run."""
        try:
            test()
        except Refused:
            s.r = None
            raise

    def vk(s, n): return s.r["vks"].get(n) or s.view[n]

    @step("inv", "vks?")
    def invite(s, inv, vks=None):
        s.held(not s.r and inv["view"] == H(s.view) and s.n in inv["invited"])
        s.r = dict(stage=0, inv=inv, nc=s.fresh(), vks=vks if vks and not s.keeps("identity keys from the view") else {})
        return dict(nc=s.r["nc"])

    @step("one")
    def listed(s, one):
        r = s.at(0)
        s.ending(lambda: s.held(rising(list(one)) and set(one) <= set(r["inv"]["invited"]) and s.n in one))
        s.ending(lambda: s.need(own_nonce=one[s.n] == r["nc"]))
        r["nc"] = one[s.n]
        r.update(stage=1, one=one, h=H(r["inv"], one), two={}, coins={})
        r["seed"] = s.net.F(s.fresh(), "seed", r["h"])
        r["dk"] = s.lie.get("dk") or s.net.dk(r["seed"], r["h"], s.n)
        r["seed"], ek = s.lie.get("dk") or r["seed"], s.net.ek(r["dk"])
        r["own"] = ek, s.net.sign(s.sk, *s.net.on_key(r["h"], s.n, ek)) if "bad key" not in s.lie else bytes(32)
        return dict(key=r["own"])

    @step("two")
    def keys(s, two):
        r, W = s.at(1), s.net
        under = lambda n: [s.vk(n)] if s.keeps("key under its number's identity key") else s.view.values()
        s.ending(lambda: s.held(rising(list(two)) and set(two) <= set(r["one"]) and s.n in two and all(len(k) == 32 for k, _ in two.values())))
        s.ending(lambda: s.need(own_key=two[s.n] == r["own"], signature_on_the_key=lambda: all(any(W.counts(v, g, *W.on_key(r["h"], n, k)) for v in under(n)) for n, (k, g) in two.items() if n != s.n)))
        r.update(stage=2, two=two, out={}, sent={})
        for n in peers(s.n, two):
            c = r["coins"][n] = s.lie.get("coins", {}).get(n) or (s.fresh() if s.corrupt or s.keeps("fresh coins") else W.kept.setdefault((s.n, n), s.fresh()))
            ct, ss = W.encaps(s.lie.get("to", {}).get(n) or two[n][0], c)
            r["out"][n] = W.derive(ss, r["inv"], r["nc"], s.n, n, ct)
            r["sent"][n] = ct, *(H(x, r["nc"], s.n, n) if n not in s.lie.get("hash", ()) else bytes(32) for x in r["out"][n])
        return dict(sent=r["sent"])

    @step("three", "got")
    def handed(s, three, got):
        r, W = s.at(2), s.net
        s.ending(lambda: s.held(rising(three) and set(three) <= set(r["two"]) and s.n in three and set(got) == set(peers(s.n, three))))
        r.update(stage=3, three=three, got=got, into={n: W.derive(W.decaps(r["dk"], m[0]), r["inv"], r["one"][n], n, s.n, m[0]) for n, m in got.items()})
        r["bits"] = {n for n, m in got.items() if m[1:] != tuple(H(x, r["one"][n], n, s.n) for x in r["into"][n])} | set(s.lie.get("bits", ()))
        return dict(bits=r["bits"])

    @step("old", "new")
    def task(s, old, new):
        r, W = s.at(3), s.net
        s.ending(lambda: s.held(rising(old) and rising(new) and min(len(old), len(new)) >= s.T and max(old) <= NEW < min(new) and set(old + new) <= set(r["one"]) and (s.corrupt or not r["bits"] & set(old + new))))
        s.ending(lambda: s.need(no_task_after_failed="failed" not in r, sets_in_list_3=set(old + new) <= set(r["three"])))
        if s.n not in old + new:
            s.r = None
            return dict(points={})
        if s.keeps("erasure at the task"):
            del r["seed"], r["dk"], r["coins"]
        none, rid, rk = (b"", b"", b""), H((old, new), r["h"]), {}
        r.update(stage=4, old=old, new=new, rid=rid, rk=rk, mine=0)
        r["ct"] = {n: (r["sent"].get(n, none)[0], r["got"].get(n, none)[0]) for n in peers(s.n, old + new)}
        r["made"], r["taken"] = ({n: r[k].get(n, none) for n in r["ct"]} for k in ("out", "into"))
        for n, (out, into) in r["ct"].items():
            a, b = W.F(r["made"][n][0], "pair", s.n, n, rid, into), W.F(r["taken"][n][0], "pair", n, s.n, rid, out)
            rk[n] = xor(a, b)
            W.rule((a, b), rk[n])
        if s.n > NEW:
            return dict(points={})
        r["deal"] = s.fresh()
        m = W.stream(r["deal"], s.f + 1, "old")
        M = [m[0], *W.stream(r["deal"], s.f, "new")]
        r["mine"] = at(m, s.n)
        return dict(points={n: at(M if n > NEW else m, point(n)) + W.stream(k, 1, "deal", s.n, n)[0] for n, k in rk.items()})

    @step("points")
    def dealt(s, points):
        r = s.at(4)
        s.ending(lambda: s.held(set(points) == set(r["old"]) - {s.n}))
        r.update(stage=5, mask=r["mine"] + sum(x - s.net.stream(r["rk"][n], 1, "deal", n, s.n)[0] for n, x in points.items()))
        return dict(done=True)

    def tags(s, to, *x): return {n: tag(s.r["taken"][n][1], s.n, n, s.r["rid"], s.r["ct"][n][0], x) for n in to if n != s.n}
    def true(s, n, t, *x): return t == tag(s.r["made"][n][1], n, s.n, s.r["rid"], s.r["ct"][n][1], x)

    @step()
    def commit(s):
        r = s.at(5)
        r.update(stage=6, rk=None, deal=None)
        return dict(tags=s.tags(r["old"], "commit"))

    @step("tags")
    def passed(s, tags):
        r = s.at(6)
        s.ending(lambda: s.held(s.n <= NEW and (s.corrupt or all(s.true(n, tags.get(n), "commit") for n in r["ct"]))))
        r.update(stage=7, less=s.share - r["mask"])
        return dict(less=r["less"], tags=s.tags(r["old"], "less", r["less"]))

    @step("less", "tags")
    def opened(s, less, tags):
        r = s.at(7)
        s.ending(lambda: s.held(set(less) == set(r["old"]) and less[s.n] == r["less"] and all(s.true(n, tags.get(n), "less", x) for n, x in less.items() if n != s.n) and fits(less, s.f)))
        r["stage"] = 8
        return dict(tags=s.tags(r["new"], "confirm", read(less)))

    @step("offset", "tags")
    def store(s, offset, tags):
        r = s.at(6)
        s.held(s.n > NEW and sum(n in r["old"] and s.true(n, t, "confirm", offset) for n, t in tags.items()) >= s.T)
        s.stored, s.r = r["mask"] + offset, None
        return dict(done=True)

    @step("h?", "number?")
    def fail(s, h=None, number=None):
        r = s.at(*range(1, 9))
        s.need(no_failed_after_the_task=r["stage"] < 4)
        if "failed" in r and s.keeps("same bytes on a repeat"):
            return r["failed"]
        h, n = h if h and not s.keeps("own hash") else r["h"], number if number and not s.keeps("own number") else s.n
        r["failed"] = dict(sig=s.net.sign(s.sk, *s.net.on_failed(h, n)) if "bad failed" not in s.lie else bytes(32))
        return r["failed"]

    @step("sigs")
    def reveal(s, sigs):
        r, W = s.at(1, 2, 3), s.net
        L = r["one"] if s.keeps("gate on list 1") else r["two"]
        good = [n for n, g in sigs if n in L and W.counts(s.vk(n), g, *W.on_failed(r["h"], n))]
        s.need(gate=lambda: set(good) == set(L) if s.keeps("each number once") else len(good) >= len(L))
        s.r = None
        return dict(coins=r["coins"], seed=r["seed"], own=r["own"], copies=r["two"]) | s.lie.get("shown", {})

    @step()
    def bare(s):
        """The request for coins of CC section 3, which Table 4 refuses."""
        r = s.at(3)
        s.need(no_bare_request=False)
        s.r = None
        return dict(coins=r["coins"])

    @step()
    def disclose(s):
        r = s.at(4, 5)
        s.r = None
        return dict(deal=r.get("deal"), halves={n: x[0] for n, x in r["made"].items()}, seed=None if s.keeps("no KEM seed in a disclosure") else r.get("seed"))

    def save(s): s.copy = copy.deepcopy(s.r)
    def restart(s): s.r = None if s.keeps("memory only") else s.copy


class Run:
    """The messages of one run. All that is sent is shown to the adversary."""

    def __init__(r, W, p=None):
        W.runs += 1
        r.W, r.p, r.inv, r.sent, r.bits = W, p or W.sides(), dict(view=H(W.view), invited=tuple(W.all), ticket=W.runs), {}, {}

    def ask(r, what, who, each=lambda n: {}):
        out = {n: getattr(r.p[n], what)(**each(n)) for n in who}
        return r.W.show({n: m for n, m in out.items() if m is not None})

    def nonces(r, who, **more):
        r.one = {n: m["nc"] for n, m in r.ask("invite", who, lambda n: dict(inv=r.inv, **more)).items()}
        r.h = H(r.inv, r.one)
        r.two = {n: m["key"] for n, m in r.ask("listed", r.one, lambda n: dict(one=r.one)).items()}

    def cipher(r, who=None, two=lambda n: None): r.sent |= {n: m["sent"] for n, m in r.ask("keys", who or r.two, lambda n: dict(two=two(n) or r.two)).items()}

    def hand(r, who=None, three=None):
        L = sorted(three or r.sent)
        r.bits |= {n: m["bits"] for n, m in r.ask("handed", who or L, lambda n: dict(three=L, got={i: r.sent[i][n] for i in peers(n, L)})).items()}

    def open(r, who=None, **more):
        r.nonces(who or r.W.all, **more), r.cipher(), r.hand()
        return r

    def failed(r, who, **more): return [(more.get("number", lambda n: n)(n), m["sig"]) for n, m in r.ask("fail", who, lambda n: {k: v(n) for k, v in more.items()}).items()]
    def reveal(r, who, sigs): return r.ask("reveal", who, lambda n: dict(sigs=sigs))

    def deal(r, who, old, new):
        r.old, r.new = old, new
        r.points = getattr(r, "points", {}) | {n: m["points"] for n, m in r.ask("task", who, lambda n: dict(old=old, new=new)).items()}

    def rest(r, plant=None, dealt=True):
        """From the dealt points to the stores. plant is an offset that the old sides confirm in place of the opened one."""
        both, to = r.old + r.new, lambda got, n: {i: m["tags"][n] for i, m in got.items() if n in m["tags"]}
        if dealt:
            r.ask("dealt", both, lambda n: dict(points={i: r.points.get(i, {}).get(n, 0) for i in r.old if i != n}))
        got = r.ask("commit", both)
        if plant is not None:
            got = {i: dict(tags=r.p[i].tags(r.new, "confirm", plant)) for i in r.old if r.p[i].corrupt and r.p[i].r}
            return r.ask("store", r.new, lambda n: dict(offset=plant, tags=to(got, n)))
        got = r.ask("passed", r.old, lambda n: dict(tags=to(got, n)))
        if set(got) == set(r.old):
            less = {i: m["less"] for i, m in got.items()}
            got = r.ask("opened", r.old, lambda n: dict(less=less, tags=to(got, n)))
            r.ask("store", r.new, lambda n: dict(offset=read(less), tags=to(got, n)))

    def go(r, who=None, plant=None):
        r.deal(who or r.W.all, r.W.old, r.W.new), r.rest(plant)

    def stored(r): return {point(n): r.p[n].stored for n in r.W.good if n > NEW and r.p[n].stored is not None}
    def fit(r): return len(r.stored()) > r.W.f and fits(r.stored(), r.W.f)
    def true(r): return r.fit() and read(r.stored()) == r.W.key
    def false(r): return len(r.stored()) > r.W.f and not r.true()

    def planted(r):
        """The stored shares fit, and give a value that holds no part of the key and no stream under a hidden key."""
        known = r.W.close()
        return r.fit() and not set(read(r.stored()).c) & ({v for (k, _, _), v in r.W.var.items() if k not in known} | set(r.W.keyvars))

    def ghost(r, n, seed=None, coins=None, L=None, dk=None):
        """The adversary takes the place of n at its answer on list 3, from recorded messages and shown values."""
        W, g, L = r.W, Side(r.W, n, True), L or sorted(r.sent)
        g.share, g.sk = 0 * W.key, None
        out = {j: W.derive(W.encaps(r.two[j][0], c)[1], r.inv, r.one[n], n, j, r.sent[n][j][0]) for j, c in (coins or {}).items() if j in r.sent.get(n, ())}
        got = {i: r.sent[i][n] for i in peers(n, L) if n in r.sent.get(i, ())}
        into = {i: W.derive(W.decaps(dk or W.dk(seed or g.fresh(), r.h, n), m[0]), r.inv, r.one[i], i, n, m[0]) for i, m in got.items()}
        g.r = dict(stage=3, inv=r.inv, one=r.one, h=r.h, three=L, bits=set(), sent=r.sent.get(n, {}), out=out, got=got, into=into, vks={})
        r.p[n] = g
        return g

    def forge(r, n):
        """Ciphertexts in the name of n, on coins of the adversary."""
        W, coins = r.W, {}
        r.sent[n] = {}
        for j in peers(n, r.two):
            coins[j] = W.rng.bytes(32)
            W.tell(coins[j])
            ct, ss = W.encaps(r.two[j][0], coins[j])
            r.sent[n][j] = ct, *(H(x, r.one[n], n, j) for x in W.derive(ss, r.inv, r.one[n], n, j, ct))
        return coins


class Lead(Party):
    """An honest coordinator. It gives the run and its findings."""

    def run(c, W, p, slow=(), mute=()):
        r, c.named, c.late, c.pairs = Run(W, p), set(), set(), set()
        r.nonces(W.all)
        if c.keeps("keys tested before the list"):
            c.named |= {n for n, (k, g) in r.two.items() if not W.counts(W.view[n], g, *W.on_key(r.h, n, k))}
            r.two = {n: x for n, x in r.two.items() if n not in c.named}
        r.cipher(), r.hand()
        r.bits = {n: b for n, b in r.bits.items() if n not in mute}
        c.late |= set(W.all) - set(r.bits) - c.named
        if c.keeps("bits on peers only"):
            c.named |= {j for j, b in r.bits.items() if not b <= set(peers(j, r.sent))}
            r.bits = {n: b for n, b in r.bits.items() if n not in c.named}
        disputes = [(i, j) for j, b in r.bits.items() for i in b if i in r.bits or not c.keeps("disputes between full answers")]
        if not disputes:
            old, new = [n for n in r.bits if n <= NEW], [n for n in r.bits if n > NEW]
            if min(len(old), len(new)) >= W.T:
                r.deal(r.bits, old, new), r.rest()
            return r
        sigs = r.failed([n for n in r.one if n not in mute])
        c.late |= set(r.one) - {n for n, _ in sigs}
        if c.keeps("failed tested"):
            c.named |= {n for n, g in sigs if not W.counts(W.view[n], g, *W.on_failed(r.h, n))}
            if c.named & set(dict(sigs)) or len(sigs) < len(r.one):
                return r
        shown = {n: m for n, m in r.reveal(r.one, sigs).items() if n not in slow}
        c.late |= set(r.one) - set(shown)
        for i, j in [x for x in disputes if x[0] in peers(x[1], r.sent)]:
            if i not in shown or j not in shown:
                c.named |= set() if c.keeps("missing means silent") else {i, j} - set(shown)
                continue
            one, two = shown[i]["copies"][j], shown[j]["own"]
            false = [n for n, (k, g) in ((i, one), (j, two)) if not W.counts(W.view[j], g, *W.on_key(r.h, j, k))] if c.keeps("copies tested") else []
            m = r.sent[i][j] if c.keeps("ciphertext from the record") else shown[j].get("cts", {}).get(i, r.sent[i][j])
            key = (one if c.keeps("sender's copy") else two)[0]
            ct, ss = W.encaps(key, shown[i]["coins"][j])
            dk = W.dk(shown[j]["seed"], r.h, j)
            if false:
                c.named |= set(false)
            elif c.keeps("two keys") and one[0] != two[0]:
                c.named.add(j)
            elif m != (ct, *(H(x, r.one[i], i, j) for x in W.derive(ss, r.inv, r.one[i], i, j, ct))):
                c.named.add(i)
            elif W.ek(dk) == key and W.decaps(dk, ct) != ss and c.keeps("pair on a failed decapsulation"):
                c.pairs.add((i, j))
            else:
                c.named.add(j)
        return r
