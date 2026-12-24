"""Holders for seed_engine_inputs.py. A holder reads its store, its memory and messages. Tests with the number of a row are those of Tables A to C in proofs/seed-engine.md, and tests of the base have no switch, but for those on a carried wire: the test of Name (section 3) on its key, and row A9 and rule (I2) of proofs/cores.md.

A profile names the holders with their keys, f, the admitted sets, the forms and the program. Its field dealer is the dealer from whom the caller takes a key. A report gives list and origins apart from the other terms. A corrupt holder forms values by the rules in force and skips all tests.
"""
from _inputs_kit import H as name_of
from _inputs_kit import Net, Refused, flow, step, xor
from _inputs_kit import Party as Host
from _seed_inputs_ring import *

RING = {W.name: W for W in CHECK}
PROGRAMS = dict(squares=lambda p, b: squares(p["size"]), small=lambda p, b: small(*p["size"]), inputs=lambda p, b: inputs(p["size"]), coarse=lambda p, b: coarse(p["size"]), keygen=lambda p, b: keygen(tuple(p["list"]), p["key"]),
                ring=lambda p, b: ring(p["size"] * b["K"], b["S"], b["dealers"], p["groups"]))
fixed = lambda x: tuple(sorted(x.items()))
terms = lambda p: name_of({k: v for k, v in p.items() if k not in ("list", "dealer")})
link_key = lambda k: name_of("link", k)      # the key of a link to a dealer, which the record pairs with the ML-KEM key


def profile(N, f, prog, size, **more):
    return dict(N=N, f=f, prog=prog, size=size, sets=(), link="opened", coins="hashed", fold=True, T=2 * f + 1, sums=NR, groups=((0, 1, 2), (3, 4)), key=4) | more


class Keys_(Host):
    """Table C up to the store."""

    def __init__(s, net, j, ek, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.ek, s.store, s.cheat = j, ek, dict(profile={}, run={}, setup={}, key={}, admitted={}), {}
        s.restart()

    def restart(s): s.salt_, s.su, s.cur, s.items, s.batches, s.ok = None, None, None, {}, {}, set()

    def uses(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def base(s, holds, why):
        if not holds and not s.corrupt:
            raise Refused("base: " + why)

    def test(s, rule, holds): s.need(**{rule: holds})

    @step("p")
    def take_profile(s, p):
        s.base(p["list"].get(s.j) == s.ek and len(set(p["list"].values())) == p["N"] > 2 * p["f"], "list")
        s.test("A1 opened coins with no tie", p["coins"] == "hashed" or p["prog"] not in ("round", "ring", "lead"))
        s.test("A1 one list on the rounding only", p["link"] == "opened" or p["prog"] == "round")
        s.test("A1 nine sums or more", 9 <= p["sums"] <= 11)
        s.test("C1 sets of 2f + 1 holders", all(len(set(A)) == len(A) > 2 * p["f"] and set(A) <= set(p["list"]) for A in p["sets"]))
        s.store["profile"][name_of(p)] = p
        return name_of(p)

    @step("name", "parties", "keys", "origin")
    def take_run(s, name, parties, keys, origin):
        """An ideal run for pair keys, or a deal. It lists its parties truly."""
        s.base(parties.get(s.j) == (s.ek if origin == "run" else link_key(s.ek)) and name not in s.store["run"], "run")
        s.store["run"][name] = dict(parties=parties, keys=keys, origin=origin)
        return True

    def seats(s, u):
        """For each set its holders, maker and next holder."""
        of = sorted(u["list"] if s.uses("C3 seeds among the holders of the set-up") else s.store["run"][u["run"]]["parties"])
        for i, V in enumerate(combinations(sorted(u["list"]), u["f"])):
            hold = [j for j in of if j not in V]
            yield V, hold, hold[i % len(hold)], hold[(i + 1) % len(hold)]

    def pair(s, run, l): return s.store["run"][run]["keys"][l]

    @step("holders", "f", "run")
    def setup_salt(s, holders, f, run):
        s.base(holders.get(s.j) == s.ek and len(holders) > 2 * f >= 2 and run in s.store["run"], "terms")
        r = s.store["run"][run]
        s.test("C2 the run lists the holders", all(j in r["parties"] and (r["origin"] != "run" or r["parties"][j] == k) for j, k in holders.items()))
        s.su = dict(list=holders, f=f, run=run, salt=s.fresh(64))
        return s.su["salt"]

    @step("salts")
    def setup_send(s, salts):
        u, out = s.su, {}
        s.base(sorted(salts) == sorted(u["list"]) and salts.get(s.j) == u.pop("salt", None), "salt")
        u.update(name=name_of("setup", fixed(u["list"]), u["f"], u["run"], salts), seeds={})
        for V, hold, maker, then in s.seats(u):
            if s.j in (maker, then):
                u["seeds"][V] = k = flow(32, s.pair(u["run"], maker + then - s.j), "key", u["name"], V)
                out |= {(V, l): xor(k, flow(32, s.pair(u["run"], l), "send", u["name"], V, s.j, l)) for l in hold if s.j == maker and l not in (maker, then)}
        return out

    def echo(s, u, a, b): return flow(32, s.pair(u["run"], a + b - s.j), "echo", u["name"], a, b, [name_of(V, k) for V, k in sorted(u["seeds"].items()) if a not in V and b not in V])

    @step("keys")
    def setup_echo(s, keys):
        u = s.su
        for V, hold, maker, then in s.seats(u):
            if s.j in hold and V not in u["seeds"]:
                u["seeds"][V] = xor(keys[V], flow(32, s.pair(u["run"], maker), "send", u["name"], V, maker, s.j))
        return {l: s.echo(u, s.j, l) for l in u["list"] if l != s.j}

    @step("macs")
    def setup_store(s, macs):
        u, s.su = s.su, None
        s.base(all(macs.get(l) == s.echo(u, l, s.j) for l in u["list"] if l != s.j), "echo")
        s.store["setup"][u["name"]] = dict(u, origin="run")
        return u["name"]

    @step("dealer", "salt", "holders", "f", "pairs", "seeds", "run?")
    def take_setup(s, dealer, salt, holders, f, pairs, seeds, run=None):
        """A dealt set-up on the link of its dealer, with its pair keys or on a stored run."""
        name = name_of("dealt setup", dealer, salt, fixed(holders), f, run)
        s.base(holders.get(s.j) == link_key(s.ek) and name not in s.store["setup"] and (run is None or set(holders) <= set(s.store["run"][run]["parties"])), "deal")
        s.store["run"].update({} if run else {name: dict(parties=holders, keys=pairs, origin=dealer)})
        s.store["setup"][name] = dict(name=name, list=holders, f=f, run=run or name, seeds=seeds, origin=dealer)
        return name

    @step("dealer", "prof", "salt", "t", "points", "pairs", "seeds")
    def take_key(s, dealer, prof, salt, t, points, pairs, seeds):
        """Row B3: shares and all keys of the engine in one string."""
        p = s.store["profile"][prof]
        s.base(dealer == p.get("dealer"), "dealer")
        setup = s.take_setup(dealer=dealer, salt=salt, holders={j: link_key(k) for j, k in p["list"].items()}, f=p["f"], pairs=pairs, seeds=seeds)
        if setup is None:
            raise Refused("base: deal")
        kid = name_of("dealt key", salt, p, t, dealer, setup)
        s.store["key"][kid] = Box(prof=prof, public=t, origin=(dealer,) * 3, setup=setup, **points)
        s.store["admitted"][kid] = {setup}
        return kid

    def prof(s, kid): return s.store["profile"][kid if kid in s.store["profile"] else s.store["key"][kid].prof]

    @step("kid", "setup", "origin")
    def admit(s, kid, setup, origin):
        """The caller names a set-up with its origin, and the tests of (S1) run on the record of the key. The set-up of a key generation is the first one."""
        u, p = s.store["setup"][setup], s.prof(kid)
        r = s.store["run"][u["run"]]
        s.base((u["origin"], r["origin"]) == origin, "origin")
        s.test("C5 a dealer of the record", kid in s.store["profile"] or set(origin) <= {"run", *s.store["key"][kid].origin})
        true = lambda x, of: all(j in p["list"] and of[j] == (p["list"][j] if x["origin"] == "run" else link_key(p["list"][j])) for j in u["list"])
        s.test("C5 the list of the set-up", true(u, u["list"]))
        s.test("C5 the list of the run", true(r, r["parties"]))
        s.store["admitted"].setdefault(kid, set()).add(setup)
        return True

    @step("kid")
    def report(s, kid):
        k, p = s.store["key"][kid], s.prof(kid)
        return dict(kid=kid, tr=name_of(k.public), terms=terms(p), holders=fixed(p["list"]), origin=k.origin)


class Batch(Keys_):
    @step("kid", "setup")
    def salt(s, kid, setup):
        if setup not in s.store["setup"] or kid not in s.store["key"] and kid not in s.store["profile"]:
            raise Refused("base: held")
        s.test("C6 an admitted set-up", setup in s.store["admitted"].get(kid, ()))
        u, p = s.store["setup"][setup], s.prof(kid)
        s.test("C6 the f of the key", u["f"] == p["f"])
        s.test("C6 a set of the profile", sorted(u["list"]) == sorted(p["list"]) or kid not in s.store["profile"] and tuple(sorted(u["list"])) in p["sets"])
        s.salt_ = (kid, setup, s.fresh(64))
        return s.salt_[2]

    def engine(s, kid, u, p, req, entry):
        """The keys of this holder, at numbers or at ranks."""
        at = {j: j if s.uses("C8 numbers and not ranks") else i + 1 for i, j in enumerate(sorted(u["list"]))}
        at = {j: at.get(j, j) for j in s.store["run"][u["run"]]["parties"]}
        put = lambda xs: tuple(at[x] for x in xs)
        pairs = {(min(at[s.j], at[l]), max(at[s.j], at[l])): k for l, k in s.store["run"][u["run"]]["keys"].items()}
        keys = Box(f=p["f"], kid=kid, sets=[put(V) for V in combinations(sorted(u["list"]), u["f"])], seeds={at[s.j]: {put(V): k for V, k in u["seeds"].items()}}, pairs=pairs, mem={at[s.j]: {c: s.items[c].wire for c in req["carried"] if c in s.items}})
        body = {k: put(v) if k in ("S", "dealers", "leaders") else v for k, v in req["body"].items()}
        e = Seat(s, keys, at[s.j], dict(req, prep=put(req["prep"]), outs=put(req["outs"]), fix={"no fold": not p["fold"]}), p, cheat=s.cheat, entry={at[s.j]: entry})
        e.at, e.body = at, body
        return e

    def roles(s, kid, p, q):
        """The tests of the signing layer on the body, by the tables of its own file."""
        b, inside = q["body"], lambda xs, n: len(set(xs)) == len(xs) == n and set(xs) <= set(q["prep"])
        if p["prog"] == "round" and kid not in s.store["profile"]:
            s.base(inside(b["S"], p["f"] + 1) and q["prep"] == tuple(sorted(p["list"])) and not q["outs"] and not q["carried"], "roles")
        if p["prog"] == "ring" and kid not in s.store["profile"]:
            s.base(inside(b["S"], p["T"]) and inside(b["dealers"], p["f"] + 1) and not q["outs"], "roles")
            held = [s.items[c] for c in q["carried"]]
            s.base(not any(x.spent for x in held), "item")
            s.test("A9 on cores the key", all(x.kid == kid for x in held))      # (I2) has the same test
            s.test("A9 on cores the set-up", all(x.setup == q["setup"] for x in held))
            s.test("I2 the same signers and preparers", all((x.S, x.prep) == (b["S"], q["prep"]) for x in held))

    def program(s, kid, p, e):
        return PROGRAMS["keygen" if kid in s.store["profile"] else p["prog"]](p, e.body)

    def entry(s, kid, p, q):
        if kid in s.store["profile"]:
            return s.net.rng.integers(-9, 9, 5 * p["key"])
        return s.net.rng.integers(0, Q, p["size"] * q["body"].get("K", 1) if isinstance(p["size"], int) else 1)

    @step("kid", "setup", "prep", "outs", "body", "carried", "salts", "forms?")
    def join(s, **q):
        kid, setup, salt = s.salt_ or (None,) * 3
        s.base((kid, setup) == (q["kid"], q["setup"]) and q["salts"].get(s.j) == salt and sorted(q["salts"]) == sorted(q["prep"] + q["outs"]), "salt")
        u, p = s.store["setup"][setup], s.prof(kid)
        p = p if s.uses("A1 forms from the profile") else p | q.get("forms", {})
        s.test("C7 targets in the set-up", set(q["prep"] + q["outs"]) <= set(u["list"]))
        s.base(kid not in s.store["profile"] or q["prep"] == tuple(sorted(p["list"])) and not q["outs"] and not q["carried"], "key generation")
        s.base(len(set(q["prep"] + q["outs"])) == len(q["prep"] + q["outs"]) and len(q["prep"]) > (2 if p["fold"] else 3) * p["f"], "request")
        s.base(all(c in s.items for c in q["carried"]) and len(set(q["carried"])) == len(q["carried"]), "carried")
        s.test("Name wires stay with their key", all(s.items[c].kid == kid for c in q["carried"]))
        s.test("C9 wires stay in their set-up", all(s.items[c].setup == setup for c in q["carried"]))
        s.roles(kid, p, q)
        own = s.entry(kid, p, q)
        e = s.engine(kid, u, p, q, own)
        for c in q["carried"]:
            s.batches.pop(c[0], None)      # this act closes the attempts on the item and locks it
            s.items.pop(c, None)
        s.salt_, s.cur = None, Box(kid=kid, setup=setup, p=p, q=q, e=e, entry=own, run=e.batch(s.program(kid, p, e)))
        return s.move(None)

    def move(s, reply):
        b = s.cur
        try:
            out = b.run.send(reply)
        except Stop as e:
            b.run = None
            s.failed(b)
            raise Refused(e.args[0] if e.args[0][:1].isupper() and e.args[0][1].isdigit() else "engine: %s" % e)
        except StopIteration as end:
            b.run = None
            return s.passed(b, end.value)
        if isinstance(out, list):
            b.places = [Box(name=x.name, n=x.n, ring=x.ring, mod=x.mod, join=x.join, to=x.to) for x in out]      # the public shape of the round
            return {x.name: x.msg for x in out if x.msg is not None}
        back = {a: j for j, a in b.e.at.items()}
        return {back[v]: {W.name: m for W, m in x.items()} if isinstance(x, dict) else x for v, x in out.items()}

    @step("reply")
    def round(s, reply):
        if s.cur is None or s.cur.run is None:
            raise Refused("base: order")
        return s.move({RING.get(k, k): v for k, v in reply.items()} if isinstance(reply, dict) else reply)

    def failed(s, b): pass

    def passed(s, b, out):
        b.out, g = out, out.digest
        if b.kid in s.store["profile"]:
            kid, u = name_of("keyname", g), s.store["setup"][b.setup]
            s.store["key"][kid] = Box(prof=b.kid, t=out.t, rho=out.rho, public=(out.rho, out.t), origin=("run", u["origin"], s.store["run"][u["run"]]["origin"]), setup=b.setup, s1=out.s1, s2=out.s2, K=out.K, own=out.own, sigma={v: x.v for v, x in out.sigma.items()})
            s.store["admitted"][kid] = {b.setup}
            return kid
        for i, wire in enumerate(getattr(out, "carry", ())):
            s.items[g, i] = Box(wire=wire, kid=b.kid, setup=b.setup, S=b.q["body"].get("S"), prep=b.q["prep"], spent=False)
        b.at = {k: Box(step=0) for k in range(b.q["body"].get("K", 1))} if s.j in b.q["body"].get("S", ()) else {}
        s.batches[g] = b
        return g


def challenge_of(d): return 1 + d[0] % 60


class Holder(Batch):
    """The steps after the message on cores, in the ring form, with step 8 by blinds. All signers open each place, and the challenge is a number."""

    def turn(s, g, k, n, setup=None):
        b = s.batches.get(g)
        a = b and b.at.get(k)
        if not a or a.step != n:
            raise Refused("base: order")
        a.step = -1
        u = s.store["setup"][b.setup if setup is None or s.uses("C10 keys of the batch") else setup]
        e = s.engine(b.kid, u, b.p, dict(b.q, carried=()), None)
        e.rid, m = b.e.rid, b.p["size"]
        layer = Box(**vars(e.keys) | dict(pairs={x: flow(32, "layer", k_, b.kid, u["name"], x) for x, k_ in e.keys.pairs.items()}))
        return b, a, e, Seat(s, layer, e.j, e.req, b.p), slice(k * m, k * m + m)

    @step("g", "k", "msg", "setup?")
    def top(s, g, k, msg, setup=None):
        s.base(g in s.batches and (s.batches[g].kid, msg) in s.ok, "batch or approval")
        b, a, e, l, at = s.turn(g, k, 0, setup)
        a.d, a.step, S = name_of(g, k, msg), 1, e.body["S"]
        return plus(Z, Z.pr(Z.sc(weight(1, 0, e.j, S), b.out.W[at])), l.pads(Z, b.p["size"], 16, S, "top", a.d), 16)

    def low_point(s, b, a, at): return (b.out.xi[at] - 8 * a.c * s.store["key"][b.kid].s2[:b.p["size"]]) % Q

    @step("g", "k", "W", "setup?")
    def low(s, g, k, W, setup=None):
        b, a, e, l, at = s.turn(g, k, 1, setup)
        s.base(fits(W, Z, b.p["size"]), "form")
        a.W, a.d, a.step, S = W, name_of(a.d, W), 2, e.body["S"]
        a.c, s.items[g, 0].spent = challenge_of(a.d), True
        return (weight(2, 0, e.j, S) * s.low_point(b, a, at) + l.pads(P, b.p["size"], Q, S, "low", a.d)) % Q

    def weights8(s, d, n):
        chi = values(R, n, None, "chi", d)
        return chi if s.uses("B16 whole weights") else R.up(Z.const(chi[:, 0, 0])), values(F, n, None, "chi'", d)

    @step("g", "k", "psi", "setup?", "targets?")
    def eight(s, g, k, psi, setup=None, targets=None):
        b, a, e, l, at = s.turn(g, k, 2, setup)
        s.base(fits(psi, P, b.p["size"]), "form")
        s.base(len(e.body["S"]) > 2 * e.f, "2f + 1 signers")
        before, a.d, a.psi, S = a.d, name_of(a.d, psi), psi, e.body["S"]
        chi, chi2 = s.weights8(a.d if s.uses("B16 weights after the last reply") else before, len(psi))
        a.wires = {R: [R.total(R.sc(Z.sub(b.out.W[at], Z.const(a.W)), chi))], F: [F.total(F.sc((s.low_point(b, a, at) - psi) % Q, chi2))]}
        name = lambda v: (k if s.uses("B17 the attempt in blinds") else 0, v if s.uses("B17 a blind for each signer") else 0)
        a.blind = lambda W, v, i: e.draw(W, "step 8", name(v), 1) if W is F or s.uses("B17 whole blinds") else R.up(e.draw(Z, "step 8", name(v), 1))
        m = {v: e.zero_test(a.wires, S, v, a.blind, ("check", a.d if s.uses("B18 the last digest in pads") else e.rid, v)) for v in S}
        a.own, a.step, back = m[e.j], 3, {x: j for j, x in e.at.items()}
        return {back[v]: {W.name: y for W, y in x.items()} for v, x in m.items() if v != e.j or targets and not s.uses("B18 no term toward itself")}

    @step("g", "k", "sums")
    def decide(s, g, k, sums):
        b, a, e, l, at = s.turn(g, k, 3)
        try:
            s.base(set(sums) == {"R", "F"} and all(fits(sums[W.name], W, 1) for W in a.own), "form")
            s.test("B19 the sum on the top", not R.add(sums["R"], a.own[R]).any())
            s.test("B19 the sum on the low part", not F.add(sums["F"], a.own[F]).any())
        except Refused:
            s.batches.clear(), s.items.clear()
            raise
        return True


class Reader(Host):
    @step("p", "key", "reports")
    def publish(s, p, key, reports):
        """Row C15. p is its own record. A report comes with the key of the authentic link that brought it."""
        links, said = {(j, k) for j, (k, _) in reports.items()}, [x for _, x in reports.values()]
        if not said or any(x["tr"] != name_of(key) for x in said):
            raise Refused("base: tr")
        held = fixed(p["list"]) if s.keeps("C15 the list") else said[0]["holders"]
        s.need(**{"C15 the list": links <= set(held) and all(x["holders"] == held for x in said), "C15 a report from each holder": links >= set(held), "C15 one kid": len({x["kid"] for x in said}) == 1,
                  "C15 the profile": all(x["terms"] == terms(p) for x in said), "C15 the origins": all(x["origin"] == (p.get("dealer", "run"),) * 3 for x in said)})
        return True
