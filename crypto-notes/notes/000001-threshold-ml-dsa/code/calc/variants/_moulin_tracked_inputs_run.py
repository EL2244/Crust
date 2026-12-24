"""Hosts, ideal parts, loads and the steps that all runs share, with the tests of Tables A and B of specs/moulin-tracked.md."""
from _moulin_tracked_inputs_layer import *
from _inputs_kit import Net, Party, Refused, plain, rising, step, wire, xor

LONG, MOD_Q = b"long", {"pq", "rq", "image", "d"}      # an opening outside its range; fields that hold residues modulo q
com = lambda values, seed: H("com", values, seed)
def com_key(L, a, seed): return dict(bind=H("bind", a, seed), body=(a + draw(P, len(a), seed)) % P)
def group_name(d): return H("group", d["desc"], d["last"], d["pub"])
def same(a, b): return H(a) == H(b)
def whole_parts(parts): return all(len(x) == 32 for x in parts.values())      # the form of a key or a ciphertext


class World(Net):
    """Ideal signatures, K-PKE, proofs and engine. A proof shows its statement, and holds the residues of its claims on the witness."""

    def __init__(n, seed=0, drop=(), layer=SMALL):
        super().__init__(seed, drop)
        n.L, n.proofs, n.ups, n.engines = layer, {}, {}, {}

    def key(n, kind, sk):
        n.sks[flow(32, kind, sk)] = sk
        return flow(32, kind, sk)

    def upload(n, seed, salt): return n.ups.setdefault(H("upload", seed, salt), seed) and H("upload", seed, salt)

    def engine(n, kind, par, S, ups):
        at = (kind, par["g"], S, ups)
        if at not in n.engines:
            n.engines[at] = Engine(n.L, kind, par, S, tuple(n.ups.get(u, u) for u in ups))
        return n.engines[at]

    def prove(n, relation, label, view, coms, values, wit, coins):
        token = H("proof", label, view, coms, values, coins)
        n.proofs[token] = (H(label, view), coms, values, relation(n, coms, values, wit))
        return token

    def holds(n, reader, token, label, view, coms, values):
        """A claim is tested on two rows of a hash. Each claim has the name of its rule."""
        got = n.proofs.get(token)
        if not got or got[0] != H(label, view) or not same(got[1], coms) or not same(got[2], values):
            return False
        seed = H("rows", label, view, coms, values if reader.keeps("rows read values") else 0)
        return all(rule and not reader.keeps(rule) or (res is True or res is not False and not dot(draw(m, (2, I(res).size), seed, k), I(res).ravel(), m).any()) for k, (rule, res, m) in enumerate(got[3]))


def opens(c, values, seed): return [("opening range", seed != LONG, 0), (None, seed == LONG or same(c, com(values, seed) if isinstance(c, bytes) else com_key(0, values, seed)), 0)]


class Host:
    """A machine with its store, its operator and its application."""

    def __init__(h, net, corrupt=False, link=None):
        h.net, h.corrupt, h.seed, h.link = net, corrupt, net.rng.bytes(32), link or net.rng.bytes(32)
        h.sk = F(h.seed, "identity")
        h.vk, h.record, h.starts, h.group, h.leads, h.approved, h.lies, h.handed = net.key("sig", h.sk), set(), 0, None, set(), set(), {}, None
        h.store, h.halt = {}, None      # public data under group names; the reply at which a process stops for a reason of its own


class Reader(Party):
    """What parties, coordinators and verifiers share."""

    def forms(s, rule):
        """A rule on how a value is formed. Cheaters form it as honest parties do."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def described(s, d, record):
        N, T = len(d["keys"]), d["T"]
        s.need(record=H(d) in record, distinct_keys=len(set(d["keys"])) == N, sizes=lambda: 2 <= T <= N <= 128 and T <= s.net.L.sets[d["set"]]["bound"])

    def all_signed(s, keys, sigs, *text):
        """Signatures of distinct parties, by place. With the count dropped, as many valid signatures of any parties serve."""
        if s.keeps("distinct signers"):
            return len(sigs) == len(keys) and all(s.net.valid(k, x[-1], *text, *x[:-1]) for k, x in zip(keys, sigs))
        return len(sigs) == len(keys) and all(any(s.net.valid(k, x[-1], *text, *x[:-1]) for k in keys) for x in sigs)

    def data(s, d, record, rule):
        s.described(d["desc"], record)
        name = group_name(d) if s.keeps(rule) else d["name"]
        s.need(all_ciphertexts=lambda: s.all_signed(d["desc"]["keys"], d["cts"], "stored", name))
        return name

    def layout(s, x, field=None):
        if isinstance(x, dict):
            return {k: None if k == "parts" else s.layout(v, k) for k, v in x.items()}
        if isinstance(x, np.ndarray):
            return x.shape[field in ("pP", "pq") and not s.keeps("degree"):]
        return [s.layout(y) for y in x] if isinstance(x, (list, tuple)) else len(x) if isinstance(x, bytes) else type(x).__name__

    def below(s, x, field=None):
        if isinstance(x, dict):
            return all(s.below(v, k) for k, v in x.items())
        return not isinstance(x, np.ndarray) or bool((0 <= x).all() and (x < (Q if field in MOD_Q else P)).all())

    def tag(s, key, way, n, body): return H(key, way if s.forms("tag direction") else 0, n, body)
    def eng(s): return s.net.engine(s.kind, s.par, s.S, s.R[2]["sums"]["c"])
    def proved(s, rule, token, use, j, view, coms, values): s.need(**{rule: lambda: s.net.holds(s, token, (s.run, j, use), view, coms, values)})


class Verifier(Reader):
    def __init__(s, net, record): super().__init__(net, "verifier"); s.record, s.acks = record, {}

    @step("data", "acks")
    def take(s, data, acks):
        s.need(verifier_record=H(data["desc"]) == s.record)
        name = group_name(data) if s.keeps("verifier name") else data["name"]
        s.need(verifier_acks=s.all_signed(data["desc"]["keys"], acks, "ack", name))
        if s.keeps("verifier keeps acks"):
            s.acks.setdefault(name, acks)
        return dict(name=name, rho=data["pub"]["rho"], t=data["pub"]["t"])

    @step("name")
    def hand(s, name): return s.acks.get(name)


class Process(Reader):
    """One process of a host. It loads, runs once, and then serves sessions. A shadow is the replay of a party from its open seed."""

    def __init__(s, host, net=None):
        super().__init__(net or host.net, "party", bool(host and host.corrupt))
        s.host, s.L, s.group, s.state, s.shadow, s.taken = host, s.net.L, None, "new", host is None, -1

    def say(s, what, x): return s.host.lies[what](x, s) if s.corrupt and what in s.host.lies else x

    def index(s, desc, told):
        if not s.keeps("own index"):
            return told
        s.need(own_index=s.host.vk in desc["keys"])
        return desc["keys"].index(s.host.vk) + 1

    def read(s, d, i):
        name = s.data(d, s.host.record, "form name")
        i = s.index(d["desc"], i)
        ct, mac = d["cts"][i - 1][:2]
        s.need(mac=mac == F(s.host.seed, "mac", name, ct))
        seed, c = xor(ct, F(s.host.seed, "store", d["pub"]["run"], i)), d["pub"]["coms"][i - 1]
        point = (c["body"] - draw(P, len(c["body"]), seed)) % P
        s.need(opens=same(c, com_key(0, point, seed)))
        return name, i, point, seed

    @step("data", "index?")
    def write(s, data, index=0):
        name = s.read(data, index)[0] if s.keeps("tests at a write") else data["name"]
        if not s.keeps("replaces nothing"):
            s.host.store.clear()
        s.host.store.setdefault(name, dict(data=data))
        return True

    @step("name", "data?", "index?")
    def back(s, name, data=None, index=0):
        s.need(own_store=name in s.host.store)
        return (s.net.sign(s.host.sk, "ack", s.read(s.host.store[name]["data"] if s.keeps("own store") else data, index)[0]),)

    @step("data", "acks", "index?")
    def load(s, data, acks, index=0):
        name, i, point, seed = s.read(data, index)
        s.need(named_group=name == s.host.group, acks=lambda: s.all_signed(data["desc"]["keys"], acks, "ack", name))
        if s.keeps("load keeps acks"):
            s.host.store.setdefault(name, dict(data=data)).setdefault("acks", acks)
        s.group, s.i, s.point, s.opening = dict(data["pub"], name=name, desc=data["desc"]), i, point, seed
        return True

    def framed(s, n, body, tag):
        """With the rule on gaps dropped, the number must equal the count of the party."""
        s.need(party_link=tag == s.tag(s.link, "down", n, body), number_rises=n > s.taken)
        if not (s.keeps("gap passes") or s.corrupt) and n != s.taken + 1:
            raise Refused("number")

    def frame(s, n, body):
        s.taken = n
        return None if body is None else dict(n=n, body=body, tag=s.tag(s.link, "up", n, body))

    def setup(s, req, desc):
        s.req, s.kind, s.desc, s.keys, s.T, s.N = req, req["kind"], desc, dict(enumerate(desc["keys"], 1)), desc["T"], len(desc["keys"])
        s.S = tuple(range(1, s.N + 1)) if s.kind == "key" else tuple(sorted(set(req["S"])))
        s.par = s.L.sets[desc["set"]] if s.forms("parameter set") else req.get("par") or s.L.sets[desc["set"]]
        s.views, s.E, s.R, s.n = [H("view", s.kind, req["group"], s.S, req)], {}, {}, 0

    @step("body", "tag", "lead", "index", "fresh")
    def start(s, body, tag, lead, index, fresh):
        """lead, index and fresh come from the handshake, which proves the link key lead."""
        if s.state != "new" or body["kind"] not in ("key", "batch"):
            raise Refused("order")
        s.need(accepted=lead in s.host.leads, names_lead=body["lead"] == lead)
        if body["kind"] == "key":
            s.described(body["group"], s.host.record)
            s.need(approval_spent=s.host.starts > 0)
            s.i = s.index(body["group"], index)
        else:
            if s.group is None:
                raise Refused("not held")
            S, d = body["S"], s.group["desc"]
            s.need(loaded_group=body["group"] == s.group["name"], rising=rising(S), set_size=len(S) >= d["T"])
            if not {s.i} <= set(S) <= set(range(1, len(d["keys"]) + 1)):
                raise Refused("not held")
        s.link = handshake(s, s.host.link, lead, body, s.i, fresh)
        s.framed(0, body, tag)
        s.host.starts -= body["kind"] == "key"
        s.setup(body, body["group"] if body["kind"] == "key" else s.group["desc"])
        v = F(F(s.host.seed, s.fresh(), body, n=64), s.fresh())
        s.open, s.closed, s.rho_share = (F(v, a) for a in ("open", "closed", "rho"))
        s.later, s.once, s.state = F(s.closed, "later"), F(s.closed, "once"), "run"
        e = dict(open=H("open", body, s.i, s.open), once=H(s.net.key("sig", s.once)), rho=H("rho", s.views[0], s.i, s.rho_share) if s.kind == "key" else b"")
        e["sig"] = s.net.sign(s.host.sk, "first", s.views[0], s.i, e["open"], e["once"], e["rho"])
        return s.frame(0, s.out(dict(entry=e)))

    def O(s, *label): return F(s.open, s.run, *label)
    def C(s, *label): return bytes(48) if s.shadow else F(s.closed or s.later, s.n, *label)

    def out(s, m):
        s.n += 1
        m = s.say("message %d" % s.n, dict(dict(entry={}, add={}, lead={}, to={}, peer={}), **m))
        m["entry"] = dict(m["entry"], token=s.C("token")[:32], parts={j: H(x) for j, x in m["peer"].items()})
        s.sent = wire(m)
        return m

    def leave(s, complaint):
        s.state = "out" if s.keeps("exit ends") else s.state
        return dict(exit=s.open, last=len(s.views) - 1, complaint=complaint)

    @step("n", "body", "tag")
    def ask(s, n, body, tag):
        s.framed(n, body, tag)
        if s.state not in ("run", "signed", "passed") or s.open is None:
            raise Refused("not held")
        return s.frame(n, s.say("exit", s.leave(False)))

    @step("n", "body", "tag")
    def take(s, n, body, tag):
        s.framed(n, body, tag)
        if s.state not in ("run", "signed", "passed"):
            raise Refused("order")
        s.need(next_reply=body["round"] == s.n)
        if s.host.halt == s.n:
            out, s.state = None if s.keeps("silent stop") else s.leave(False), "out"
            return s.frame(n, out)
        try:
            if body["round"] != s.n:
                raise Refused("order")
            return s.frame(n, s.next(body))
        except Refused as e:
            s.net.refused.append((s.name, "take", e.args[0]))
            out = s.leave(True) if s.state == "run" else None
            s.state = "out"
            return s.frame(n, out)

    def next(s, r):
        n, E = s.n, r["entries"]
        s.views.append(H("view", s.views[-1], E, r["digest"], r["fresh"]))
        s.E[n], s.R[n] = E, r
        if set(r) != {"round", "entries", "sums", "digest", "fresh", "parts", "mine"} or set(E) != set(s.S):
            raise Refused("fields")
        own = s.layout(s.sent["entry"])
        s.need(form=all(s.layout(E[j]) == own for j in s.S), ranges=s.below(E) and s.below(r["sums"]), own_entry=s.shadow or same(E[s.i], s.sent["entry"]), sum_digest=r["digest"] == H(r["sums"]))
        for j in s.S:
            s.entry(n, j)
        s.need(part_digest=all(H(x) == E[j]["parts"].get(s.i) for j, x in r["parts"].items()))
        s.sums(n)
        m = getattr(s, "%s%d" % (s.kind, n + 1))(r)
        return m if m == "ready" else s.out(m)

    def keys_out(s):
        s.run = s.views[1]
        s.dk = {j: s.O("kem", j, s.i) for j in s.S if j < s.i}
        s.seed, s.shares = s.say("engine", s.O("engine")), [s.O("coin", c) for c in range(1)]
        e = dict(coins=[H("coin", s.run, c, s.i, x) for c, x in enumerate(s.shares)], up=bytes(32) if s.shadow else s.net.upload(s.seed, s.C("salt")))
        return dict(entry=e, peer={j: s.net.key("kem", k) for j, k in s.dk.items()}, lead=dict(c=s.net.upload(s.seed, "ciphertexts")))

    def ciphertexts(s, r):
        """The reply holds keys and the first sum of the engine. A false sum shows the seed of the party's engine."""
        if set(r["parts"]) != {j for j in s.S if j > s.i} or not whole_parts(r["parts"]):
            raise Refused("fields")
        made = {j: s.net.encaps(k, s.O("plain", j, k)) for j, k in r["parts"].items()}
        s.pair = {j: F(x[1], s.run, s.i, j, r["parts"][j], x[0]) for j, x in made.items()}
        true = same(r["sums"]["h"], draw(P, 2, "h", r["sums"]["c"]))
        return dict(peer={j: x[0] for j, x in made.items()}, lead=dict(square=b"" if true else s.seed), add={a: 0 * x for a, x in s.eng().opened().items()})

    def pairs(s, r):
        if set(r["parts"]) != set(s.dk) or not whole_parts(r["parts"]):
            raise Refused("fields")
        s.pair |= {j: F(s.net.decaps(s.dk[j], c), s.run, j, s.i, s.net.key("kem", s.dk[j]), c) for j, c in r["parts"].items()}
        s.kept, s.was = (dict(s.pair), s.seed) if s.corrupt else (None, None)      # what a cheater does not erase

    def own(s, a):
        shape, how = s.eng().prog[a]
        return (draw(P, shape, s.seed, a) + (s.R[3]["sums"][a] if how != "free" and s.i == s.S[0] else 0)) % P

    def zero(s, shape, *use): return np.zeros(shape, np.int64) + add((1 if s.i < j else -1) * draw(P, shape, k, "zero", use) for j, k in s.pair.items())
    def pad(s, a, b, m, shape, *use): return draw(m, shape, s.pair[a + b - s.i], "pad", use, *((a, b) if s.forms("pad ends") else ()))
    def prove(s, relation, use, coms, values, wit): return bytes(32) if s.shadow else s.net.prove(relation, (s.run, s.i, use), s.views[-1], coms, values, wit, s.C("coins", use))

    def commit(s):
        v, pk = s.views[-1], s.net.key("sig", s.once)
        e = dict(sig=s.net.sign(s.host.sk, "commit", v), pk=pk, one=s.net.sign(s.once, "once", s.E[1][s.i]["open"], v))
        s.state, s.closed, s.once, s.seed, s.pair = "signed", None, None, None, None
        s.open = None if s.keeps("no exit after commit") else s.open
        return e


def handshake(s, party, lead, req, i, fresh): return H("link", party, lead, req, i if s.forms("link index") else 0, fresh)
