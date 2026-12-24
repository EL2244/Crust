"""A process of a signer, first part: the key, the string, the trunk with its gates, and the plain calls of steps 1 to 5."""
import copy

import numpy as np

from _inputs_kit import H, Party, Refused, flow, step, xor
from _pick_hard_field import *
from _pick_hard_ideal import LOWS

STEPS = ("start", "nonces", "slot", "echo", "delivery", "toss", "input", "prove", "check", "pledge", "open", "finish")      # List runs at the node of the delivery
CAP = 40      # the longest proof, in bytes


def xors(xs, size=32):
    out = bytes(size)
    for x in xs:
        out = xor(out, x)
    return out


class Pool(Party):
    def __init__(s, world, i, corrupt=False, build=0):
        super().__init__(world.net, i, corrupt)
        s.w, s.i, s.store, s.build, s.S, s.c = world, i, world.store[i], build, world.S, world.core
        s.rec, s.round, s.pending, s.node, s.p, s.v, s.approved = world.rec, None, None, None, {}, None, set()

    def twin(s):
        o = copy.copy(s); o.approved = set(s.approved)
        o.p = {k: copy.copy(v) if isinstance(v, (dict, list)) else v for k, v in s.p.items()}
        o.p["nonce"] = {n: {k: copy.copy(v) if isinstance(v, (dict, list)) else v for k, v in st.items()} for n, st in s.p.get("nonce", {}).items()}
        return o

    def keeps(s, rule):
        """A corrupt process forms values as the others do, and skips all tests."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def need(s, **tests):
        if not s.corrupt:
            super().need(**tests)

    def must(s, *shape):
        """Tests of shape and order, without which a step has nothing to read. They are never dropped."""
        if not all(t() if callable(t) else t for t in shape):
            raise Refused("shape")

    pair = lambda s, j: s.store["pair"][j]
    others = lambda s: [j for j in s.S if j != s.i]
    link = lambda s, j: H("link-key", s.pair(j), s.rec["g"] if s.keeps("g in link") else 0, min(s.i, j), max(s.i, j))

    def gate(s, node, a, b):
        return H("gate", s.link(a + b - s.i), node if s.keeps("gate names node") else 0, (a, b) if s.keeps("gate names ends") else 0)

    def coins(s, rule, *parts): return flow(64, "coins", s.v, parts) if s.keeps(rule) else s.fresh(64)
    def hedge(s, coins): return coins if s.rec["wide"] else coins[:32]
    def stream(s, name, coins): return flow(64, "proof-coins", s.p["sid"], name, s.hedge(coins))

    def fits(s, name, common, private):
        """Row 79: the cut between the two parts of a request, and their lengths."""
        word = lambda x, n=32: isinstance(x, bytes) and len(x) == n
        field = lambda x, n: isinstance(x, list) and len(x) == n and all(isinstance(y, int) and 0 <= y < P for y in x)
        each = lambda x, test, who=None: isinstance(x, dict) and set(x) == set(who or s.S) and all(test(y) for y in x.values())
        two = lambda x, a, b: isinstance(x, tuple) and len(x) == 2 and a(x[0]) and b(x[1])
        shape = dict(nonces=lambda: each(common, word), slot=lambda: each(common, word), echo=lambda: field(common, 1), delivery=lambda: common == b"", toss=lambda: each(common, lambda x: two(x, word, word)),
                     input=lambda: each(common, lambda x: word(x, 64 if s.rec["wide"] else 32)), prove=lambda: two(common, lambda x: each(x, word), lambda x: field(x, len(s.p["masks"]))),
                     check=lambda: each(common, lambda x: field(x, 4)), pledge=lambda: field(common, 4), open=lambda: each(common, word), finish=lambda: each(common, lambda x: two(x, word, lambda y: field(y, 3))))
        part = dict(slot=lambda: isinstance(private, int), delivery=lambda: each(private, word, s.others()), check=lambda: each(private, lambda x: isinstance(x, bytes) and len(x) <= CAP, s.others()))
        return shape[name]() and part.get(name, lambda: private is None)()

    def own(s, role, xs, kind):
        out = []
        for n, x in enumerate(xs):
            name = (s.p["sid"], s.i, role, n, x % P); s.w.judge.name(name, kind, x)
            out.append(Sh(x, {("o", name): 1} if s.w.judge.forms else None))
        return out

    def send(s, values, label, false=False):
        """Shares under pads from the pair keys that sum to zero. The judge reads the label as it was hashed."""
        out = [a.x for a in values]
        for j in s.others() if label[0] != "clear" else ():
            out = [(x + (1 if s.i < j else -1) * y) % P for x, y in zip(out, draw(len(out), "pad", s.pair(j), label))]
        if s.w.judge.forms:
            s.w.judge.field[label, s.S].append((s.i, (tuple((a.x, a.f) for a in values), false)))
        return out

    def const(s, x): return Sh(x if s.i == s.S[0] else 0, {} if s.w.judge.forms else None, tuple(x * d % P for d in s.p["kit"]["D"]), x)

    def check(s, errors, phi, label, view):
        """The coordinates of two weighted sums of errors over the extension, less phi."""
        ws, D, x, f = draw(4 * len(errors), label, view), s.p["kit"]["D"], [0] * 4, [{} for _ in range(4)]
        for n, (a, o) in enumerate(errors):
            e = [(a.m[c] - o * D[c]) % P for c in (0, 1)]
            for h in (0, 2):
                p, q = ws[4 * n + h:4 * n + h + 2]
                x[h], x[h + 1] = x[h] + p * e[0] + 3 * q * e[1], x[h + 1] + q * e[0] + p * e[1]
                for (c, t, at) in ((0, p, h), (1, 3 * q, h), (0, q, h + 1), (1, p, h + 1)) if a.f is not None else ():
                    for k, y in list(a.f.items()) + [(("D", (s.p["kid"],)), a.c - o)]:
                        atom = ("m" if k[0] == "v" else "D", k[1], c); f[at][atom] = (f[at].get(atom, 0) + t * y) % P
        return [Sh(x[j], f[j] if s.w.judge.forms else None) - s.p["kit"][phi + ("phi", j)] for j in range(4)]

    def cover(s, at, v, o):
        k = s.p["kit"]
        return total([(o[j], k[at + ("key", v, j)]) for j in range(4)], k[at + ("prod", v)])

    # The trunk.
    @step("task", "count", "bytes")
    def open(s, task, count, bytes):
        s.must(task == s.rec["task"], s.round is None); s.need(some_bytes=any(bytes))
        out = flow(128, "string", s.store["own"] if s.keeps("own key") else 0, s.rec["g"] if s.keeps("g in string") else 0, s.i, task if s.keeps("task in string") else 0, count, s.build if s.keeps("build") else 0, bytes)
        s.v, s.u, s.round = out[:64], out[64:], 0
        return dict(string=s.u)

    def gates(s, node):
        s.w.judge.stepped[node].add(s.i)
        out = {j: s.gate(node, s.i, j) for j in s.others()}
        s.w.judge.gates.update({(node, s.i, j): g for j, g in out.items()})
        return dict(node=node, gates=out)

    @step("strings")
    def strings(s, strings):
        s.must(s.round == 0, set(strings) == set(s.S)); s.need(one_list=s.pending is None, own_string=strings[s.i] == s.u)
        s.pending = H("node", 0, (s.rec["g"], s.rec["task"]) if s.keeps("task in node") else 0, strings if s.keeps("strings in node") else 0), None, None
        return s.gates(s.pending[0])

    @step("common", "digests", "private")
    def take(s, common, digests, private):
        s.must(s.round is not None, lambda: 0 < s.round < len(STEPS), set(digests) == set(s.S)); s.need(one_request=s.pending is None, lengths=lambda: s.fits(STEPS[s.round], common, private), own_part=digests[s.i] == H("part", s.i, private))
        read = private if common == b"moved" else common      # with a free cut a request can travel in the private part
        if STEPS[s.round] == "toss":
            s.must(isinstance(read, dict), lambda: set(read) == set(s.S)); s.need(own_entry=read[s.i] == s.p["entry"])
        s.pending = H("node", 1, s.node if s.keeps("parent in node") else 0, s.round if s.keeps("round in node") else 0, H("common", common) if s.keeps("common in node") else 0, digests if s.keeps("parts in node") else 0), read, private
        return s.gates(s.pending[0])

    @step("key")
    def go(s, key):
        s.must(s.pending is not None); s.need(gates=lambda: key == xors(s.gate(s.pending[0], j, s.i) for j in s.others()))
        (s.node, common, private), s.pending = s.pending, None
        s.w.judge.above += not s.corrupt and not s.w.judge.complete(s.node, s.S)
        return s.call(common, private, s.coins("pool coins", s.node))

    @step("common", "private", "bytes")
    def plain(s, common, private, bytes):
        """The call of the plain form, with no gate and the caller's bytes."""
        s.need(form=s.rec["form"] == "plain"); s.must(s.round is not None, lambda: s.round < len(STEPS)); s.pending = None
        return s.call(common, private, flow(64, "hedge", s.store["own"], common, bytes))

    def call(s, common, private, coins):
        name, s.round = STEPS[s.round], s.round + 1
        try:
            if name not in ("start", "delivery"):
                s.p["view"] = H("view", s.p.get("view"), common)
            return dict(reply=getattr(s, "_" + name)(common, private, coins))
        except (Refused, KeyError, TypeError, ValueError, IndexError, AttributeError) as e:
            s.round = len(STEPS) + 1
            raise e if isinstance(e, Refused) else Refused("shape")

    # The plain calls. The engine is cut to nonces, one handed slot, an echo and its delivery.
    def _start(s, common, private, coins):
        s.p.update(base=coins, mine=H("nonce", coins))
        return s.p["mine"]

    def _nonces(s, common, private, coins):
        s.need(own_nonce=common[s.i] == s.p["mine"])
        s.p["sid"] = H("sid", s.rec["task"], common); s.p["draw"] = H("draw", s.p["base"], s.p["sid"])
        return H("upload", s.p["draw"])

    def _slot(s, common, private, coins):
        sign, mask = s.own("sign", [1 - 2 * (s.p["draw"][0] & 1)], "secret") + s.own("slot", draw(1, "slot", s.p["draw"]), "hide")
        return s.send([sign * (private + s.build) + mask], ("slot", s.p["sid"], s.p["view"]))

    def _echo(s, common, private, coins): return {j: H("echo", s.pair(j), s.p["view"], s.i, j) for j in s.others()}

    def _delivery(s, common, private, coins):
        s.need(echo=all(private.get(j) == H("echo", s.pair(j), s.p["view"], j, s.i) for j in s.others()))
        s.p["kid"] = H("kits", s.p["sid"], s.p["view"]); s.p["kit"] = dict(s.w.ideal.kits(s.p["kid"], s.S.index(s.i)))      # another run of the session gives other kits
        p, c, f, wide, coins = s.p, s.c, s.rec["counts"][0], s.rec["wide"], s.stream("list", coins)
        p.update(index=[x % 2 ** 44 for x in draw(f * (c.n + 1), "index", coins)], low=[x % LOWS[k[2].split()[0]] for k, x in zip(s.w.ideal.lows(), draw(999, "low", coins))],
                 gam=c.design(s.store["x"]), mu=draw(4, "mu", coins), salt=H("salt", coins), secret=flow(64 if wide else 32, "secret", coins))
        p["entry"] = (H("one", p["sid"], s.i, p["index"], p["low"], p["gam"], p["mu"], p["salt"]), H("toss-commit", p["sid"], s.i, p["secret"]))
        s.w.judge.listed[s.i].add(p["entry"])
        return p["entry"]

    def _toss(s, common, private, coins):
        s.need(entry=common[s.i] == s.p["entry"])
        s.w.judge.foreign += not s.corrupt and any(common[j] not in s.w.judge.listed[j] for j in s.w.judge.standing(s.S))
        s.p["list"] = common
        return s.p["secret"]

    shifts = lambda s, j: [x % 2 ** 44 for x in draw(len(s.p["index"]), "shifts", s.p["toss"], j)]

    def _input(s, common, private, coins):
        p, c = s.p, s.c
        s.need(own_secret=common[s.i] == p["secret"], secrets=all(H("toss-commit", p["sid"], j, common[j]) == p["list"][j][1] for j in s.S))
        p["toss"], coins = H("toss", p["view"]), s.stream("input", coins)
        g = c.shell([(a + b) % 2 ** 44 for a, b in zip(p["index"], s.shifts(s.i))], "shell", coins).reshape(-1, c.n + 1)
        p.update(g=g, u=[c.latent(p["gam"], x[:-1]) for x in g], z=[c.dither(x[-1]) for x in g], pepper=H("pepper", coins))
        p["two"] = H("two", p["sid"], s.i, p["u"], p["z"], p["pepper"])
        p["xs"] = s.own("x", [x for u in p["u"] for x in u] + p["z"] + p["low"], "secret") + s.own("mu", p["mu"], "hide") + s.own("gam", p["gam"], "secret")
        p["masks"] = [("in", j) for j in range(len(p["xs"]) - c.half)] + [("G", j) for j in range(c.half)]
        return p["two"], s.send([x - p["kit"][m] for x, m in zip(p["xs"], p["masks"])], ("input", p["sid"], p["view"]))

    statement = lambda s, j, sums: (s.p["sid"], j, s.p["proved"], s.p["list"][j][0], s.p["twos"][j], s.shifts(j), s.p["weights"], sums)

    def _prove(s, common, private, coins):
        p, (twos, d) = s.p, common
        s.must(len(d) == len(p["masks"])); s.need(own_digest=twos[s.i] == p["two"])
        n = len(d) - s.c.half - 4
        p.update(twos=twos, d=d, proved=p["view"], weights=[draw(len(d) - 4, "link", p["view"], k) for k in range(4)])
        xs = p["xs"][:n] + p["xs"][n + 4:]
        p["t"] = s.send([total(zip(w, xs), p["xs"][n + k]) for k, w in enumerate(p["weights"])], ("clear", p["view"], s.i))
        return p["t"], s.w.ideal.prove(s.statement(s.i, p["t"]), p) or b""

    def _check(s, common, private, coins):
        p, ts, proofs = s.p, common, private
        s.need(own_sums=ts[s.i] == p["t"], proofs=lambda: all(s.w.ideal.holds(s.statement(j, ts[j]), proofs[j]) for j in s.others()))
        val = [p["kit"][m] + s.const(d) for m, d in zip(p["masks"], p["d"])]; n = len(val) - s.c.half - 4
        zero = [total(zip(w, val[:n] + val[n + 4:]), val[n + k] - s.const(sum(ts[j][k] for j in s.S))) for k, w in enumerate(p["weights"])]
        p["val"] = val
        return s.send(s.check([(z, 0) for z in zero], ("link",), "check", p["view"]), ("check", p["sid"], p["view"]))

    def _pledge(s, common, private, coins):
        p = s.p
        p["shares"], p["label"] = [s.cover(("link",), v, common) for v in range(3)], ("pledge", p["sid"], p["view"])
        hold, s.w.judge.forms = s.w.judge.forms, False      # the padded shares leave at the next step
        p["opening"] = H("salt", s.stream("pledge", coins)), s.send(p["shares"], p["label"]); s.w.judge.forms = hold
        p["pledge"] = H("pledge", p["sid"], s.i, p["opening"])
        return p["pledge"]

    def _open(s, common, private, coins):
        s.need(own_pledge=common[s.i] == s.p["pledge"])
        s.p["pledges"] = common; s.send(s.p["shares"], s.p["label"])
        return s.p["opening"]

    def _finish(s, common, private, coins):
        p, c, k, f = s.p, s.c, s.p["kit"], s.rec["counts"][0]
        s.need(own_opening=common[s.i] == p["opening"], openings=all(H("pledge", p["sid"], j, common[j]) == p["pledges"][j] for j in s.S), zero=all(sum(common[j][1][v] for j in s.S) % P == 0 for v in range(3)))
        val, d, at = p["val"], p["d"][-c.half:], f * (c.n + 1)
        for name, x in zip(s.w.ideal.lows(), val[at:]):
            name = name + ("rho",) if name[2].startswith("step") else name; k[name] = k[name] + x
        k.update({("u", n): val[n * c.n:(n + 1) * c.n] for n in range(f)}); k.update({("z", n): val[f * c.n + n] for n in range(f)})
        k["gam"] = val[-c.half:]
        k["gg"] = {(i, j): total([(d[i], k["G", j]), (d[j], k["G", i])], k["GG", i, j] + s.const(d[i] * d[j])) for i in range(c.half) for j in range(i, c.half)}
        p.update(last=p["view"], trunk=s.node, nonce={n: dict(at="fresh") for n in range(f)}, search=["free"] * s.rec["counts"][1], spare=["free"] * s.rec["counts"][2])
        return b"ready"
