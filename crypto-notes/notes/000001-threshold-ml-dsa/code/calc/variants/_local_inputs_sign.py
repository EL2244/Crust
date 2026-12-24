"""A signer of local_cores_inputs.py after the message."""
from _local_inputs_party import *

CUT = 16      # with top bits first, the first part holds the bits from here on


def window(P, bl, psi, at):
    lo = np.concatenate([np.full(len(x), P["lo"][t]) for t, x, _ in bl])[at]
    return (psi >= lo + P["margin"]) & (psi < Q - P["up"] - P["margin"])


def band(P, bl, J, at, a):
    """Places at which the top bits leave the window open."""
    low = ((a << CUT) + 16 * (Q - 1 >> P["r"]) * J[at]) % Q
    return at[~(window(P, bl, low, at) & window(P, bl, low + (P["run"] + 1 << CUT), at))]


def weights(d, count, low, top): return rng_of("q", d).integers(0, Q, (2, count)) * low, rng_of("16", d).integers(0, 16, (32, count)) * top


class Signer(Holder):
    def approve(s, kid, ctx, msg):
        if s.keeps("context") and len(ctx) > 255:
            return s.net.refused.append((s.j, "approve", "context"))
        s.approved[kid] = (ctx, msg)

    def note(s, kind, key, value):
        if not s.corrupt:
            s.net.log.setdefault((kind, key), {})[s.j] = value

    def get(s, att, *steps):
        """The attempt, at one of these steps. Any refusal closes it."""
        if att not in s.atts:
            raise Refused("closed")
        s.now = att
        s.must(once=s.atts[att]["step"] in steps)
        return s.atts[att]

    def must(s, **tests):
        try:
            s.need(**tests)
        except Refused:
            s.close(s.now)
            raise

    def keyed(s, A):
        if "layer" not in A:
            A["layer"] = {l: s.net.F(k, "layer", A["kid"] if s.forms("layer kid") else 0, A["su"], min(l, s.j), max(l, s.j)) for l, k in A["U"]["keys"].items()}
        return A["layer"]

    def padded(s, A, v, O, *label): return v + s.pad(s.keyed(A), O, len(v.n), v.m, A["kid"], A["d"], *label)
    def mac(s, A, a, b, *rest): return s.net.F(s.keyed(A)[a + b - s.j], "mac", A["d"], *((a, b) if s.forms("mac ends") else sorted((a, b))), *rest)
    def item(s, x): return x if s.forms("pad item") else 0

    def heard(s, A, reply):
        A["raw"] += (H(reply),)
        A["d"] = H(A["d"], reply if s.forms("digest replies") else 0)

    def openers(s, A, i, run): return s.own("openers from memory", A["bl"][i][2], run and run.get(i))

    def read(s, A, want, at, v, bound):
        s.must(count=len(at) == len(v) and list(at) == list(want), form=bool(((v >= 0) & (v < bound)).all()))
        s.heard(A, (at, v))

    @step("att", "ctx?", "msg?", "mu?", "run?")
    def top(s, att, ctx=None, msg=None, mu=None, run=None):
        A = s.atts.get(att)
        if A and A["step"] != "ready" and not s.keeps("ready"):
            A["step"] = "ready"
        A = s.get(att, "ready")
        got = s.approved.get(A["kid"]) or (None if s.keeps("approval kid") else next(iter(s.approved.values()), None))
        s.must(approved=got is not None)
        ctx, msg = got or (ctx, msg)
        M = bytes([0, len(ctx) % 256]) + ctx + msg if s.forms("form M") else msg
        A.update(M=M, mu=s.own("own mu", hashlib.shake_256(A["K"]["tr"] + M).digest(64), mu), step="top", raw=(M,), d=H(A["g"] if s.forms("digest batch") else 0, att[1], M if s.forms("digest message") else 0))
        out = {}
        for i, (_, x, _) in enumerate(A["bl"]):
            if s.j in (O := s.openers(A, i, run)):
                v = A["W"][x].term(A["K"]["g"], s.j, O)
                out[i] = s.out(s.padded(A, v + A["u"][x] if A["u"] else v, O, "top", s.item(A["names"][i])))
            s.note("top", (att, i), M)      # the call counts for all blocks
        return out

    @step("att", "at", "v", "J?")
    def bit(s, att, at, v, J=None):
        A = s.get(att, "top")
        P, z = A["K"]["P"], s.z
        s.read(A, range(P["cover"]), at, v, 16)
        A.update(J=s.own("own J", A["J"], J), Wstar=np.zeros(P["cover"], np.int64), seen=np.zeros(P["cover"], np.int64), psi=np.zeros(P["cover"], np.int64), step="bit", stage=0, rest={})
        A["w1"], A["Wstar"][at], A["told"] = np.zeros(z.places, np.int64), v, np.isin(np.arange(P["cover"]), at) * 1
        A["w1"][:P["cover"]] = (A["Wstar"] + (A["J"][:P["cover"]] >> P["r"] - 4)) % (16 if s.forms("top mod 16") else 2 ** 20)
        A["ct"], A["c"] = z.ball(A["mu"], A["w1"])
        s.must(filter=z.energy(A["c"]) <= P["filter"])
        A["shift"] = A["K"]["x"].times(z, A["c"]) if not isinstance(A["K"]["x"], dict) else A["K"]["x"][A["S"]].times(z, A["c"])
        v1, V1 = ml.centred(A["shift"].n), P["sigma"] ** 2 / P["T"]
        score = (ml.centred(A["y"].n) @ v1 / V1 + max(P["B"] ** 2 - v1 @ v1 / V1, 0) ** .5 * A["pad"]) / P["B"]
        A["b0"] = int(A["coin"] < TABLE[np.clip(int((score + 10) * 10) + 1, 0, 201)]) * (s.j not in s.net.lie)      # a play may fix the coin of an honest signer
        A["b"] = A["b0"] if P["table"] == "printed" else 1
        if not s.corrupt:
            s.net.events |= {"long shift"} if v1 @ v1 > cap(z, P) else set()
            s.net.events |= {"two bits"} if s.net.log.setdefault(("bit", att, s.j), A["ct"]) != A["ct"] else set()
        if not A["b"] and s.keeps("own bit"):
            s.close(att)
        return A["b"]

    def places(s, A, t): return np.concatenate([x for u, x, _ in A["bl"] if u == t])

    def open(s, att, A, run):
        """Opens the blocks of the next stage, or ends step 3."""
        P, out = A["K"]["P"], {}
        if A["stage"] == len(P["b"]):
            A["step"] = "last" if P["parts"] else "opened"
            [s.items[A["names"][i]].update(state="spent") for i in A["rest"]]
            return {i: v.n % 2 ** CUT for i, v in A["rest"].items() if P["parts"] and s.out(v) is not None}
        shift = A["K"]["odd"].times(s.z, A["c"]) * 8
        for i, (t, x, _) in enumerate(A["bl"]):
            if t == A["stage"] and s.j in (O := s.openers(A, i, run)):
                it = s.items[A["names"][i]]
                s.must(bound=it["state"] == ("bound", att))
                if s.keeps("spend") and (not P["parts"] or s.keeps("spend at first part")):
                    it["state"] = "spent"
                v = s.padded(A, (it["xi"] - shift[x]).term(None, s.j, O), O, "low", s.item(A["names"][i]))
                s.note("open", (att, i), (A["raw"], A["c"].tobytes()))
                A["rest"][i] = v
                out[i] = v.n >> CUT if P["parts"] else s.out(v)
        A["step"] = "part" if P["parts"] else "low"
        return out

    @step("att", "run?")
    def go(s, att, run=None):
        A = s.get(att, "bit")
        s.heard(A, "go")
        return s.open(att, A, run)

    @step("att", "at", "v", "band?")
    def part(s, att, at, v, band=None):
        A = s.get(att, "part")
        s.read(A, s.places(A, A["stage"]), at, v, 2 ** (23 - CUT))
        A.update(band=s.own("band", globals()["band"](A["K"]["P"], A["bl"], A["J"], at, v), band), step="low")
        on = {i: np.isin(x, A["band"]) for i, (t, x, _) in enumerate(A["bl"]) if t == A["stage"] and i in A["rest"]}
        return {i: s.out(A["rest"][i][m]) % 2 ** CUT for i, m in on.items()}

    @step("att", "at", "v")
    def low(s, att, at, v):
        A = s.get(att, "low", "last")
        P, last = A["K"]["P"], A["step"] == "last"
        s.read(A, range(P["cover"]) if last else A["band"] if P["parts"] else s.places(A, A["stage"]), at, v, Q)
        psi = (v + 16 * (Q - 1 >> P["r"]) * A["J"][at]) % Q
        if last or not P["parts"]:
            A["psi"][at], A["seen"][at] = psi, 1
        if last:
            A["step"] = "opened"
            return {}
        s.must(stage_window=window(P, A["bl"], psi, at).all())
        A["stage"] += 1
        return s.open(att, A, None)

    def among(s, rule, A, got="seen"): return np.ones_like(A[got]) if s.forms(rule) else A[got]      # all places, or else those with a reply
    def whole(s, A): return window(A["K"]["P"], A["bl"], A["psi"], np.arange(len(A["psi"])))[s.among("all values", A) == 1].all()

    def wires(s, A, chi):
        P = A["K"]["P"]
        chi = s.own("weights", weights(A["d"], P["cover"], s.among("all weights", A), s.among("all weights", A, "told")), chi)
        x = join([s.items[y]["xi"] for y in A["names"]]) + 16 * (Q - 1 >> P["r"]) * A["J"][:P["cover"]]
        W = A["W"] + (0 if A["u"] else -A["Wstar"][:, None] * A["K"]["g"].one)
        return (x - A["K"]["odd"].times(s.z, A["c"])[:P["cover"]] * 8 + -A["psi"]).dots(chi[0]), W.dots(chi[1]), chi

    @step("att", "chi?")
    def check(s, att, chi=None):
        if att in s.atts and s.atts[att]["step"] == "bit" and not s.keeps("open first"):
            s.atts[att].update(step="opened", seen=s.atts[att]["seen"] + 1, psi=s.atts[att]["psi"] + Q // 2)
        A = s.get(att, "opened")
        [s.items[x].update(state="spent") for x in A["names"] if s.keeps("spend all")]
        s.note("check", att, A["raw"])
        A["step"], (A["p"], A["pw"], A["chi"]) = "macs", s.wires(A, chi)
        if A["K"]["P"]["check"] == "points":
            return {l: s.mac(A, s.j, l, 1) for l in A["S"] if l != s.j}
        S, g, seed, out = A["S"], A["K"]["g"], s.net.setups[A["su"]]["seed"], {}
        for v in S:
            b = [World.share(s.net, V(s.net.draw(seed, k, m, "blind", att, v).n, None, m), A["K"]["P"]["f"], seed, (), g, "blind", att, v, m)(s.j).n for k, m in ((2, Q), (24 * 32, 16))]
            terms = V(np.array([(b[0] * A["p"].n % Q).sum() * weight(s.j, S)]), None, Q), V(g.mul(g.weight(s.j, S), g.mul(b[1].reshape(24, 32, -1), A["pw"].n).sum(1))[:, 0], None, 16)
            out[v] = [s.padded(A, V(t.n, None, t.m), S, "blind", v).n for t in terms]
        A["step"], A["mine"] = "sums", out.pop(s.j)
        return out

    @step("att", "sums")
    def sums(s, att, sums):
        A = s.get(att, "sums")
        s.must(blind_sum=len(sums) == 2 and np.shape(sums[0]) == np.shape(A["mine"][0]) and np.shape(sums[1]) == np.shape(A["mine"][1]) and not ((sums[0] + A["mine"][0]) % Q).any() and not ((sums[1] + A["mine"][1]) % 16).any())
        return s.release(att, A)

    def listed(s, A, r, mine): return dict(points=mine, macs={l: s.mac(A, s.j, l, r, mine) for l in A["S"] if l != s.j})

    @step("att", "macs")
    def points(s, att, macs):
        A = s.get(att, "macs")
        s.must(macs_first=all(macs.get(l) == s.mac(A, l, s.j, 1) for l in A["S"] if l != s.j))
        A["step"], A["mine"] = "points", [s.out(A["p"])] + ([] if A["u"] else [s.out(A["pw"])])
        return s.listed(A, 2, A["mine"])

    def fit(s, A, r, lists, macs, values):
        f, g = A["K"]["P"]["f"], A["K"]["g"]
        lists = {**lists, s.j: s.own("own point", A["mine"], lists.get(s.j))}
        O = tuple(sorted(lists))
        s.must(all_points=O == A["S"], point_macs=all(macs.get(l) == s.mac(A, l, s.j, r, lists[l]) for l in O if l != s.j))
        for i, value in enumerate(values):
            ring = lists[s.j][i].ndim == 2
            read = lambda B, x: sum(g.mul(g.weight(l, B, x), lists[l][i]) if ring else weight(l, B, x) * lists[l][i] % Q for l in B) % (16 if ring else Q)
            s.must(degree=all((read(O[:f + 1], l) == lists[l][i]).all() for l in O[f + 1:]), value=(read(O if not s.keeps("degree") else O[:f + 1], 0) == value).all())

    @step("att", "lists", "macs")
    def judge(s, att, lists, macs):
        A = s.get(att, "points")
        if not A["u"] or s.corrupt or s.keeps("low before dither"):
            s.fit(A, 2, lists, macs, [0] * len(A["mine"]))
        if not A["u"]:
            return s.release(att, A)
        s.must(dither_window=s.whole(A))
        A["step"], A["mine"] = "third", [s.out(A["pw"])]
        s.net.show(A["seed"]), s.note("dither", att, dict(A))
        return dict(s.listed(A, 3, A["mine"]), seed=A["seed"])

    @step("att", "seeds", "lists", "macs")
    def third(s, att, seeds, lists, macs):
        A = s.get(att, "third")
        seeds = {**seeds, s.j: A["seed"]}
        s.must(dither_hash=all(H("note", *att, l, seeds.get(l)) == A["notes"][l] for l in A["S"] if l != s.j))
        if seeds.keys() != set(A["S"]):
            raise Refused("fields")
        U = sum(expand(s.net, seeds[l], *att, l, A["bl"]).n for l in A["S"])
        s.fit(A, 3, lists, macs, [(A["chi"][1] @ (A["Wstar"] - U[:len(A["Wstar"])]) % 16)[:, None] * A["K"]["g"].one])
        return s.release(att, A)

    @step("att")
    def early(s, att):
        """A call for the release before Check."""
        A = s.get(att, "opened")
        s.must(check_first=False)
        return s.release(att, A)

    def release(s, att, A):
        s.must(release_window=s.whole(A))
        z = V(ml.centred(A["y"].n) + ml.centred(A["shift"].n), None if A["y"].f is None else A["y"].f + A["shift"].f, 2 ** 20)
        s.note("release", att, dict(A, z=z))
        s.close(att)
        return dict(z=s.out(s.padded(A, z, A["S"], "release") if s.forms("release pad") else z))


def closing(f):
    """A message with other fields closes the attempt or fails the batch too."""
    def run(s, **msg):
        before, out = len(s.net.refused), f(s, **msg)
        if any(r == "fields" for _, _, r in s.net.refused[before:]):
            s.close(msg["att"]) if "att" in msg else s.fail(msg.get("rid"))
        return out
    return run


for name in "terms rounded verdict top bit go part low check sums points judge third early".split():
    setattr(Signer, name, closing(getattr(Signer, name)))
