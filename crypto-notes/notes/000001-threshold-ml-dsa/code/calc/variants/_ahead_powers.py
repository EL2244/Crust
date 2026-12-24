"""The engine for the powers of proofs/pingo-helpers-ahead.md (section 5, Table P and the rows of Table B for it), as steps of the holders of _ahead_parties.py."""
import _shared_coin as coins
from _ahead_parties import *

ROWS.add((9, 9, 4, 5, "ramp", "seeds"))
field = lambda n, *label: obj((num(s[32 * j:32 * j + 32]) >> 1) % P for s in [flow(32 * n, *label)] for j in range(n))


def chain(call): return flow(64, "power-chain", call)


def weights(call, series, top):
    """The same call goes on after its digest: weights by series and then by u from 2 on. The last values serve only a build that also sums u = 1."""
    s = flow(64 + 32 * series * top, "power-chain", call)[64:]
    v = obj((num(s[32 * j:32 * j + 32]) >> 1) % P for j in range(series * top))
    return np.concatenate([obj([0] * series).reshape(-1, 1), v[series * (top - 1):].reshape(-1, 1), v[:series * (top - 1)].reshape(series, -1)], axis=1)


class Own:
    """In place of the ideal powers: each holder runs the engine and reads its own memory."""

    def __init__(s, top): s.top, s.at = top, {}
    def start(s, x, o, points): s.at[o["pid"], x.i] = x, o, x.arm(o, points)

    def result(s, pid, i):
        x, o, _ = s.at[pid, i]
        return (o["pw"]["passed"] or not x.keeps("pass of the powers")) and [w[1:s.top + 1] for w in o["pw"]["mu"]]


class Powered(Ahead):
    def drawn(s, o, n, *label):
        groups = [(U, tuple(j for j in o["S"] if j not in U)) for U in o["lists"]["coin"] if s.i not in U]
        return sum(phi(P, tuple(s.x(o, u) for u in U), s.x(o)) * field(n, s.group(o, G), G, *label) for U, G in groups) % P

    def padded(s, o, terms, *label):
        pads = sum((1 if s.i < j else -1) * field(len(terms), s.pair(j), tuple(sorted((s.i, j))), *label) for j in o["S"] if j != s.i)
        return ints((s.weight(P, o, o["S"]) * terms + pads * s.holds("pads")) % P)

    def mask(s, o, r, n):
        if r == 1 and not s.holds("labels of its own"):
            return obj(o["pw"]["z"])
        m = s.drawn(o, n, "power-mask", o["pid"] if s.holds("name in masks") else 0, r if s.holds("round in masks") else 0)
        return m if s.holds("series in masks") else obj([m[0]] * n)

    def arm(s, o, points): o["pw"] = dict(z=points[1:], mu=[[points[0]] for _ in points[1:]], g=[o["pid"]], calls=[None], short=set(), passed=False)

    def send(s, o):
        """The message of the round after the last reply."""
        e, top = o["pw"], s.net.powers.top
        r, view = len(e["g"]), e["g"][-1] if s.holds("view in pads") else o["pid"]
        if r <= top:
            form = obj(w[r - 1] * z for w, z in zip(e["mu"], e["z"]))
        elif r == top + 1:
            t = weights(e["calls"][top if s.holds("weights after the last power") else top - 1], len(e["z"]), top)
            last, own = top if s.holds("each power in the sum") else top - 1, s.holds("the blind tests its powers")
            form = obj([sum(t[n, u] * (w[1] * w[u - 1] - w[0] * w[u] if own else z * w[u - 1] - w[u]) for n, (w, z) in enumerate(zip(e["mu"], e["z"]))
                            for u in range(2 if own else 1, last + 1) if (n, u) not in e["short"])])
        else:
            g, gp = (e["g"][-1] if s.holds(rule) else o["pid"] for rule in ("view in blinds", "view in pads of the verdict"))
            blind = lambda v: s.drawn(o, 1, "power-blind", g, v if s.holds("a blind for each target") else 0) if s.holds("blind") else obj([1])
            e["y"] = {v: s.padded(o, blind(v) * e["D"], "power-verdict", gp, v if s.holds("target in pads") else 0)[0] for v in o["S"]}
            return {v: y for v, y in e["y"].items() if v != s.i}
        e["m"] = s.mask(o, r, len(form)) * (r <= top or s.holds("mask of the sum"))
        e.setdefault("kept", {})[r] = e["m"]
        return s.padded(o, form - e["m"], "power-pad", r, view)

    def toss_coins(s, o):
        """The engine of _shared_coin.py on the seeds and pair keys of this holder, for four coins of 13 bits."""
        S, key = o["S"], coins.Key(len(o["S"]), o["f"], b"")
        key.sets = {tuple(s.x(o, u) for u in U): s.group(o, tuple(j for j in S if j not in U)) for U in o["lists"]["coin"] if s.i not in U}
        key.pairs = {tuple(sorted((s.x(o), s.x(o, j)))): s.pair(j) for j in S if j != s.i}
        o["cn"] = dict(run=coins.signer(key, s.x(o), o["pid"], 4, (tuple(s.x(o, j) for j in o["A"][0]),), 12, 21), passed=False)
        return next(o["cn"]["run"])

    @step("h", "names")
    def listed(s, h, names):
        Ahead.listed.__wrapped__(s, h, names)
        o = s.pools[h]
        return dict(power=s.send(o) if o["coin_form"] else None, coins=s.toss_coins(o) if getattr(s.net, "both", False) else None)

    def reply(s, **message):
        """A reply in step 2. A refusal, also one for another field, closes the pool."""
        out, o = s.take_reply(**message), s.pools.get(message.get("h"))
        if s.keeps("a refusal closes the pool") and out is None and o:
            o["turn"] = None
        return out

    @step("h", "engine", "reply", "r?")
    def take_reply(s, h, engine, reply, r=None):
        o = s.pools.get(h)
        base(s, o and o["turn"] == "roots")
        s.need(engine_of_the_form=engine == "coins" or engine == "powers" and o["coin_form"])
        e, top = o.get({"coins": "cn", "powers": "pw"}.get(engine)), s.net.powers.top
        if not e or e["passed"]:
            raise Refused("base")
        if engine == "coins":
            if type(reply) is not np.ndarray:
                raise Refused("base")
            try:
                return e["run"].send(reply)
            except StopIteration as end:
                base(s, end.value and end.value[0])
                e.update(passed=True, d=end.value[1])
                return True
        s.need(one_reply_for_each_round=r in (None, len(e["g"])))
        r = r or len(e["g"])
        if r == top + 2 == len(e["g"]):
            base(s, below([reply], 1, P))
            s.need(own_term_cancels=(reply + e["y"][s.i]) % P == 0)
            e["passed"] = True
            return True
        if not (1 <= r <= min(len(e["g"]), top + 1) and type(reply) is list):
            raise Refused("base")
        count = len(e["z"]) if r <= top else 1
        s.need(count_of_values=len(reply) == count, values_below_P=all(type(v) is int and 0 <= v < P for v in reply))
        del e["g"][r:], e["calls"][r:]
        if getattr(s.net, "skips", False):      # a build that leaves a missing place out of the sum; else the missing value reads as zero
            e["short"] |= {(n, r) for n in range(len(reply), count)}
        wires = (obj((reply + [0] * count)[:count]) + e["kept"][r]) % P
        if r <= top:
            e["mu"] = [w[:r] + [int(y)] for w, y in zip(e["mu"], wires)]
        else:
            e["D"] = wires
        e["calls"].append((r, e["g"][-1], reply)), e["g"].append(chain(e["calls"][-1]))
        return s.send(o)

    @step("h")
    def roots(s, h):
        base(s, h in s.pools and s.pools[h].get("cn", dict(passed=True))["passed"])
        return Ahead.roots.__wrapped__(s, h)

    def laid(s, *a):
        out = super().laid(*a)
        s.last_claim = out[1]
        return out

    @step("h", "b", "k", "scores")
    def prove(s, h, b, k, scores):
        """A cheater that knows the coin moves one value of the first level."""
        m = Ahead.prove.__wrapped__(s, h, b, k, scores)
        if s.corrupt and "coins" in s.lie:
            (X, Y, Z), z = s.last_claim, s.lie["coins"][b // s.pools[h]["m"]]
            gap = Z - sum(FP.dot(s.rows(X, t), s.rows(Y, t)) for t in range(4))
            m["g"][3] = int(m["g"][3] - value(P, first_level(4)[3], z) * int(gap[0, 0]) * pow(value(P, first_level(4)[2][3], z), -1, P)) % P
        return m


class Drive(Leave):
    """The coordinator. It adds the messages of each round, and keeps the sums."""

    def pw(r, i): return r.K[i].pools[r.h[i]]
    def sums(r, sent): return ints(sum(obj(m) for m in sent.values()) % P)

    def tell(r, stage, engine, make, who=None):
        out = {}
        for i in who or r.S:
            m = r.edit(stage, i, dict(h=r.h[i], engine=engine, **make(i)))
            if m is not None and (y := r.K[i].reply(**m)) is not None:
                out[i] = y
        return out

    def beside(r):
        """One round of the engine for coins, if it runs."""
        if sent := r.tossed:
            last = isinstance(sent[r.S[0]], dict)
            got = r.tell("coins", "coins", lambda i: dict(reply=coins.xor([m[r.S.index(i) + 1] for j, m in sent.items() if j != i] if last else list(sent.values()))))
            r.tossed, r.rounds, r.minted = {} if last or len(got) < len(r.S) else got, r.rounds + 1, got if last else {}

    def engine(r, sent):
        S, top = r.S, r.net.powers.top
        r.first, r.tau, r.told, r.log = sent, {}, {}, []
        for r.n in range(1, top + 2):
            r.beside()
            r.tau[r.n] = r.sums(sent)
            r.told[r.n] = reply = r.edit("reply", r.n, r.tau[r.n])
            if again := r.edit("before", r.n, None):
                r.early = r.tell("power", "powers", lambda i: dict(reply=again))
            sent = r.tell("power", "powers", lambda i: dict(reply=reply, **dict(r=r.n) if again else {}))
            r.log.append(sent)
            if len(sent) < len(S):
                return {}
        r.y = sent
        r.beside()
        return r.tell("verdict", "powers", lambda i: dict(reply=sum(m[i] for j, m in sent.items() if j != i) % P))

    def ask(r, stage, who, make, handle=True):
        out = super().ask(stage, who, make, handle)
        if stage == "listed" and len(out) == len(r.S):
            r.tossed, r.rounds, r.minted = {i: m["coins"] for i, m in out.items() if m["coins"] is not None}, 0, {}
            r.passed = r.engine({i: m["power"] for i, m in out.items()}) if out[r.S[0]]["power"] else {}
            while r.tossed:
                r.beside()
        return out
