"""A lying coordinator, and the ways of cheaters, for robust_pingo_inputs.py."""
from _robust_pingo_lead import *


def group(net, f=2, C=(1, 2), layer=None, desc=None, odd={}, sets=None):
    """A key and its parties. The hosts approve the messages of the run for each set, or for these sets only."""
    net.deal(f, C, layer, desc)
    K = {i: Signer(net, i, **odd.get(i, {})) for i in net.pub.all}
    if not Party(net, "host").keeps("approval for each set"):
        sets = [net.pub.all[:net.pub.T]]
    for x in K.values():
        x.approvals = [((net.pub.kid, b"", b"message %d" % n), S) for n in range(40) for S in sets or [None]]
    return K


def blk(s, link, m): return s.L(link)["pools"][m["pid"]]["blocks"][m["b"]]
def silent(*a): return None
def lies(K, i, **ways): K[i].lie.update(ways)
def mute(K, i): lies(K, i, **dict.fromkeys("begin start roots toss commit spin reveal score prove answer enter tie check look singles differ own gate sums opens keys below".split(), silent))


def nth(n, way):
    """The n-th request of this step meets the lie."""
    def count(s, link, m, run):
        seen = vars(s).setdefault("seen", [])
        seen.append(count)
        return way(s, link, m, run) if seen.count(count) == n else run()
    return count


def bent(kind):
    def way(s, link, m, run):
        out = run()
        shown = s.L(link)["pools"][m["pid"]]["shown"][kind, m["blocks"][0] if kind == "turn" else 0]
        shown["poly"] = [(out[0] + 1) % Q] + out[1:]
        return shown["poly"]
    return way


def moved(by):
    def way(s, link, m, run):
        out = run()
        blk(s, link, m)["told"] = {k: (o + by * UNIT) % Q for k, o in out.items()}
        return blk(s, link, m)["told"]
    return way


def shifted(toward=None):
    """A false response. With toward, a false sketch toward this party hides it in the tie."""
    def way(s, link, m, run):
        x, u = blk(s, link, m), np.full(s.pub.L.ny, 400000)
        x["shift"] = u
        if toward:
            x["bend"] = {toward: lambda dl: side(s.i, toward) * dot(s.pub.omega(dl), u)}
        return run()
    return way


class Liar(Lead):
    """It runs the steps of the honest coordinator one by one, and changes what it likes."""

    def __init__(s, net, K, sizes=(3,) * 8, S=None, link="liar"):
        super().__init__(net, K, sizes, link, audits=0, checks=0)
        s.corrupt, s.S, s.log = False, S or net.pub.all[:net.pub.T], {}
        s.good = [i for i in s.S if i not in net.C]

    def drive(s, run, until=None, edit=lambda i, st, m: m, again={}):
        try:
            asks = next(run)
            while not any(st == until for st, _ in asks.values()):
                got = {to: again[st][to] if st in again else s.K[to[0] if isinstance(to, tuple) else to].serve(s.link, st, **edit(to, st, m)) for to, (st, m) in asks.items()}
                s.log[next(iter(asks.values()))[0]] = got
                asks = run.send(got)
        except StopIteration:
            pass

    def made_pool(s, stays=None, **k):
        p = dict(S=s.S, turned=[], singles={}, first={}, ready=False)
        s.drive(s.pool(p, stays), **k)
        return p

    def scored(s, p, b, msg=0, turn=True, **k):
        """A block after step 7, or None."""
        s.event = s.halted = False
        if turn:
            s.drive(s.turn(p, [b]), **k)
        if p["turned"]:
            x, s.messages = p["turned"].pop(), (lambda n: msg) if msg else s.messages
            s.drive(s.block(p, x), until="prove", **k)
            return x if "scores" in x else None

    def blocks(s, p): return filter(None, (s.scored(p, b) for b in range(len(s.sizes))))
    def gap(s, p, x, k, skip=()): return (s.pub.window[0] - p["d"][x["b"]][k] - sum(x["scores"][i][k] for i in s.S if i not in skip)) % Q
    def out(s, p, x): return [k for k in x["c"] if not s.pub.passes(p["d"][x["b"]][k] + sum(x["scores"][i][k] for i in s.S))]
    def inside(s, p, x): return [k for k in x["c"] if x["c"][k][0] and k not in s.out(p, x)]

    def proved(s, p, x, k, scores=lambda i, o: o):
        o = {i: x["scores"][i][k] for i in s.S}
        got = {i: s.K[i].serve(s.link, "prove", pid=p["pid"], b=x["b"], k=k, mode="sign", scores=scores(i, dict(o))) for i in s.S}
        if all(got.values()) and all("g0" in y for y in got.values()):
            return {i: dict(y, o=scores(i, dict(o))[i], v=blk(s.K[i], s.link, dict(pid=p["pid"], b=x["b"]))["own"] if i in s.net.C else
                            s.pub.brief(p["pid"], x["b"], p["tr"], i, x["ct"], k, "sign", x["c"][k][0], o[i], y["proof"])) for i, y in got.items()}

    def remake(s, p, x, i, v):
        """A cheater shows its value on another summary."""
        return s.K[i].show(s.K[i].L(s.link)["pools"][p["pid"]], {}, "proof", x["b"], v, dict(v=v))

    def answered(s, p, x, k, got, edit=lambda i, items: items, whole=True):
        """Replies of the honest signers to step 9. The view lists the summaries in got."""
        S = s.S
        for i in s.net.C & got.keys():  # the cheaters answer on this view
            blk(s.K[i], s.link, dict(pid=p["pid"], b=x["b"])).update(own=got[i]["v"], g0=got[i]["g0"])
        x["vw"] = H("view", x["ct"], k, "sign", x["c"][k][0], [(s.pub.sm(y["v"]), y["g0"]) for _, y in sorted(got.items())])
        x["poly"] = [sum(coin(x["vw"], j) * y["poly"][n] for j, y in got.items()) % Q for n in range(s.pub.f)]
        reads = lambda i, j: 0 < (S.index(i) - S.index(j)) % len(S) <= s.pub.f and (whole or j not in s.net.C)
        items = lambda i: {j: dict(g0=y["g0"], **(dict(proof=y["proof"], o=y["o"]) if reads(i, j) else dict(v=y["v"]))) for j, y in got.items()}
        return {i: s.K[i].serve(s.link, "answer", pid=p["pid"], b=x["b"], items=edit(i, items(i)), poly=x["poly"]) for i in S}

    def released(s, out): return all(out[i] and "m" in out[i] for i in s.good)

    def signs(s, x, k, out):
        """True if the responses add up to a signature that the verifier takes."""
        if all(y and "m" in y for y in out.values()):
            sig = s.pub.L.combine(x["mu"], *x["c"][k], sum(y["m"] for y in out.values()) % Q, len(s.S))
            return bool(sig) and s.pub.L.verify(s.pub.rec["pk"], x["ctx"], x["msg"], sig)

    def dig(s, i, end, n, count):
        """It leads one end down to the leaf n."""
        span = (0, count)
        if not s.K[i].serve(s.link, "sums", end=end):
            return None
        for r in range(1, 9):
            part, span = next((a, x) for a, x in enumerate(parts(*span)) if x[0] <= n < x[1])
            if span[1] - span[0] == 1:
                return s.K[i].serve(s.link, "opens", end=end, part=part)
            s.K[i].serve(s.link, "sums", end=end, part=part, round_=r)

    def hidden(s, i, end):
        names = s.pub.leaves(dict(kind=end[1], S=s.S, p=end[3], j=end[4], body={}))
        got = s.dig(i, end, names.index(tuple(s.good)), len(names))
        return bool(got) and got["leaf"] in s.net.hidden

    def both_sign(s, p, b, kind, reply):
        """The honest parties 1 and 2 as owner and other end. True if a hidden check seed opens."""
        if not reply or reply.get("owner") != 1:
            return False
        own = s.K[1].serve(s.link, "own", pid=p["pid"], kind=kind, b=b, j=2, complaint=reply["claim"])
        return bool(own) and s.hidden(1, (p["pid"], kind, b, 1, 2))

    def complained(s, p, x, got, j=2): return s.K[j].serve(s.link, "singles", pid=p["pid"], kind="proof", b=x["b"], polys={o: y["poly"] for o, y in got.items() if o != j})

    def reads_scores(s, p, x, keys):
        """True if these pool keys, with those of the cheaters, give the scores of all honest signers."""
        for i in s.net.C & set(s.S):
            keys = keys | s.K[i].L(s.link)["pools"][p["pid"]]["keys"]
        rho = lambda i, k: sum(val(keys.get(G, b""), "bit", x["b"], k, i) for G in s.pub.inside(s.S, i))
        return all((x["scores"][i][k] + rho(i, k)) % Q == UNIT * s.net.truth[p["pid"], x["b"], k, i] for i in s.good for k in x["c"])


def first_call(net, K, **k):
    """A lying coordinator, a pool, and a block with an attempt in the window."""
    L = Liar(net, K, **k)
    p = L.made_pool()
    return next(((L, p, x, L.inside(p, x)[0]) for x in L.blocks(p) if L.inside(p, x)), None)
