"""Parties for sealed_glaze_inputs.py: the calls of plain Glaze, and the sealed form around them (proofs/resets-glaze.md, Table B; proofs/resets-lift-glaze.md, Table B).

Values of a pool are linear forms, as in _glaze_inputs.py. Strings, nodes, coins, tags, MACs and link keys are hashes on the inputs that the tables name.
The engine is a stand-in with five rounds and a delivery, private slots and tags. Its products, the check of the links, the argument and ML-KEM are ideal.
One test of this engine reads a secret bit beside an opened value that the coordinator may change. The lattice engine has no such test (specs/moulin-unaided-engine.md, E2 to E5):
its tests on secrets of the run read own values, tosses that round 1 binds, and opened values that an echo has covered.
Score takes no bytes and has no dither, only Pool1 has a cap, and all proofs have one length.
A proof opens a leaf under the mask of its block, and places of one row that holds kappa. The row is a line with one open place, or has the size of a row of the argument.
A seal adds its stream to forms and is an exclusive or on bytes. With xor set, two forms under one stream show nothing until one of them is known.
"""
import copy

from _glaze_inputs import LINK, P, ZERO, Forms, Vectors, World, exponential, far, inside
from _inputs_kit import *

BITS, CALLS = 16, {"D+P1": ("D", "P1"), "P7+C": ("P7", "C")}
BLOCK, PRIVATE = ("C", "R", "S", "Pr", "A"), ("E2", "E3", "D+P1")
TURN = dict(zip(BLOCK, ("fresh", "committed", "bound", "scored", "proved")))
forms = lambda n: np.array([Lin()] * n, object)
number = lambda *a: int.from_bytes(H(*a), "little")


class Net2(World):
    def __init__(n, seed=0, drop=(), real=False, xor=False):
        super().__init__(seed, drop, real)
        n.real, n.holders, n.lists, n.secret_, n.bad, n.engines, n.named, n.replies = real, {}, {}, {}, set(), {}, set(), {}
        n.xor, n.ranked, n.late, n.prove_takes = xor, False, {}, False      # the last is the variant in which Prove takes bytes
        n.row = 1, 1, P - 1      # entries, random values and places of a row; a proof opens as many places as there are random values
        n.tell(ZERO)

    def fixed(n, *groups):
        n.ranked = True
        if not n.xor:
            return super().fixed(*groups)
        known, seen, shut = n.close(), n.forms, {}
        pads = {v for (k, label, _), v in n.var.items() if k not in known and label.startswith("['G'")}
        n.forms = [x for x in seen if not pads & x.c.keys()]
        for x in seen:
            for v in (pads & x.c.keys()) if len(pads & x.c.keys()) == 1 else ():
                shut.setdefault(v, []).append(Lin({u: c for u, c in x.c.items() if u != v}))
        while True:
            flat = [(v, x) for v, xs in shut.items() for x in xs]
            opens = {v for (v, _), r in zip(flat, super().fixed(*([x] for _, x in flat))) if r}
            if not opens:
                break
            n.forms += [x for v in sorted(opens) for x in shut.pop(v)]
        out, n.forms = super().fixed(*groups), seen
        return out

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        ek in n.sks and n.rule((n.sks[ek], ct), coins)      # the receiver reads the coins, as in ML-KEM
        return ct, ss

    def note(n, kind, i, *x): n.secret_.setdefault(kind, set()).update((i, y - y.c.get(0, 0)) for y in x)      # a known shift gives no new secret

    def shown(n):
        """What the view fixes on honest parties: shares of coins, scores, directions, kappa, shares of the key, or a release on a message that was not approved."""
        kinds, out = sorted(n.secret_), {}
        for i, content, k, msg, z in n.answers:
            out.setdefault((content, k, msg), {})[i] = z
        loose = [[sum(z.values())] for (_, _, msg), z in out.items() if not n.real and not all((i, msg) in n.approved for i in z) and len(z) == n.honest]
        got = n.fixed(*(list({y for i, y in n.secret_[k] if i not in n.bad}) for k in kinds), *loose)
        return {k for k, x in zip(kinds + ["forgery"] * len(loose), got) if x}

    def covered(n, time=True):
        """Each list has a good signer. With time, no listed string rests only on links to this signer that were taken after its fall."""
        early = lambda j, x: not time or all(j not in n.late.get(y, ()) for y in x.items())
        return all(any(j not in n.born and n.holders.get((j, u), 0) <= 1 and early(j, x) for j, u in x.items()) for x in n.lists.values())

    def slots(n, tokens, row, count):
        """The ideal part of the engine. It draws the coins once for a list of tokens, and gives the slots that fit them."""
        key = ("slots", *tokens.values())
        if key not in n.engines:
            own = [n.engines.get(t) for t in tokens.values()]
            if any(x is None or len(x["r"]) != count for x in own):
                return None
            E = [n.hidden(exponential(n.rng.choice([1, -1], row["n"] + 2), row["n"], far(row))) for _ in range(count)]
            out = {j: np.array([Lin(int(x)) for x in n.rng.integers(0, P, count)], object) for j in tokens}
            first = next(iter(tokens))
            out[first] = out[first] + np.array(E, object) - sum(x["r"][:, 0] for x in own) - sum(out.values())
            n.engines[key] = dict(out=out, E=E, mu=sum(x["r"][:, 1:] for x in own), z=[n.val(x) for x in sum(x["o"] for x in own)])
        return n.engines[key]


def shape(net, call, m, A, K):
    """The body of a refusal, which has the length of a body that passes."""
    b, cells, z = (lambda k=1: [bytes(32)] * k), np.zeros(1536 if net.real else 4, np.int64), np.zeros(1280, np.int64) if net.real else forms(1)
    proof = dict(view=b(1) + [Lin(), Lin()], link=forms(LINK), opened=forms(2 + LINK), point=[Lin()] * (2 * net.row[1]), tree=b(A // K + A), token=bytes(32))
    return dict(E0=b(), E1=b(), E2=[forms(BITS), b(m - 1)], E3=b(), E4=b(m - 1), P1=b(3), P2=b(), P3=forms(A * LINK), P4=b(), P5=b(), P6=b(), P7=[],
                C=[bytes(32), [cells] * K], R=b(), S=forms(K), Pr=proof, A=z)[call]


def size(x):
    if isinstance(x, dict):
        return sum(map(size, x.values()))
    return len(x) if isinstance(x, bytes) else 2 if isinstance(x, (Lin, int, np.integer)) else sum(map(size, x))


def cover(net, key, x, sign=1, at=None):
    """x plus the stream of key, or less it. Places count bytes, and zeros show the stream at their places."""
    at = at or [0]
    if isinstance(x, dict):
        return {k: cover(net, key, v, sign, at) for k, v in x.items()}
    if isinstance(x, (list, tuple)) or isinstance(x, np.ndarray) and x.dtype == object:
        out = [cover(net, key, y, sign, at) for y in x]
        return np.array(out, object) if isinstance(x, np.ndarray) else out
    place, at[0] = at[0], at[0] + size(x)
    if isinstance(x, Lin):
        return x + sign * net.stream(key, 1, "G", place)[0]
    if isinstance(x, np.ndarray):
        return x ^ np.frombuffer(flow(8 * len(x), "G", key, place), np.int64)
    if sign == 1 and len(x) == 32:
        part = net.F(key, "place", place)
        net.rule((part,), x)
        x == ZERO and net.show([part] + [net.stream(key, 1, "G", place + t)[0] for t in range(0, 32, 2)])
    return xor(x, flow(len(x), "G", key, place))


def sealing(net, tau, S, i, tags):
    total = functools.reduce(xor, tags, ZERO)
    net.rule(tuple(tags), total)
    return net.F(total, "seal", *(() if "stream node" in net.drop else (tau, S, i)))


class No(Exception):
    """A call refuses. The argument is the party that it names, or 0."""


def must(*tests, who=0):
    if not all(tests):
        raise No(who)


class Plain:
    """The calls of the plain form at one party, on its entry. A call reads this state, its fields and its bytes."""

    def __init__(s, net, i, entry, S, B, cap):
        s.net, s.i, s.e, s.S, s.B, s.cap, s.row = net, i, entry, S, B, cap, entry["row"]
        s.K, s.A, s.others = s.row["K"], B * s.row["K"], [j for j in S if j != i]
        s.round, s.coins, s.at, s.blocks, s.pid, s.kept, s.sent, s.tree = 0, None, 0, {}, None, None, [None], None

    def hedge(s, call, x, *request): return s.net.join((s.e["own"], x), "hedge", s.i, call, request)
    def tags(s): return [s.net.F(s.e["pair"][j], "engine", s.th, s.i, j) for j in s.others]
    def heard(s, tags): return list(tags) == [s.net.F(s.e["pair"][j], "engine", s.th, j, s.i) for j in s.others]
    def zero(s, count, *label): return sum((1 if s.i < j else -1) * s.net.stream(s.e["pair"][j], count, *label) for j in s.others)
    def end(s): s.round, s.coins, s.at, s.blocks = None, None, None, {}

    def engine(s, r, x, common, private):
        n, s.round = s.net, None      # a refusal ends the engine
        if r == 0:
            s.seed = s.hedge("E", x, s.e["g"], s.S, s.B)
            out = s.sent = [n.F(s.seed, "nonce")]
        if r == 1:
            must(common[s.i] == s.sent[0])
            s.th = s.sid = H("sid", s.e["g"], s.S, s.B, common)
            key = n.F(s.seed, "run", s.sid)
            s.r, s.o, s.bits = n.stream(key, s.A * (1 + LINK), "r").reshape(s.A, -1), n.stream(key, BITS, "o"), [b & 1 for b in flow(BITS, key)]
            out = s.sent = [n.F(key, "token")]
            n.engines[out[0]] = dict(r=s.r, o=s.o)
        if r == 2:
            must(common[s.i] == s.sent[0])
            s.th, s.box, s.share = H(s.th, common), n.slots(common, s.row, s.A), s.r.copy()
            must(s.box)
            s.share[:, 0] += private
            out = [s.o, s.tags()]
        if r == 3:
            must(s.heard(private), *(b == 0 or z == t for b, z, t in zip(s.bits, common, s.box["z"])))
            s.th = H(s.th, common)
            out = s.sent = [s.th]
        if r == 4:
            must(*(y == s.th for y in common.values()))
            out = s.tags()
        if r == 5:
            must(s.heard(private))
            s.pid = H("pool", s.th)
            s.coins = s.share + s.zero(s.share.size, "pads", s.pid).reshape(s.share.shape)
            return n.note("coin", s.i, *s.coins[:, 0])
        s.round = r + 1
        return out

    def turn(s, now):
        must(s.at == now)
        s.at += 1

    def P1(s, x, pid, S, B, last=None):
        n, coins = s.net, s.coins
        must(s.at == 0, coins is not None, pid == s.pid, tuple(S) == s.S == s.e["S"], B == s.B, pid != last)
        s.coins, s.at, key, count = None, 1, s.hedge("P1", x, pid), iter(range(10 ** 6))
        draw = lambda size=32: n.F(key, next(count), size=size)
        if any(number(key, t) % 2 ** s.cap == 0 for t in range(12)):      # twelve loops whose tries pass with chance 1/2, under the cap of the build
            s.end()
            raise No(0)
        s.kept, s.secret, s.check = coins, draw(), draw()
        s.blocks = {b: dict(at="fresh", seed=draw(), g={k: n.alg.latent(draw) for k in range(b * s.K, b * s.K + s.K)}) for b in range(B)}
        s.tree = [n.hash("block", pid, s.i, b, y["seed"]) for b, y in s.blocks.items()]
        s.tree += [n.hash("leaf", pid, s.i, k, g, coins[k], draw()) for y in s.blocks.values() for k, g in y["g"].items()]
        s.sent = [H("root", s.tree), H("toss", pid, s.i, s.secret), H("check", pid, s.i, s.check)]
        return s.sent

    def P2(s, x, **got):
        must(s.at == 1, got["list"][s.i] == s.sent)
        s.at, s.list = 2, got["list"]
        return [s.secret]

    def opens(s, word, t, got): [must(H(word, s.pid, j, y) == s.list[j][t], who=j * (j != s.i)) for j, y in got.items()]

    def P3(s, x, **got):
        must(s.at == 2, s.kept is not None)
        s.opens("toss", 1, got["list"])
        s.at, s.toss = 3, H("seed", s.e["g"], s.pid, s.list, got["list"])
        s.lam = np.array([number(s.toss, t) % P for t in range(LINK)], object)
        s.link = s.kept[:, 1:] + s.kept[:, :1] * s.lam
        return s.link.ravel()

    def P4(s, x, links):
        s.turn(3)
        s.links = links
        return [s.check]

    def P5(s, x, **got):
        must(s.at == 4)
        s.opens("check", 2, got["list"])
        s.at, s.salt = 5, s.hedge("P5", x, s.pid)
        s.sent = [H("share", s.pid, s.i, s.salt)]
        return s.sent

    def P6(s, x, **got):
        must(s.at == 5, got["list"][s.i] == s.sent[0])
        s.at, s.shares = 6, got["list"]
        return [s.salt]

    def P7(s, x, **got):
        must(s.at == 6)
        [must(H("share", s.pid, j, y) == s.shares[j], who=j * (j != s.i)) for j, y in got["list"].items()]
        if list(s.links) != [s.net.val(y) for y in (s.box["mu"] + np.array(s.box["E"], object)[:, None] * s.lam).flat]:
            s.end()
            raise No(0)
        s.at = 7
        return []

    def block(s, pid, b, now, then):
        must(s.at == 7, pid == s.pid, b in s.blocks, s.kept is not None)
        y = s.blocks[b]
        must(y["at"] == now)
        y["at"] = then or now
        return y

    def wipe(s, b, tree=False):
        s.blocks[b] = dict(at="used")
        s.tree = None if tree else s.tree

    def fresh(s, size=32):
        s.drawn += 1
        return s.net.F(s.stream, s.drawn, size=size)

    def C(s, x, pid, b):
        y, a = s.block(pid, b, "fresh", "committed"), s.net.alg
        s.stream, s.drawn = s.hedge("C", x, pid, b), 0
        y["pad"] = s.fresh()
        y["cm"], draws = H("pad", pid, s.i, b, y["pad"]), {k: a.nonce(s, g, s.e, s.e["pub"]) for k, g in y["g"].items()}
        y["y"] = {k: v[0] for k, v in draws.items()}
        return [y["cm"], [(w + a.pad(pid, s.i, b, y["pad"], k)) % 1024 for k, (_, w) in draws.items()]]

    def R(s, x, pid, b, msg, cms, sums, approved=True):
        must(approved)
        y = s.block(pid, b, "committed", None)
        must(cms[s.i] == y["cm"], *(0 <= w.min() and w.max() < 1024 for w in sums))
        y.update(at="bound", msg=msg, cms=cms, sums=sums, content=H("content", pid, s.toss, b, s.S, msg, cms, sums))
        return [y["pad"]]

    def S_(s, x, pid, b, seeds):
        y, n, a = s.block(pid, b, "bound", None), s.net, s.net.alg
        [must(H("pad", pid, j, b, v) == y["cms"][j], who=j * (j != s.i)) for j, v in seeds.items()]
        y["c"] = {k: a.steer(s.e["pub"], y["msg"], (w - sum(a.pad(pid, j, b, v, k) for j, v in seeds.items())) % 1024, len(s.S)) for k, w in zip(y["g"], y["sums"])}
        theta = {k: n.stream(y["g"][k], 1, "score", s.toss, k, c)[0] for k, c in y["c"].items() if c is not None}
        n.num.update({next(iter(t.c)): a.score(s.toss, s.i, k, y["g"][k], y["c"][k], s.e, s.row) % P for k, t in theta.items()})
        n.note("score", s.i, *theta.values())
        y["at"], y["o"] = "scored", {k: s.kept[k, 0] + theta[k] if k in theta else Lin() for k in y["g"]}
        return np.array(list(y["o"].values()), object)

    def claim(s, y, j, k, o, link, tree): return H("claim", j, y["content"], k, y["c"][k], s.toss, s.net.enc([o, link]), tree)

    def Pr(s, x, pid, b, k, scores):
        must(b * s.K <= k < b * s.K + s.K)
        y, n = s.block(pid, b, "scored", "used"), s.net
        must(y["c"][k] is not None, len(scores) == len(s.S), all(j in scores for j in s.S), scores.get(s.i) == n.val(y["o"][k]), inside(s.row, sum(scores.values())), s.tree)
        (entries, hidden, places), at = n.row, {}
        way, kappa, start = n.stream(y["g"][k], 1, "way"), n.stream(s.e["kappa"], entries, "kappa"), s.hedge("Pr", x, pid, b, k)
        n.note("direction", s.i, *way), n.note("kappa", s.i, *kappa)
        n.met.add("first solution")
        found = 0 if "first solution" not in n.drop else int(n.rng.integers(1 << 20))      # a search on many threads returns any solution
        row, token = [next(iter(v.c)) for v in (*kappa, *n.stream(y["seed"], hidden, "line"))], n.F(start, "token", y["content"])
        for t in range(10 ** 6):
            if len(at) < hidden:
                place = 1 + number(start, y["content"], found, t) % places
                at[place] = Lin({v: pow(place, e, P) for e, v in enumerate(row)})
            else:
                break
        n.proved[token] = s.claim(y, s.i, k, y["o"][k], s.link[k], s.tree)
        y.update(at="proved", k=k, asked=scores)
        return dict(view=[y["content"], Lin(k), y["o"][k]], link=s.link[k], opened=np.concatenate([way, s.kept[k]]) - n.stream(y["seed"], 2 + LINK, "mask"),
                    point=[v for place, value in at.items() for v in (Lin(place), value)], tree=s.tree, token=token)

    def A_(s, x, pid, b, replies, own=None):
        y, n = s.block(pid, b, "proved", "used"), s.net
        k = y["k"]
        for j, r in replies.items():
            must(n.enc(r["view"]) == [y["content"], k, y["asked"][j]])
            must(H("root", r["tree"]) == s.list[j][0], n.proved.get(r["token"]) == s.claim(y, j, k, r["view"][2], r["link"], r["tree"]), who=j)
        must([n.val(v) for v in s.link[k] + sum(r["link"] for r in replies.values())] == list(s.links[k * LINK:k * LINK + LINK]))
        z = n.alg.respond(y["y"][k], y["c"][k], s.e["share"], s.row)
        s.i in n.bad or n.answers.append((s.i, y["content"], k, y["msg"], z if n.real else z[0]))
        return n.alg.cut(z + sum((1 if s.i < j else -1) * n.alg.mask(s.e["pair"][j], "mask", y["content"], k) for j in s.others))

    def call(s, name, x, fields): return getattr(s, dict(S="S_", A="A_").get(name, name))(x, **fields)


COVERED = ("row", "g", "S", "share", "kappa", "pair", "own")


def tag(net, host, e):
    more = [x for rule, x in (("tag on keys", (e.get("star"), e.get("stars"))), ("tag on form", e["form"]), ("tag on kem", (e.get("dk"), e.get("eks")))) if rule not in net.drop]
    net.met |= {"tag on keys", "tag on form", "tag on kem"}
    return H("tag", host, net.enc([e[k] for k in COVERED]), more)


class Dealer(Party):
    def keys(s, N, fault, plain_=()):
        """The keys of the compiler. fault names the pairs at which the source gives zeros, or repeats the key of another pair or party. plain_ holds the pair keys and own key of each party."""
        star, stars = {i: s.fresh() for i in range(1, N + 1)}, {(i, j): s.fresh() for i in range(1, N + 1) for j in range(i + 1, N + 1)}
        stars |= {p: ZERO if q is None else (star | stars)[q] for p, q in fault.items()}
        mine = {i: [x for p, x in stars.items() if i in p] + [star[i], *dict(plain_).get(i, ())] for i in star}
        s.need(no_zero_key=all(ZERO not in x for x in mine.values()), keys_apart=all(len(set(x)) == len(x) for x in mine.values()))
        s.kept = [] if s.keeps("dealer erases") else [star, stars]
        return {i: dict(star=star[i], stars={sum(p) - i: x for p, x in stars.items() if i in p}) for i in star}

    def deal(s, row, form, fault=()):
        n, a, N = s.net, s.net.alg, row["N"]
        rho, S = s.fresh(), range(1, N + 1)
        while True:
            piece = {i: a.stock(s.fresh(64)) if n.real else n.stream(s.fresh(), 1, "piece") for i in S}
            kappa = {i: a.check(x.astype(float) if n.real else x, row) for i, x in piece.items()}
            if None not in kappa.values():
                break
        n.real or [n.note("key", i, x[0]) for i, x in piece.items()]
        t = np.concatenate([np.zeros(2816, np.int64), a.image(rho, sum(piece.values()))]) if n.real else n.stream(s.fresh(), 1, "image")
        pub, pair, kem = a.public(rho, t, row) | dict(row=row), {(i, j): s.fresh() for i in S for j in S if i < j}, {i: n.pair("kem") for i in S}
        own = {i: s.fresh() for i in S}
        more = s.keys(N, dict(fault), {i: [own[i]] + [x for p, x in pair.items() if i in p] for i in S}) if form != "plain" else {i: {} for i in S}
        if form == "links" and not s.keeps("maker erases"):
            s.kept.append([x[0] for x in kem.values()])
        return {i: dict(row=row, g=H("group", pub["pk"]), S=tuple(S), pub=pub, share=piece[i], rest=piece[i].astype(float) if n.real else piece[i], kappa=kappa[i], own=own[i], form=form,
                        pair={sum(p) - i: x for p, x in pair.items() if i in p}, **more[i], **(dict(dk=kem[i][0], eks={j: y[1] for j, y in kem.items()}) if form == "links" else {})) for i in S}


class Host(Party):
    """A party with its disk. A store is an entry under its tag."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.key, s.store, s.last, s.count, s.doubts, s.procs = net.rng.bytes(32), None, None, 0, False, []

    def take(s, entry, build="one"):
        s.store = dict(entry=entry, tag=tag(s.net, s.key, entry), build=build, runs=[])
        s.corrupt and s.net.show(entry)

    def upgrade(s, more):
        """Keys of the compiler that come after the deal."""
        if s.keeps("one deal"):
            return s.net.refused.append((s.name, "upgrade", "one deal"))
        s.take(s.store["entry"] | more | dict(form="sealed"))
        return True

    def start(s, store=None, build="one"):
        store = store or s.store
        if store["tag"] != tag(s.net, s.key, store["entry"]):
            return s.net.refused.append((s.name, "start", next(r for r, k in (("tag on form", "form"), ("tag on kem", "dk"), ("tag on keys", "stars")) if store["entry"].get(k) != s.store["entry"].get(k))))
        # A start on an old store is no copy. If the store holds a process, its party is good no longer, and this is what the rule on memory prevents.
        p = store["runs"][0].twin(False) if store["runs"] else Proc(s, store["entry"], build, store["build"])
        store["runs"] or s.procs.append(p)
        s.count += 1
        p.count = s.count
        return p

    def save(s, p): return s.store | dict(runs=[] if s.keeps("memory only") else [p.twin(False, False)])

    def falls(s):
        """A read of disk and memory."""
        s.net.bad.add(s.name)
        s.net.show([s.store["entry"], s.key] + [p.memory() for p in s.procs])


def node(forms_, parent, name, common, digests):
    if name == "A":
        common = [[x["pid"], x["b"], x.get("told") if not forms_("formed digests") and "told" in x else {j: H("reply", r) for j, r in x["hashed"].items()} | x["own"]] for x in common]
    if name == "R" and not forms_("whole request"):
        common = [{k: v for k, v in x.items() if k != "sums"} for x in common]
    return H("node", parent if forms_("parent") else 0, name if forms_("name") else 0, common, digests if forms_("digests in node") else 0)


def start(forms_, g, S, B, strings): return H("start", g, (S, B) if forms_("request in start") else 0, strings if forms_("strings in start") else 0)


class Proc(Party):
    def __init__(s, host, entry, build, stored):
        super().__init__(host.net, host.name, host.corrupt)
        s.host, s.e, s.build, s.stored, s.form, s.u, s.tau, s.next, s.steps, s.silent = host, entry, build, stored, entry["form"], None, None, None, 0, False
        s.marks, s.approvals, s.during, s.tables, s.source, s.out, s.got, s.lk, s.left, s.nosy, s.both = set(), set(), [], True, ZERO, {}, {}, {}, [], False, False
        s.anew, s.late = True, set()      # whether a second list, where one is taken, starts the calls again; the peers that were linked after their fall

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def twin(s, moved=True, live=True):
        """A copy. With moved, the adversary copies a running process, and this counts as one more holder of the string."""
        p = copy.deepcopy(s, {id(s.net): s.net, id(s.host): s.host, id(s.e): s.e, **({id(s.plain.box): s.plain.box} if hasattr(getattr(s, "plain", 0), "box") else {})})
        live and s.host.procs.append(p)
        if moved and s.u:
            s.net.holders[s.name, s.u] += 1
        return p

    def memory(s): return [s.out, s.lk, s.left, getattr(s, "v", ZERO), {k: v for k, v in vars(getattr(s, "plain", s.host)).items() if k not in ("net", "e", "box", "procs", "store")}]

    # Links.
    def mac(s, a, b, ct): return s.net.F(s.e["stars"][a + b - s.name], "mac", (a, b) if s.forms("mac ends") else 0, ct if s.forms("mac on ciphertext") else 0)

    @step("draw", "eks?")
    def link(s, draw, eks=None):
        if s.form != "links" or s.out or s.u or not s.forms("exchange passes"):
            raise Refused("base")
        draw, eks = draw if s.forms("own bytes") else s.source, s.e["eks"] if s.keeps("own list") or not eks else eks
        for j in s.e["stars"]:
            coins = s.net.join((s.e["star"], draw), "kem", s.name, j if s.forms("receiver in coins") else 0, eks[j] if s.forms("key in coins") else 0)
            s.out[j] = list(s.net.encaps(eks[j], coins))
        s.left += [] if s.forms("draw erased") else [draw]
        return {j: (x[0], s.mac(s.name, j, x[0])) for j, x in s.out.items()}

    @step("sender", "ct", "mac")
    def deliver(s, sender, ct, mac):
        if sender not in s.out or len(ct) != 32 or s.silent or s.out[sender][1] is None and sender not in s.got:
            raise Refused("base")
        s.need(none_after_opening=s.u is None, one_from_each=sender not in s.got, mac=mac == s.mac(sender, s.name, ct))
        if s.forms("keys kept") and s.u is not None:      # the session keeps the keys of its opening
            return True
        i, j, mine, theirs = s.name, sender, s.out[sender][1], s.net.decaps(s.e["dk"], ct)
        key = lambda a, b, x, *cts: s.net.join((x, s.e["stars"][j])[:1 + s.forms("pair key in link")], "link", (a, b) if s.forms("numbers in link") else 0, cts if s.forms("ciphertexts in link") else 0)
        a, b = (mine, theirs) if s.forms("secret of the sender") else (theirs, mine)
        old = s.lk.get(j)      # a second ciphertext replaces the key that reads it
        s.lk[j] = [old[0] if old else key(i, j, a, s.out[j][0], ct), key(j, i, b, ct, s.out[j][0])]
        s.got[j], s.out[j][1] = ct, None
        s.late |= {j} & s.net.bad
        s.left += [] if s.forms("secrets erased") else [mine, theirs]
        return True

    def period(s):
        if s.u is None or s.forms("each process erases"):
            s.lk, s.silent, s.plain, s.v = {}, s.u is not None or s.forms("period ends all"), s.host, ZERO
            if s.forms("waiting erased"):
                s.out = {j: [x[0], None] for j, x in s.out.items()}
            s.got = {} if s.silent else s.got

    def pairkey(s, a, b):
        """The key of tags from a to b. A link key that is not held refuses the step. With this refusal dropped an erased key reads as zeros, and the pair key stands for one that was never made."""
        j = a + b - s.name
        lk = s.lk if s.forms("keys kept") else next((p.lk for p in reversed(s.host.procs) if p.u is None and j in p.lk), s.lk)      # else the newest links of the host
        if s.form != "links":
            return s.e["stars"][j]
        s.need(key_held=j in lk)
        return lk[j][a != s.name] if j in lk else ZERO if j in s.got else s.e["stars"][j]

    # Calls of the caller, and other local events.
    def approve(s, msg):
        s.approvals.add(msg)
        s.net.approved.add((s.name, msg))

    def retire(s, b):
        s.marks.add(b)
        if s.plain.at == 7:
            s.plain.wipe(b, not s.forms("tree kept"))
        elif not s.forms("no early wipe"):
            s.plain.kept = None

    def lift(s, b): s.forms("mark stays") or s.marks.discard(b)

    def finish(s):
        s.plain.end()
        s.silent = s.forms("silent")

    @step("g", "S", "B", "draw", "form?")
    def open(s, g, S, B, draw, form=None):
        n = s.net
        if g != s.e["g"] or tuple(S) != tuple(s.e["pair"] | {s.name: 0} and sorted(s.e["pair"] | {s.name: 0})) or not 0 < B <= 4 or s.silent:
            raise Refused("base")
        if form == "plain" and not s.forms("form from entry") or form == "sealed" and s.form == "links" and not s.forms("links named"):
            s.form = form
        s.need(first_opening=s.u is None, set_of_entry=tuple(S) == s.e["S"])
        if s.form == "links":
            s.need(both_ciphertexts=all(j in s.got and j in s.lk for j in S if j != s.name))
        s.S, s.B, s.plain = tuple(S), B, Plain(n, s.name, s.e, tuple(S), B, dict(one=60, two=1)[s.build])
        if s.u:
            return s.u
        if s.host.doubts and s.forms("count in draw"):
            s.host.count += 1
            draw = n.F(draw, s.host.count if s.forms("count raised at draw") else s.count)
        build = (s.build if s.forms("own digest of build") else s.stored) if s.forms("build in string") else 0
        links = ({j: x[0] for j, x in s.out.items()}, s.got) if s.form == "links" and s.forms("list in string") else ()
        links = H(*(links if s.forms("names in list") else ([x[k] for k in sorted(x)] for x in links)))
        out = n.join(((s.e["star"],) if s.form != "plain" and s.forms("star key") else ()) + (draw,), "draw", s.name, build, links, size=64)
        s.v, s.u = out[:32], out[32:]
        n.rule((out,), s.v)
        n.holders[s.name, s.u] = n.holders.get((s.name, s.u), 0) + 1
        if not s.corrupt:
            n.late[s.name, s.u] = n.late.get((s.name, s.u), s.late) & s.late
        return s.u

    def parses(s, name, common, digests, private):
        S, A, last = s.S, s.plain.A, CALLS.get(name, (name,))[-1]
        listed = lambda x, k=1: isinstance(x, dict) and tuple(x) == S and all(size(y) == 32 * k for y in x.values())
        if (name in PRIVATE) != (digests is not None) or name in PRIVATE and not (listed(digests) and size(private) == (2 * A if name == "E2" else 32 * len(S) - 32)):
            return False
        if last in BLOCK:
            keys = dict(C=(), R=("msg", "cms", "sums"), S=("seeds",), Pr=("k", "scores"), A=("own", "replies"))[last]
            blocks = common[name == "P7+C":]
            return 0 < len(blocks) <= s.B and all(set(x) - {"told"} == {"pid", "b", *keys} for x in blocks) and (name != "P7+C" or listed(common[0]["list"])) and \
                all(tuple(x["replies"]) == tuple(s.plain.others) and tuple(x["own"]) == (s.name,) for x in blocks if last == "A") and all(len(x["sums"]) == s.plain.K and listed(x["cms"]) for x in blocks if last == "R")
        if last == "P1":
            return set(common[0]) == {"pid", "S", "B"}
        if last == "P4":
            return len(common[0]["links"]) == A * LINK
        return len(common) == BITS if name == "E3" else listed(common) if name[0] == "E" else name in ("P2", "P3", "P5", "P6") and listed(common[0]["list"], 3 if name == "P2" else 1)

    def run(s, call, x, fields, private):
        p = s.plain
        if call[0] in "ED":
            r = 5 if call == "D" else int(call[1:])
            r = r if s.forms("named round") or p.round is None or call == "D" else p.round
            must(p.round == r)
            if not s.tables and not s.forms("own tables"):
                p.round = None
                raise No(0)
            return p.engine(r, x, fields, private)
        if call == "P1" and not s.forms("no last pool"):
            fields, s.host.last = fields | dict(last=s.host.last), fields["pid"]
        if call == "R":
            fields = fields | dict(approved=s.forms("approval first") and s.form != "plain" or fields["msg"] in s.approvals)
        return p.call(call, x, {k: v for k, v in fields.items() if k != "told"})

    @step("name", "common", "digests?", "private?")
    def take(s, name, common, digests=None, private=None):
        n, i, plain_ = s.net, s.name, s.form == "plain"
        if s.silent or s.u is None or not s.parses(name, common, digests, private) or name != "E0" and s.tau is None:
            raise Refused("base")
        if name == "E0":
            s.need(list_once=s.tau is None, own_string=common[i] == s.u)
            s.plain, s.steps = s.plain if s.tau is None or not s.anew else Plain(n, i, s.e, s.S, s.B, s.plain.cap), 0
        calls, blocks = CALLS.get(name, (name,)), [x["b"] for x in common if isinstance(x, dict) and "b" in x]
        s.need(own_digest=digests is None or digests[i] == H("private", n.enc(private)), no_twice=len(set(blocks)) == len(blocks), marks_first=not s.marks & set(blocks))
        keys = {} if plain_ else {x: s.pairkey(*x) for j in s.plain.others for x in ((i, j), (j, i))}
        if name == "R" and not plain_ and s.forms("approval first"):
            s.need(approval=common[0]["msg"] in s.approvals, each_message=all(x["msg"] in s.approvals for x in common[1:]))
        if name[0] == "E" and not s.forms("turn sealed") and s.plain.round != int(name[1:]):
            raise Refused("out of turn")
        if name in TURN and not s.forms("call sealed") and any(s.plain.blocks.get(b, {}).get("at") != TURN[name] for b in blocks):
            raise Refused("out of turn")
        if name == "E0":
            tau = start(s.forms, s.e["g"], s.S, s.B, common)
            s.corrupt or plain_ or n.lists.update({tau: common})
        else:
            tau = node(s.forms, s.tau, name, [x | dict(hashed=n.enc(x["replies"])) for x in common] if name == "A" else n.enc(common), digests)
        if not s.forms("calls between"):
            [s.retire(b) for b in s.during]
        todo = [(name, common)] if name[0] == "E" else [("D", None)] * (calls[0] == "D") + [("P7" if name == "P7+C" and t == 0 else calls[-1], x) for t, x in enumerate(common)]
        parts, s.steps, back = [], s.steps + 1, None if s.forms("none undone") else s.twin(False, False).plain
        for t, (call, fields) in enumerate(todo):
            x = n.F(s.v, "coins", i, tau if s.forms("node in coins") else s.steps, t if s.forms("own parts") else 0, s.u if s.both else 0)
            x = s.source if plain_ else x if s.forms("coins of the node") else s.fresh()
            x = ZERO if call == "Pr" and not n.prove_takes else x
            if call == "E0" and s.host.doubts and not s.forms("count in draw"):
                s.host.count += 1
                x = n.F(x, s.host.count)
            try:
                part = dict(v=b"\1", who=bytes(2), body=s.run(call, x, fields, private))
            except No as e:
                n.refused.append((i, call, "call"))
                part = call != "D" and dict(v=b"\0", who=e.args[0].to_bytes(2, "little"), body=shape(n, call, len(s.S), s.plain.A, s.plain.K) if s.forms("filled") else [])
            parts += [part] * (call != "D")
        if back and any(x["v"] == b"\0" for x in parts):
            s.plain = back
        [s.retire(b) for b in s.during]
        s.during = []
        if s.nosy and not s.forms("blind caller") and parts[-1]["v"] == b"\0":      # a caller that ends a pool once it sees a refusal
            s.finish()
        s.tau = s.next = tau if plain_ else s.tau
        if plain_:
            return dict(tags={}, sealed=parts)
        mark = lambda a, b: n.F(keys[a, b], "tag", tau if s.forms("tag node") else 0, (a, b) if s.forms("tag ends") else 0)
        key = sealing(n, tau, s.S, i, [mark(j, i) for j in s.plain.others[not s.forms("all tags"):]])
        s.forms("stream node")
        sealed = cover(n, key, parts) if s.forms("seal") else parts
        if not s.forms("verdict sealed"):
            sealed = [x | dict(v=y["v"]) for x, y in zip(sealed, parts)]
        s.next = tau
        if name == "E0" or s.forms("one act"):
            s.tau = tau
        s.reply = dict(tags={j: mark(i, j) for j in s.plain.others}, sealed=sealed)
        s.corrupt or n.replies.setdefault((i, tau), set()).add(H(n.enc(s.reply)))
        return s.reply

    def settle(s): s.tau = s.next


class Stop(Exception):
    """A reply is missing or holds a refusal."""


class Lead(Party):
    """The coordinator of one session. It reads messages, and the state of corrupt parties only."""
    ORDER = ("E0", "E1", "E2", "E3", "E4", "D+P1", "P2", "P3", "P4", "P5", "P6")

    def __init__(L, net, hosts, B=2):
        super().__init__(net, 0)
        L.h, L.S, L.B, L.g, L.log, L.out, L.tau, L.p, L.draws = hosts, tuple(hosts), B, hosts[1].store["entry"]["g"], [], {}, None, {}, {}
        L.row, L.free, L.ready, L.false = hosts[1].store["entry"]["row"], lambda rule: rule not in net.drop, False, {}
        L.time = True      # False in plays whose pool has no safe signer, since its links come after the fall

    def open(L, procs=None, **more):
        L.p = procs or {j: h.start() for j, h in L.h.items()}
        if None in L.p.values():
            raise Stop
        L.draws = {j: L.net.show(L.net.rng.bytes(32)) for j in L.S}      # the adversary supplies all draws of sessions
        L.strings = {j: L.net.show(p.open(g=L.g, S=L.S, B=L.B, draw=L.draws[j], **more)) for j, p in L.p.items()}
        if None in L.strings.values():
            raise Stop
        return L

    def request(L, name, common, private=None):
        n = L.net
        more = lambda j: {} if private is None else dict(private=private[j], digests={i: H("private", n.enc(x)) for i, x in private.items()})
        return {j: dict(name=name, common=common(j) if callable(common) else common, **more(j)) for j in L.S}

    def send(L, req, *procs, settle=True):
        out = [L.net.show(p.take(**req[p.name])) for p in procs]
        L.net.show([x.get("private") for x in req.values()])
        settle and [p.settle() for p in procs]
        return out

    def ask(L, name, common, private=None):
        n, req = L.net, L.request(name, common, private)
        L.log.append(req)
        L.tau = start(L.free, L.g, L.S, L.B, common) if name == "E0" else L.after(req)
        got = dict(zip(L.S, L.send(req, *L.p.values())))
        if None in got.values():
            raise Stop
        for (c, j), t in L.false.items():
            got[c]["tags"][j] = t
        out = {}
        for i, y in got.items():
            out[i] = y["sealed"]
            if y["tags"] and L.free("seal"):
                out[i] = cover(n, sealing(n, L.tau, L.S, i, [got[j]["tags"][i] for j in L.S if j != i][not L.free("all tags"):]), out[i], -1)
                out[i] = out[i] if L.free("verdict sealed") else [a | dict(v=b["v"]) for a, b in zip(out[i], y["sealed"])]
            n.show(out[i])
        for i, y in out.items():
            if any(a["v"] != b"\1" for a in y):
                L.keeps("names nobody") or n.named.add(int.from_bytes(y[-1]["who"], "little") if y[-1]["v"] == b"\0" else i)
                raise Stop
        L.out[name] = out = {i: [a["body"] for a in y] for i, y in out.items()}
        return out

    def slow(L, j):
        """The reply of j is late."""
        return wire(L.p[j].reply) if L.keeps("stored reply") else L.send(L.log[-1], L.p[j])[0]

    def level(L, req, j):
        """Signer j has taken this request twice."""
        if L.keeps("copy to all"):
            L.tau = L.after(req)
            L.send(req, *(p for i, p in L.p.items() if i != j))

    def after(L, req):
        n, x = L.net, req[L.S[0]]
        return node(L.free, L.tau, x["name"], [y | dict(hashed=n.enc(y["replies"])) for y in x["common"]] if x["name"] == "A" else n.enc(x["common"]), x.get("digests"))

    def toward(L, out): return {i: [out[j][[k for k in L.S if k != j].index(i)] for j in L.S if j != i] for i in L.S}

    def run(L, last="P6"):
        """The true chain, from where it stands up to this request."""
        n, first = L.net, lambda name, t=0: {j: x[0][t] for j, x in L.out[name].items()}
        for name in L.ORDER[len(L.log):L.ORDER.index(last) + 1]:
            if name == "E0":
                L.ask(name, L.strings)
            if name in ("E1", "E4"):
                L.ask(name, first("E%d" % (int(name[1]) - 1)))
            if name == "E2":
                L.ask(name, first("E1"), n.slots(first("E1"), L.row, L.B * L.row["K"])["out"])
            if name == "E3":
                L.th = H(H("sid", L.g, L.S, L.B, first("E0")), first("E1"))
                L.z = [n.val(x) for x in sum(first("E2").values())]
                L.ask(name, L.z, L.toward(first("E2", 1)))
            if name == "D+P1":
                L.pid = H("pool", H(L.th, L.z))
                L.ask(name, [dict(pid=L.pid, S=L.S, B=L.B)], L.toward({j: x[0] for j, x in L.out["E4"].items()}))
            if name == "P2":
                L.ask(name, [dict(list={j: x[0] for j, x in L.out["D+P1"].items()})])
            if name in ("P3", "P5", "P6"):
                L.ask(name, [dict(list=first("P%d" % (int(name[1]) - 1)))])
            if name == "P4":
                L.ask(name, [dict(links=[n.val(x) for x in sum(x[0] for x in L.out["P3"].values())])])
        return L

    def commit(L, *bs):
        name, head = ("C", []) if L.ready else ("P7+C", [dict(list={j: x[0][0] for j, x in L.out["P6"].items()})])
        out, L.ready = L.ask(name, head + [dict(pid=L.pid, b=b) for b in bs]), True
        for t, b in enumerate(bs, len(head)):
            L.out["C", b] = dict(pid=L.pid, b=b, cms={j: x[t][0] for j, x in out.items()}, sums=[sum(w) % 1024 for w in zip(*(x[t][1] for x in out.values()))])
        return L

    def shifted(L, b, msg, by=0): return L.out["C", b] | dict(msg=msg, sums=[(w + by) % 1024 for w in L.out["C", b]["sums"]])

    def score(L, *blocks):
        """Reveal and Score. Gives, for each block, the scores of each attempt."""
        out = L.ask("R", list(blocks))
        out = L.ask("S", [dict(pid=L.pid, b=x["b"], seeds={j: y[t][0] for j, y in out.items()}) for t, x in enumerate(blocks)])
        K = L.row["K"]
        return [{x["b"] * K + k: {j: y[t][k] for j, y in out.items()} for k in range(K)} for t, x in enumerate(blocks)]

    def passing(L, scores): return [k for k, o in scores.items() if Lin() not in o.values() and inside(L.row, sum(map(L.net.val, o.values())))]
    def call(L, b, k, o): return [dict(pid=L.pid, b=b, k=k, scores={j: L.net.val(x) for j, x in o.items()})]

    def answer(L, b, k, o):
        out = {j: x[0] for j, x in L.ask("Pr", L.call(b, k, o)).items()}
        out = L.ask("A", lambda i: [dict(pid=L.pid, b=b, own={i: H("reply", L.net.enc(out[i]))}, replies={j: x for j, x in out.items() if j != i})])
        return [x[0] for x in out.values()]

    def approve(L, *msgs): [p.approve(m) for p in L.p.values() for m in msgs]

    def sign(L, msg):
        """The honest course: the first attempt in the window, block after block."""
        L.approve(msg)
        for b in range(L.B):
            o, = L.commit(b).score(L.shifted(b, msg))
            for k in L.passing(o)[:1]:
                yield b, k, L.answer(b, k, o[k])
