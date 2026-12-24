"""Places, members, newcomers and verifiers for gyre_twins_inputs.py, with the tests of Table 1 of proofs/resets-gyre.md. Each step reads its message and the record of its place."""
import copy
import functools
import itertools

import numpy as np

from _inputs_kit import H, Net, Party, Refused, flow, rising, step, wire, xor

p, ZERO, BITS = 2**31 - 1, bytes(32), 31
SHAPE = dict(sign=(66, 31, 2), keygen=(6, 3, 5))      # squares, products and further values of one attempt
END = ("end",)


def mul(A, v): return ((A @ (v >> 16)) % p * 65536 + A @ (v & 65535)) % p
def vals(n, *a): return (np.frombuffer(flow(8 * n, *a), "<u8") % p).astype(np.int64)
def root(g): return min(r := pow(int(g), (p + 1) // 4, p), p - r)
def xors(xs): return functools.reduce(xor, xs, ZERO)
def field(x, n): return isinstance(x, np.ndarray) and x.shape == (n,) and bool(((x >= 0) & (x < p)).all())


def times(xs): return functools.reduce(lambda a, b: a * b % p, xs, 1)
@functools.cache
def bary(xs): return [pow(times(x - z for z in xs if z != x), -1, p) for x in xs]


@functools.cache
def lag(xs, ys):
    """The matrix that takes values at the points xs to values at the points ys."""
    row = lambda y, a: [int(x == y) if a == 0 else a * w * pow(y - x, -1, p) % p for x, w in zip(xs, bary(xs))]
    return np.array([row(y, times(y - z for z in xs)) for y in ys], np.int64)


def decode(vec, f):
    """The senders whose vectors lie on polynomials of degree f, if there are 2f + 1 of them."""
    for base in itertools.combinations(sorted(vec), f + 1):
        at = mul(lag(base, tuple(sorted(vec))), np.array([vec[j] for j in base]))
        good = [j for j, x in zip(sorted(vec), at) if (x == vec[j]).all()]
        if len(good) > 2 * f:
            return good


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.bits = {}

    def part(n, rule, x):
        """A part of a label, which all parties leave out if the rule is dropped."""
        n.met.add(rule)
        return None if rule in n.drop else x

    def keys(n, kind, sk):
        n.sks[flow(32, kind, sk)] = sk
        return flow(32, kind, sk)

    def purpose(n, r): return H("purpose", r["label"], r["src"], r["f"], r["T"], r["N"], n.part("byte hashed", r["byte"]), r["byte"] is None, r["vk"])
    def record(n, r): return H("record", n.purpose(r), [ek for ek, _ in r["links"]])
    def task(n, t): return H("task", t["kind"], t["B"], n.record(t["rec"]), t["name"], t["pk"], t["new"] and n.record(t["new"]))
    def objection(n, r, l, i): return ("objection", r["links"][l - 1][0], n.part("names dealer", r["vk"][i - 1]))
    def statement(n, kind, sid, V, body): return H("statement", kind, n.part("sid in statement", sid), None if kind == "vote" else V, body)
    def tag(n, key, sid, i, l, st): return H("tag", key, n.part("sid in tag", sid), i, l, st)
    def pad(n, key, sid, i, l, V, group, b, count): return vals(count, "pads", key, sid, min(i, l), max(i, l), V, group, b)
    def token(n, key, sid, V, S, j, i): return H("token", key, sid, n.part("token node", V), n.part("token set", S), n.part("token order", (j, i)))
    def seal(n, key, sid, i, V, S, group, b, count):
        return vals(count, "seal", key, sid, n.part("seal member", i), n.part("seal node", V), n.part("seal set", S), n.part("seal group", group), n.part("seal block", b))
    def mask(n, K, ct, sid, i, l, name): return H("key-mask", K, ct, sid, i, l, name)
    def linktag(n, K, ct, sid, l, i, name): return H("link-tag", K, ct, n.part("sid in key", sid), l, i) if n.part("apart from mask", 1) else n.mask(K, ct, sid, l, i, name)


def in_range(r): return r["byte"] is not None and (r["f"] + r["byte"][0] < min(r["N"], r["T"] + r["f"]) if r["byte"][1] else r["byte"][0] <= r["f"]) and 0 <= r["byte"][0] < 128


def quorums(r, m, byte):
    (e, sealed), T, f = byte or (0, False), r["T"], r["f"]
    h = max(T, (m + f + e) // 2 + 1)
    return dict(view=h if sealed else max(T, m - f + e), use=h, vote=h)


def need(t):
    if t["kind"] == "reshare":
        return 2 * t["new"]["f"]
    a, b, c = SHAPE[t["kind"]]
    return t["B"] * (a + b + c) + 2 * t["B"] * (a + b) + 2


def rows(t, m): return -(-need(t) // ((m if t["kind"] == "sign" else t["rec"]["T"]) - t["rec"]["f"]))
def fit(t, m, d): return max((B for B in range(1, t["B"] + 1) if need(t | dict(B=B)) <= rows(t, m) * (d - t["rec"]["f"])), default=0)      # the attempts that d dealers of a list of m fill
def block(n, m, b): return range((b - 1) * n // m, b * n // m)
def group(active, f, b): return tuple(sorted(active[(b - 1 + k) % len(active)] for k in range(2 * f + 1)))


def deal(net, t, M, sid, i, seed):
    """Keys, points at 0 and at all members, and the polynomial of the test. All follow from the seed."""
    f, L, k = t["rec"]["f"], rows(t, len(M)) + 1, {l: H("dealt-key", seed, sid, i, l) for l in M if l != i}
    after = tuple(sorted(M[(M.index(i) + 1 + x) % len(M)] for x in range(f + 1)))
    stream = {l: vals(L, "points", k[l], sid, i, l) for l in k}
    at = dict(zip((0, *M), mul(lag(after, (0, *M)), np.array([stream[l] for l in after]))))
    return k, at, {l: None if l in after else (at[l] - stream[l]) % p for l in k}, after


def combine(gamma, x): return int((x[-1] + mul(np.array([pow(gamma, t + 1, p) for t in range(len(x) - 1)]), x[:-1])) % p)
def extract(P, pts, f): return mul(np.array([[pow(i, g, p) for i in P] for g in range(len(P) - f)]), np.array([pts[i][:-1] for i in P])).T.reshape(-1)


class Place(Party):
    """A caller with the disk of its party."""

    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.disk, s.approved, s.lie, s.gone, s.via = j, {}, set(), None, False, "coordinator"

    @step("label", "src", "N", "T", "f", "byte")
    def choose(s, **what):
        s.need(range_at_label=in_range(what))
        s.disk = dict(noted=what, master=(s.fresh(), s.fresh()))
        return s.net.keys("sig", s.disk["master"][0])

    @step("r", "draw")
    def link(s, r, draw):
        d, n = s.disk, s.net
        if any(r[x] != d["noted"][x] for x in ("label", "src", "N", "T", "f")) or r["vk"][s.j - 1] != flow(32, "sig", d["master"][0]) or "link" in d:
            raise Refused("base")
        s.need(noted=r["byte"] == d["noted"]["byte"])
        d["link"] = flow(64, "link-seed", d["master"][1], H(r["vk"][s.j - 1]), n.purpose(r), draw) if n.part("hedge", 1) else draw
        ek = n.keys("kem", H("link-kem", d["link"]))
        return ek, s.sign("link", n.purpose(r), ek)

    def sign(s, *m): return s.net.sign(s.disk["master"][0], *m)

    def valid(s, t, mine):
        """The tests of B.1 on each record of a task, and the own entry."""
        n = s.net
        for r in filter(None, (t["rec"], t["new"])):
            if not (1 <= r["f"] and 2 * r["f"] < r["T"] <= r["N"] == len(set(r["vk"])) == len({ek for ek, _ in r["links"]}) and all(n.valid(v, g, "link", n.purpose(r), ek) for v, (ek, g) in zip(r["vk"], r["links"], strict=True))):
                raise Refused("base")
            s.need(range_in_task=in_range(r))
        src = (t["name"], n.record(t["rec"])) if t["new"] else None
        if n.task(t) not in s.approved or "link" not in s.disk or mine["links"][s.j - 1][0] != flow(32, "kem", H("link-kem", s.disk["link"])) or t["new"] and t["new"]["src"] != src:
            raise Refused("base")

    def join(s, t, draw):
        """Starts a process from the disk. Gives the process and its hello."""
        x = Member(s.net, s.j, s.corrupt, t, s)
        hello = s.hello(t=t, draw=draw)
        return hello and (x.begin(s.disk["link"], draw, s.disk.get("share")), hello)

    @step("t", "draw")
    def hello(s, t, draw):
        s.valid(t, t["rec"])
        held, n = s.disk.get("share"), s.net
        if s.gone or t["kind"] != "keygen" and (held is None or (held["name"], held["rec"], held["pk"]) != (t["name"], n.record(t["rec"]), t["pk"])):
            raise Refused("base")
        s.need(seed_free=t["kind"] != "keygen" or held is None)
        body = flow(64, "nonce", s.disk["link"], draw, n.task(t)), n.keys("kem", H("spare", s.disk["link"], draw, n.task(t)))
        return body, s.sign("hello", n.task(t), s.j, body)

    def store(x, **share):
        if "share" in x.disk:
            return False
        x.disk["share"] = share
        return True

    @step("t", "sid", "V", "gifts", "via")
    def receive(s, t, sid, V, gifts, via):
        n, old = s.net, t["rec"]
        s.valid(t, t["new"])
        s.need(one_link=via == s.via)
        vec = {}
        for i, (digests, sig, (ct, enc)) in gifts.items():
            if 1 <= i <= old["N"] and n.valid(old["vk"][i - 1], sig, "given", n.task(t), sid, V, digests) and digests[s.j - 1] == H(ct, enc) and field(enc, 2):
                vec[i] = (enc - vals(2, "give", n.decaps(H("link-kem", s.disk["link"]), ct), ct, sid, V, i, s.j)) % p
        good = decode(vec, old["f"])
        name = H("name", sid, V, t["pk"])
        if not good or not s.store(name=name, rec=n.record(t["new"]), pk=t["pk"], s=mul(lag(tuple(good), (0,)), np.array([vec[i] for i in good]))[0]):
            raise Refused("base")
        return name, s.sign("stored", name, n.record(t["new"]))

    @step("t", "sid", "V", "gifts", "acks")
    def erase(s, t, sid, V, gifts, acks):
        n, old, new = s.net, t["rec"], t["new"]
        s.valid(t, old)
        name = H("name", sid, V, t["pk"])
        if sum(1 <= i <= old["N"] and n.valid(old["vk"][i - 1], g[1], "given", n.task(t), sid, V, g[0]) for i, g in gifts.items()) <= old["f"] or not all(n.valid(v, acks.get(j + 1), "stored", name, n.record(new)) for j, v in enumerate(new["vk"])):
            raise Refused("base")
        s.disk, s.gone = {}, True
        return True


class Verifier(Party):
    def __init__(s, net, known):
        super().__init__(net, "verifier")
        s.known = known

    @step("t", "pk", "name", "certs")
    def trust(s, t, pk, name, certs):
        r, n = t["rec"], s.net
        if any(r[x] != s.known[x] for x in ("label", "N", "T", "f", "vk")) or sum(1 <= i <= r["N"] and n.valid(r["vk"][i - 1], g, "certificate", n.task(t), pk, name) for i, g in certs.items()) <= r["f"]:
            raise Refused("base")
        s.need(verifier_byte=r["byte"] == s.known["byte"])
        return True


class Lack(Exception):
    pass


EARLY = ("square", "product", "fold", "view", "ends")
TAKES = dict(start=("hello",), test=("dealt",), objected=EARLY + ("objected", "complained"), answered=EARLY[:4] + ("objected", "complained"), sums=EARLY[:3], again=EARLY[:3], echoed=("view", "use"),
             opened=("ends", "first", "second"), vote=EARLY + ("complained",), voted=("voted",), sign=("locked",))
FIELDS = dict(start="M hellos objections form?", test="P headers parcels req", objected="objections", answered="answers req", sums="sums req", again="req", echoed="senders proofs signed",
              opened="vectors senders proofs signed", vote="", voted="senders proofs signed", sign="msg approvals")


class Member(Party):
    """One process. lead is set in a replay, which holds no link seed and no share."""

    def __init__(s, net, j, corrupt, t, place, lead=None):
        super().__init__(net, j, corrupt)
        s.j, s.t, s.r, s.f, s.place, s.lead, s.stage, s.seen, s.said, s.moved, s.got, s.P = j, wire(t), wire(t["rec"]), t["rec"]["f"], place, lead, "hello", 0, [], set(), {}, ()

    def begin(s, link, draw, share):
        tid = s.net.task(s.t)
        s.link, s.batch, s.spare, s.nonce, s.share = link, flow(64, "batch", s.net.part("draw hashed", link), draw, tid), H("spare", link, draw, tid), flow(64, "nonce", link, draw, tid), wire(share)
        return s

    def twin(s): return copy.deepcopy(s, {id(s.net): s.net, id(s.place): s.place, id(s.lead): s.lead})

    @step("row", "via?")
    def deliver(s, row, via="coordinator"):
        """A row of numbered messages. The process skips those that it has taken and answers the last. via stands for the link, which plays name truly."""
        if s.place and s.place.gone:
            return END
        s.need(member_link=not s.place or via == s.place.via)
        out, kind = ("count", s.seen), None
        for number, kind, body in row:
            if kind == "attest":
                if body not in s.said[-2:] or s.stage == "over" and not (s.corrupt or s.keeps("lives on")):
                    raise Refused("base")
                out = ("signature", s.place.sign("statement", body))
            elif number == s.seen:
                names = FIELDS[kind].split()
                if s.stage not in TAKES[kind] or not {x for x in names if x[-1] != "?"} <= body.keys() <= {x.rstrip("?") for x in names}:
                    raise Refused("base")
                try:
                    out = getattr(s, kind)(**body)
                except Lack:
                    out = ("lack", s.seen)
                    break
                s.seen += 1
            elif number > s.seen:
                raise Refused("base")
            else:
                out = None
        return s.place.lie(s, kind, out) if s.place and s.place.lie and out else out

    def base(s, ok):
        if not ok and not s.corrupt:
            raise Refused("base")

    def objections(s, xs):
        s.base(all(l in s.M and i in s.M and l != i for l, i, _ in xs))
        s.need(objection_signed=all(s.net.valid(s.r["vk"][l - 1], g, *s.net.objection(s.r, l, i)) for l, i, g in xs))
        return [(l, i) for l, i, _ in xs]

    def shape(s, M, hellos, objections, form=None):
        n, s.M = s.net, tuple(M)
        s.base(rising(M) and 1 <= M[0] and M[-1] <= s.r["N"] and s.r["T"] <= len(M) <= s.r["T"] + s.f and all(n.valid(s.r["vk"][i - 1], hellos[i][1], "hello", n.task(s.t), i, hellos[i][0]) for i in M))
        s.listed, s.spares = s.objections(objections), {i: hellos[i][0][1] for i in M}
        s.sid = H("sid", n.task(s.t), M, [hellos[i][0] for i in M], s.listed)
        s.byte = (s.r if not s.t["new"] or n.part("old record", 1) else s.t["new"])["byte"]
        s.plain = (s.r["byte"] is None if n.part("form from record", 1) or form is None else form == "plain") or not n.part("tags under links", 1)
        s.q = quorums(s.r, len(M), s.byte)

    def spared(s, l):
        ct, K = s.net.encaps(s.spares[l], H("spare-coins", s.seed, s.sid, s.j, l))
        s.moved.add(l)
        return ct, xor(s.k[l], s.net.mask(K, ct, s.sid, s.j, l, s.names[l]))

    def dealing(s, seed, sealed=None):
        """The header and parcels. A replay takes ciphertexts and masked keys on links from what was sent."""
        n, j, s.seed = s.net, s.j, seed
        s.k, at, items, after = deal(n, s.t, s.M, s.sid, j, seed)
        s.names, s.own, s.links, parcels = {l: H("key-name", k, s.sid, j, l) for l, k in s.k.items()}, at[j], {}, {}
        for l in s.k:
            if sealed is None:
                ek = s.r["links"][l - 1][0]
                s.links[l] = n.encaps(ek, H("link-coins", s.link, ek))
            ct, c = s.spared(l) if (l, j) in s.listed else sealed[l][:2] if sealed else (s.links[l][0], xor(s.k[l], n.mask(s.links[l][1], s.links[l][0], s.sid, j, l, s.names[l])))
            parcels[l] = ct, c, s.names[l], items[l]
        digests = {l: H("parcel", x) for l, x in parcels.items()}
        gamma = int(vals(1, "gamma", s.sid, j, digests)[0])
        s.header, s.stage = (digests, {l: combine(gamma, at[l]) for l in after}), "dealt"
        return parcels

    def start(s, M, hellos, objections, form=None):
        s.base(s.j in M and hellos[s.j][0][0] == s.nonce)
        s.shape(M, hellos, objections, form)
        parcels = s.dealing(H("session", s.batch, s.sid, s.j))
        return "deal", s.header, s.place.sign("header", s.sid, s.j, s.header), parcels

    def request(s, req, P, follow):
        s.base(rising(req["active"]) and set(req["active"]) <= set(P) and len(req["active"]) > 2 * s.f and rising(req["blocks"]) and set(req["blocks"]) <= set(range(1, len(P) + 1)))
        if not (follow and s.byte and s.byte[1]):
            s.base("S" not in req)
            return
        s.need(S_needed="S" in req)
        if "S" in req:
            s.need(S_distinct=rising(req["S"]), S_inside=set(req["S"]) <= set(P), S_size=len(req["S"]) >= s.q["view"])

    def unseal(s, i, dk, ct, c, name):
        K = s.net.decaps(dk, ct)
        k = xor(c, s.net.mask(K, ct, s.sid, i, s.j, name))
        return (k, K, ct, name) if H("key-name", k, s.sid, i, s.j) == name else None

    def test(s, P, headers, parcels, req):
        n, j = s.net, s.j
        s.base(rising(P) and j in P and set(P) <= set(s.M) and len(P) >= s.r["T"] and fit(s.t, len(s.M), len(P)) and plainly(headers[j][0]) == plainly(s.header))
        s.base(s.lead or all(n.valid(s.r["vk"][i - 1], headers[i][1], "header", s.sid, i, headers[i][0]) and (i == j or headers[i][0][0][j] == H("parcel", parcels[i])) for i in P))
        q = s.q
        s.q = q if n.part("size of M", 1) else quorums(s.r, len(P), s.byte)
        try:
            s.request(req, P, s.t["kind"] != "reshare")
        except Refused:
            s.q = q
            raise
        s.P, s.B, s.wait, s.under = tuple(P), fit(s.t, len(s.M), len(P)), (headers, parcels), {i for i in P if (j, i) in s.listed}
        for i in set(P) - {j} - set(s.got):
            s.got[i] = s.unseal(i, s.spare if i in s.under else H("link-kem", s.link), *parcels[i][:3])
        s.missing = [i for i in P if i != j and not s.got[i] and i not in s.under]
        if s.missing:
            s.stage = "objected"
            return "objections", [(j, i, s.place.sign(*n.objection(s.r, j, i))) for i in s.missing]
        return s.points(req)

    def objected(s, objections): return "answers", {l: s.spared(l) for l, i in s.objections(objections) if i == s.j}

    def answered(s, answers, req):
        if s.stage == "complained" and not (s.corrupt or s.lead or s.keeps("complainer reads none")):
            s.request(req, s.P, s.t["kind"] != "reshare")
        if s.stage in ("complained", "view"):
            return ("complaint",) if s.stage == "complained" else s.echo("view")
        s.request(req, s.P, s.t["kind"] != "reshare")
        if s.stage != "objected":
            return s.parts(req)
        s.base(sorted(answers) == s.missing)
        for i, (ct, c) in answers.items():
            s.got[i] = s.unseal(i, s.spare, ct, c, s.wait[1][i][2])
            s.under.add(i)
        return s.points(req)

    def points(s, req):
        (headers, parcels), j, pts = s.wait, s.j, {s.j: s.own}
        half = lambda k, a, b: H("pad-half", k, s.sid, a, b)
        s.padk = {i: xor(half(s.k[i], j, i), half(g[0], i, j)) for i, g in s.got.items() if g}
        s.V, L = H("view", s.sid, s.P, [headers[i][0] for i in s.P], s.t["pk"]), rows(s.t, len(s.M)) + 1
        for i, g in s.got.items():
            if g:
                x, (digests, sums) = (vals(L, "points", g[0], s.sid, i, j) + (0 if parcels[i][3] is None else parcels[i][3])) % p, headers[i][0]
                if s.corrupt or combine(int(vals(1, "gamma", s.sid, i, digests)[0]), x) == mul(lag(tuple(sums), (j,)), np.array(list(sums.values())))[0]:
                    pts[i] = x
        if len(pts) < len(s.P):
            s.stage = "complained"
            return ("complaint",)
        tape = extract(s.P, pts, s.f)
        if s.t["kind"] == "reshare":
            s.tape = tape
            return s.echo("view")
        (a, b, c), B = SHAPE[s.t["kind"]], s.B
        s.a, s.l, s.more, s.masks = np.split(tape[:need(s.t | dict(B=B))], np.cumsum([B * a, B * b, B * c]))
        s.local, s.stage = s.a * s.a % p, "square"
        return s.parts(req)

    def parts(s, req):
        n, j, S, out = s.net, s.j, req.get("S"), {}
        s.base(all(i == j or i in s.padk for i in S or ()))      # no token with no pad key
        key = S is not None and xors(n.token(s.padk.get(i, ZERO), s.sid, s.V, S, i, j) for i in S if i != j)
        for b in req["blocks"]:
            G, at = group(req["active"], s.f, b), block(len(s.local), len(s.P), b)
            if j in G:
                x = int(lag(G, (0,))[0][G.index(j)]) * s.local[at.start:at.stop] % p
                x += sum((1 if j < i else -1) * n.pad(s.padk[i], s.sid, i, j, s.V, G, b, len(at)) for i in G if i != j)
                out[b] = (x + (n.seal(key, s.sid, j, s.V, S, G, b, len(at)) if key and n.part("seals", 1) else 0)) % p
        give = S is not None and j in S and (out or s.keeps("tokens always"))
        return "parts", out, {i: n.token(s.padk[i], s.sid, s.V, S, j, i) for i in s.P if i != j} if give else None

    def again(s, req):
        s.request(req, s.P, True)
        return s.parts(req)

    def draw(s):
        x = int(vals(1, "G", s.V)[0])
        s.V = H("view", s.V, "challenge", x)
        return x

    def sums(s, sums, req):
        s.base(field(sums, len(s.local)))
        s.request(req, s.P, s.stage != "fold")
        s.V, (a, b, c), B = H("view", s.V, "sums", sums), SHAPE[s.t["kind"]], s.B
        if s.stage == "square":
            r = [root(g) for g in sums]
            s.void = [any(x * x % p != g or not x for x, g in zip(r[a * k:a * k + a], sums[a * k:])) for k in range(B)]
            s.bits = ((1 + s.a * np.array([pow(x or 1, -1, p) for x in r]) % p) * ((p + 1) // 2) % p).reshape(B, a)
            x, y = s.bits[:, 0:2 * b:2].reshape(-1), s.bits[:, 1:2 * b:2].reshape(-1)
            s.x, s.y, s.z, s.local, s.stage = np.r_[s.a, x], np.r_[s.a, y], sums, (x * y - s.l) % p, "product"
        elif s.stage == "product":
            gamma, m = s.draw(), len(s.x)
            g = np.array([pow(gamma, k, p) for k in range(m)])
            s.x, s.y, s.z = np.r_[g * s.x % p, s.masks[-2]], np.r_[s.y, s.masks[-1]], mul(g, np.r_[s.z, (sums + s.l) % p])
            A = lag(tuple(range(m + 1)), tuple(range(1, 2 * m + 1)))
            s.local, s.stage = (mul(A, s.x) * mul(A, s.y) - s.masks[:-2]) % p, "fold"
        else:
            r, m, h = s.draw(), len(s.x) - 1, (sums + s.masks[:-2]) % p
            A = lag(tuple(range(m + 1)), (r,))[0]
            s.local = np.array([mul(A, s.x), mul(A, s.y), mul(lag(tuple(range(2 * m + 1)), (r,))[0], np.r_[(s.z - h[:m - 1].sum()) % p, h])])
            return s.echo("view")
        return s.parts(req)

    def key(s, i, sending):
        """The key of tags to i, or from i."""
        n, j = s.net, s.j
        if sending and not s.got.get(i):
            return ZERO
        if s.lead or s.plain or i in (s.under if sending else s.moved):
            return H("tag-key", s.got[i][0], s.sid, i, j) if sending else H("tag-key", s.k[i], s.sid, j, i)
        return n.linktag(s.got[i][1], s.got[i][2], s.sid, i, j, s.got[i][3]) if sending else n.linktag(s.links[i][1], s.links[i][0], s.sid, j, i, s.names[i])

    def vouch(s, kind, body):
        st = s.net.statement(kind, s.sid, s.V, body)
        s.said.append(st)
        return {i: s.net.tag(s.key(i, True), s.sid, s.j, i, st) for i in s.P if i != s.j}

    def echo(s, kind):
        s.stage = "voted" if kind == "vote" else kind
        return "tags", s.vouch(kind, None)

    def show(s, kind, x):
        s.local, s.stage = x % p, kind
        return "shares", s.local, s.vouch(kind, H(s.local))

    def count(s, kind, body, senders, proofs, signed, want):
        """Whether want members, this one among them, vouch for the own statement."""
        n = s.net
        if s.corrupt or s.lead and s.lead.keeps("quorum met"):
            return
        if not set(senders) <= set(s.P) and (s.keeps("senders inside") or not signed) or len(senders) != len(proofs) or s.keeps("distinct senders") and not rising(senders):
            raise Lack
        st = lambda i: n.statement(kind, s.sid, s.V, body(i))
        if 1 + sum(i != s.j and (n.valid(s.r["vk"][i - 1], g, "statement", st(i)) if signed else g == n.tag(s.key(i, False), s.sid, i, s.j, st(i))) for i, g in zip(senders, proofs)) < want:
            raise Lack

    def quorum(s, kind): return s.q[kind] if s.keeps(kind + " quorum") and (kind, s.t["kind"]) != ("view", "reshare") else s.r["T"]

    def echoed(s, **m):
        s.count(s.stage, lambda i: None, **m, want=s.quorum(s.stage))
        s.V, kind = H("view", s.V, "echoed"), s.t["kind"]
        if s.stage == "view":
            return s.lock() if kind == "reshare" else s.show("ends", s.local)
        if kind != "reshare":
            return s.show("first", s.more[:1] if kind == "sign" else s.more[4:5])
        new, n, s.stage, out = s.t["new"], s.net, "over", []
        for l, (ek, _) in enumerate(new["links"], 1):
            ct, K = n.encaps(ek, H("link-coins", s.link, ek))
            x = s.share["s"] + sum(pow(l, k + 1, p) * s.tape[2 * k:2 * k + 2] % p for k in range(new["f"]))
            out.append((ct, (x + vals(2, "give", K, ct, s.sid, s.V, s.j, l)) % p))
        digests = [H(*x) for x in out]
        return "gift", digests, s.place.sign("given", n.task(s.t), s.sid, s.V, digests), out

    def opened(s, vectors, **m):
        if len(vectors) != s.f or s.j in vectors or not set(vectors) <= set(s.P) or not all(field(x, len(s.local)) for x in vectors.values()):
            raise Lack
        X = {**vectors, s.j: s.local}
        at = dict(zip((0, *s.P), mul(lag(tuple(X), (0, *s.P)), np.array(list(X.values())))))
        s.count(s.stage, lambda i: H(at[i]), **m, want=2 * s.f + 1)
        s.V, v, sign = H("view", s.V, "opened", at[0]), at[0], s.t["kind"] == "sign"
        if s.stage == "ends":
            if int(v[0]) * int(v[1]) % p == v[2]:
                return s.lock()
            s.stage = "complained"
            return ("complaint",)
        if s.stage == "first":
            s.first = int(v[0])
            return s.show("second", s.ready[0] + challenge(s.t["pk"], s.msg, s.first) * s.share["s"] % p if sign else s.first * s.more[:2] % p + s.more[2:4])
        if sign:
            out, s.V, s.more, s.ready, s.stage = s.more[1:2], H("view", s.V, "signed"), s.more[2:], s.ready[1:], "locked"
            return "mask", out
        pk, s.stage = (s.first, tuple(map(int, v))), "over"
        name = H("name", s.sid, s.V, pk)
        return ("certificate", s.place.sign("certificate", s.net.task(s.t), pk, name)) if s.place.store(name=name, rec=s.net.record(s.r), pk=pk, s=s.more[:2]) else END

    def lock(s):
        check = {i: s.key(i, False) for i in s.k}, {i: s.key(i, True) for i in s.got}
        s.key = Kept(*check)
        s.seed = s.batch = s.spare = s.k = s.got = s.padk = None
        if s.t["kind"] != "sign":
            return s.echo("use")
        live = [k for k, void in enumerate(s.void) if not void]
        s.net.bits[s.sid, s.j] = s.bits[live]      # for the judge of honest runs
        s.ready, s.more, s.stage = [mul(s.bits[k][:2 * BITS].reshape(2, BITS), 2 ** np.arange(BITS)) for k in live], s.more.reshape(-1, 2)[live].reshape(-1), "locked"
        return END

    def vote(s): return s.echo("vote")

    def voted(s, **m):
        s.count("vote", lambda i: None, **m, want=s.quorum("vote"))
        s.stage = "over"
        return "seed", s.seed, None if s.keeps("seed only") or s.corrupt else {i: s.key(i, False) for i in s.k}

    def sign(s, msg, approvals):
        n, rec = s.net, s.net.record(s.r)
        s.base(bool(s.ready))
        if not (s.corrupt or (rec, s.t["name"], msg) in s.place.approved or sum(1 <= i <= s.r["N"] and n.valid(s.r["vk"][i - 1], g, "approval", rec, s.t["pk"], msg) for i, g in approvals.items()) >= s.r["T"]):
            raise Lack
        s.msg, s.V = msg, H("view", s.V, "sign", msg)
        return s.echo("use")


class Kept:
    """The keys of tags, which a member keeps at its lock."""
    def __init__(k, check, send): k.check, k.send = check, send
    def __call__(k, i, sending): return (k.send if sending else k.check)[i]


def plainly(x): return H(x)
def challenge(pk, msg, w): return int(vals(1, "challenge", pk, msg, w)[0])
