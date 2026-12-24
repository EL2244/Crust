"""Field, layout, channels and proofs. One prime field stands for both moduli and for the field of the check."""
from functools import lru_cache

from _inputs_kit import *

P, SPAN, USES, NA, D = 2**31 - 1, 4, ("work", "out", "seed", "pad"), 2, 2      # SPAN numbers in a range, NA attempts, vectors of D values
NC = 2 * NA


def inv(x): return pow(x, -1, P)
def vals(key, n, *label): return [int.from_bytes(x, "little") % P for x in map(bytes, np.frombuffer(flow(8 * n, "vals", key, label), np.uint8).reshape(n, 8))]
def coin(*a): return vals(b"", 1, *a)[0]
def root2(g): return (lambda r: min(r, P - r) if r and r * r % P == g else 0)(pow(g, (P + 1) // 4, P))
def small(seed, V, c): return [x % 201 - 100 for x in vals(b"", D, "dither", seed, V, c)]
def matrix(rho): return vals(b"", D, "A", rho)
def dot(a, b): return sum(x * y for x, y in zip(a, b, strict=True)) % P
def vec(x, n): return isinstance(x, list) and len(x) == n and all(isinstance(v, int) and 0 <= v < P for v in x)


@lru_cache(None)
def lag(xs, z):
    out = []
    for a in xs:
        n = d = 1
        for b in xs:
            if b != a:
                n, d = n * (z - b) % P, d * (a - b) % P
        out.append(n * inv(d) % P)
    return out


def at(pts, z):
    """The polynomial through pts (point -> vector) at z."""
    xs = tuple(sorted(pts))
    return [dot(lag(xs, z), col) for col in zip(*(pts[x] for x in xs))]


def fits(pts, f):
    head = {x: pts[x] for x in sorted(pts)[:f + 1]}
    return all(at(head, x) == v for x, v in pts.items())


def forms(p, rule):
    """A rule on how a value is formed. Corrupt parties follow it too, unless a play says otherwise."""
    p.net.met.add(rule)
    return rule not in p.net.drop


def layout(kind):
    """Names of the values in each section, in order."""
    if kind == "key":
        work, out, K = [("a", i) for i in range(D)], [("s", i) for i in range(D)] + [("rho",)], 2 * D
    else:
        work = [(n, a, i) for a in range(NA) for n, k in (("a", D + 1), ("r", D), ("l", D)) for i in range(k)]
        out = [("sh", i) for i in range(D)] + [(n, c, i) for c in range(NC) for n in ("xh", "yh") for i in range(D)] + [(n, a) for a in range(NA) for n in ("u", "n", "bit")]
        out, K = out + [("rep", i) for i in range(D)] * (kind == "repair"), NA * (4 * D + 2)
    return dict(work=work + [("h", j) for j in range(2 * K)] + [("p", 0), ("p", 1)], out=out), K


def after(served, i, n):
    k = served.index(i)
    return [served[(k + t) % len(served)] for t in range(1, n + 1)]


def windows(lst, f, count): return [sorted(lst[(v + t) % len(lst)] for t in range(min(2 * f + 1, len(lst)))) for v in range(count)]
def leaf(net, k, co, b, use): return net.F(k, "leaf", co, b, use)
def tree(net, k, co, rng): return [H("leaf", leaf(net, k, co, b, u)) for b in range(rng * SPAN, rng * SPAN + SPAN) for u in USES]
def lid(life): return H("life", life["party"], life["keys"])
def name0(co, b, task, lives, dealers, rows): return H("name", co, b, task, {j: lid(x) for j, x in lives.items()}, dealers, rows)
def chan(ch): return ("channel", ch["from"], ch["to"], ch["key"], ch["co"], ch["range"], ch["ct"], ch["root"])
def bare(h): return (h["hashes"], h["sums"])
def challenge(p, view, i, hashes): return coin("gamma", view, i, hashes if forms(p, "challenge") else 0)
def weigh(g, pts): return (pts[-1] + sum(pow(g, t + 1, P) * x for t, x in enumerate(pts[:-1]))) % P      # the last value is the blind
SECTION = dict(deal=("work", "out"), seeds=("seed",), move=("out",))


def point(kind, view, served, f, i, l, sec, n, lf, item):
    """The n points (and the blind's) of l in a dealing of i, from the leaf and the item."""
    st = vals(lf, n + 1, kind, view, sec)
    return st if l in after(served, i, f + (kind != "move")) and sec not in item else [(x + y) % P for x, y in zip(st, item[sec], strict=True)]


class Reader(Party):
    """The tests on headers, leaves and proofs, which processes, the coordinator and outsiders share. B is the record of a block."""

    def sized(s): s.need(size=len(s.pur["vk"]) == 3 * s.pur["f"] + 1)
    def signed(s, j, sig, *m): return j in s.pur["vk"] and s.net.valid(s.pur["vk"][j], sig, s.pid, j, *m)

    def header(s, B, kind, i, h, view, rule):
        f = s.pur["f"]
        if not (set(h) == {"hashes", "sums", "sig"} and set(h["sums"]) == set(SECTION[kind]) and set(h["hashes"]) == set(B["served"]) - {i}
                and all(set(x) <= set(range(len(s.pur["vk"]) + 1)) and vec(list(x.values()), len(x)) for x in h["sums"].values())):
            raise Refused("form")
        s.need(**{rule: s.signed(i, h["sig"], kind, view, bare(h))}, degree=all(len(x) == f + 1 for x in h["sums"].values()))

    def passes(s, B, kind, i, l, sec, lf, item, h=None):
        h, view, n = h or B["heads"][kind, i], B["views"][kind], B["rows_of"](kind, i, sec)
        stream = l in after(B["served"], i, s.pur["f"] + (kind != "move"))
        if not (isinstance(lf, bytes) and isinstance(item, dict) and (stream or vec(item.get(sec), n + 1))):
            raise Refused("form")
        s.need(no_item_on_a_stream=not (stream and item))
        pts = point(kind, view, B["served"], s.pur["f"], i, l, sec, n, lf, item)
        return pts, at({x: [v] for x, v in h["sums"][sec].items()}, l)[0] == weigh(challenge(s, view, i, h["hashes"]), pts)

    def path(s, B, i, l, use, lf, path, rule):
        place = (B["b"] % SPAN) * len(USES) + USES.index(use)
        row = B["rows"].get(i, {})
        s.need(**{rule: H(path) in ([row.get(l)] if s.keeps("entry of victim") else row.values()) and H("leaf", lf) in path}, place=lambda: len(path) == SPAN * len(USES) and path[place] == H("leaf", lf))

    def shown(s, B, kind, i, l, sec, x, h, by=""):
        """Tests what l shows of a dealing of i, and gives the points of l."""
        s.path(B, i, l, sec, x["leaves"][sec], x["path"], by + "shown_path")
        s.need(**{by + "shown_item": H(x["items"][kind]) == h["hashes"][l]})
        pts, ok = s.passes(B, kind, i, l, sec, x["leaves"][sec], x["items"][kind], h)
        s.need(**{by + "shown_sum": ok})
        return pts

    def guilty(s, B, pr):
        """Tests a proof and gives the dealer and the leaves that it opens."""
        i, v = pr["dealer"], pr["victim"]
        if not (i != v and {i, v} <= set(B["served"])):
            raise Refused("form")
        if "seed" in pr:
            ch, ek = dict(pr["channel"]), B["lives"][v]["keys"][i]
            if forms(s, "proof string") or s.corrupt:
                ch.update({"from": lid(B["lives"][i]), "to": lid(B["lives"][v]), "key": H(ek), "co": B["co"], "range": B["b"] // SPAN})
            s.need(proof_channel=s.signed(i, ch["sig"], *chan(ch)), proof_seed=flow(32, "kem", pr["seed"]) == ek)
            s.need(proof_miss=H(tree(s.net, s.net.decaps(pr["seed"], ch["ct"]), B["co"], B["b"] // SPAN)) != ch["root"])
            return i, [u for (k, j) in B["heads"] if j == i for u in SECTION[k]]
        kind, sec = pr["kind"], pr["section"]
        if (kind, i) not in B["heads"] or sec not in SECTION[kind]:
            raise Refused("form")
        s.header(B, kind, i, pr["header"], B["views"][kind], "proof_header")
        s.path(B, i, v, sec, pr["leaf"], pr["path"], "proof_path")
        s.need(proof_item=v in after(B["served"], i, s.pur["f"] + (kind != "move")) or H(pr["item"]) in ([pr["header"]["hashes"][v]] if s.keeps("item of victim") else pr["header"]["hashes"].values()))
        s.need(proof_miss=not s.passes(B, kind, i, v, sec, pr["leaf"], pr["item"], pr["header"])[1])
        return i, [sec]


def record(pur, co, b, task, lives, dealers, rows, less):
    """The public record of a block. A row gives len(dealers) - less values."""
    names, K = layout(task["kind"])
    B = dict(co=co, b=b, task=task, lives=lives, served=sorted(lives), dealers=dealers, rows={i: dict(r) for i, r in rows.items()}, names=names, K=K, per=len(dealers) - less,
             V0=name0(co, b, task, lives, dealers, rows), heads={}, views={}, lists={}, wins={}, replies={}, f=pur["f"])
    B["V"] = B["views"]["deal"] = B["V0"]
    B["rows_of"] = lambda kind, i, sec: -(-len(names[sec]) // B["per"]) if kind == "deal" else sum(i in w for w in B["small"])
    return B


def extract(B, sec, pts):
    """Values of a section at one point, from the points of each dealer."""
    n = -(-len(B["names"][sec]) // B["per"])
    flat = [sum(pow(i, g, P) * pts[i][t] for i in B["dealers"]) % P for t in range(n) for g in range(B["per"])]
    return dict(zip(B["names"][sec], flat))


def levels(B): return 4
def extra(B, k): return {("key", 3): "move", ("sign", 1): "seeds", ("repair", 1): "seeds"}.get((B["task"]["kind"], k))      # the level that holds small headers
def smalls(B, k): return {"move": D, "seeds": NC, None: 0}[extra(B, k)]


def audited(p, B):
    order = sorted(range(NC), key=lambda c: H("audit", B["lists"][1][1], B["replies"][1]["salt"], c))
    rest = sorted(order[NA:]) if forms(p, "audited") else sorted(order[:NA])
    return sorted(order[:NA]), rest


def claims(p, B, k, X):
    """The claims of level k as (pairs, linear part, mask), on points X of one party. A claim opens sum(xy) + linear - mask."""
    R, key = B["replies"], B["task"]["kind"] == "key"
    src = [n for n in B["names"]["work"] if n[0] == "a"]
    if k == 1:
        return [([(X[n], X[n])], 0, 0) for n in src]
    sign = {n: X[n] * inv(root2(g) or 1) % P for n, g in zip(src, R[1]["sums"])}
    if key:
        return [([], sign["a", i], X["s", i]) for i in range(D)] if k == 2 else []
    if k == 2:
        return [c for a in range(NA) for c in [([(sign["a", a, i], X["r", a, i])], 0, X["l", a, i]) for i in range(D)] + [([], (1 + sign["a", a, D]) * inv(2) % P, X["bit", a])]]
    x, use = lambda a, i: (R[2]["sums"][a * (D + 1) + i] + X["l", a, i]) % P, audited(p, B)[1]
    return [c for a in range(NA) for c in [([], x(a, i), X["xh", use[a], i]) for i in range(D)] + [([(x(a, i), X["sh", i]) for i in range(D)], 0, X["u", a])]]


def fold(p, B, X):
    """Points of both factors at the nodes 0 to K, and of the joined value."""
    g, u, v, z, n = B["gamma"], [X["p", 0]], [X["p", 1]], 0, 0
    for k in (1, 2, 3):
        for (pairs, lin, mask), s in zip(claims(p, B, k, X), B["replies"][k]["sums"]):
            n += 1
            w = pow(g, n, P)
            u, v, z = u + [w * a % P for a, _ in pairs or [(0, 0)]], v + [b for _, b in pairs or [(0, 0)]], (z + w * (s + mask - lin)) % P
    return u, v, z


def nodes(B): return [j for j in range(2 * B["K"] + 1) if j != 1]
def poly(u, z): return dot(lag(tuple(range(len(u))), z), u)


def terms(p, B, k, X):
    """What a party weighs by its Lagrange weight at level k."""
    if k < 4:
        return [(sum(a * b for a, b in pairs) + lin - mask) % P for pairs, lin, mask in claims(p, B, k, X)]
    u, v, _ = fold(p, B, X)
    return [(poly(u, j) * poly(v, j) - X["h", t]) % P for t, j in enumerate(nodes(B))]


def ends(p, B, X):
    u, v, z = fold(p, B, X)
    h = {j: (s + X["h", t]) % P for (t, j), s in zip(enumerate(nodes(B)), B["replies"][4]["sums"])}
    h[1] = (z - sum(h[j] for j in range(2, B["K"] + 1))) % P
    out = [poly(u, B["r"]), poly(v, B["r"]), poly([h[j] for j in range(2 * B["K"] + 1)], B["r"])]
    if B["task"]["kind"] == "key":
        o = outputs(p, B, X)
        out.append(dot(vals(b"", D, "tie", B["tie"]), [(a - c) % P for a, c in zip(o["s"], o["sq"])]))
    return out


def outputs(p, B, X):
    R = B["replies"]
    if B["task"]["kind"] == "key":
        return dict(s=[(R[2]["sums"][i] + X["s", i]) % P for i in range(D)], sq=[(R[3]["small"][i] + X["w", i]) % P for i in range(D)], rho=X["rho",])
    use, o = audited(p, B)[1], dict(sh=[X["sh", i] for i in range(D)], rep=[X.get(("rep", i)) for i in range(D)])
    for a in range(NA):
        pub = R[3]["sums"][a * (D + 1):(a + 1) * (D + 1)]
        o[a] = dict(x=[(pub[i] + X["xh", use[a], i]) % P for i in range(D)], y=[(X["yh", use[a], i] + R[1]["small"][use[a] * D + i] + pub[i]) % P for i in range(D)],
                    u=(pub[D] + X["u", a]) % P, n=X["n", a], bit=(R[2]["sums"][a * (D + 1) + D] + X["bit", a]) % P,
                    void=any(root2(g) == 0 for g in R[1]["sums"][a * (D + 1):(a + 1) * (D + 1)]))
    return o


def absorb_list(p, B, k, lst, rows):
    B["rows"].update({i: dict(r) for i, r in rows.items()})
    if forms(p, "list in view"):
        B["V"] = H("list", B["V"], lst, rows)
    n = {1: len([x for x in B["names"]["work"] if x[0] == "a"]), 4: 2 * B["K"]}.get(k, D * (k == 2) if B["task"]["kind"] == "key" else NA * (D + 1))
    B["lists"][k], B["wins"][k] = (lst, B["V"]), windows(lst, B["f"], n)
    if extra(B, k):
        B["small"], B["views"][extra(B, k)] = windows(lst, B["f"], smalls(B, k)), B["V"]


def absorb_reply(p, B, k, rep):
    old = B["V"]
    B["V"] = H("reply", B["V"], rep["sums"], rep.get("small"), rep.get("salt") if forms(p, "salt in view") else 0, {i: bare(h) for i, h in rep.get("heads", {}).items()})
    B["replies"][k] = rep
    seen = B["V"] if forms(p, "coin") else old
    if k == 3:
        B["gamma"], B["tie"] = coin("join", seen), B["V"]
    if k == 4:
        B["r"] = coin("fold", seen)
