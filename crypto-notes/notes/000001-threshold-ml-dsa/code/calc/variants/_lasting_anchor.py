"""A small model of proofs/glaze-lasting-anchor.md on the session of _lasting_session.py (late form): anchor run, anchored session, later links and join.

Real: the steps on messages, with rows, covers, pads, tags, column tests and the tests K2 to K4, modulo Q. A later link takes steps 2 to 5 of proofs/glaze-lasting-links.md.
Ideal: the first store, which is dealt to T holders with tied links as Lemma T describes it, and the transfers and trees of a link. Each start and each link counts as approved, and a pair may make many links unless the net has the field single.
A mark names a party and goes with each pass of a link from it. The tag of a store covers name, share and the flags tied. A pair key that a party lacks reads as a public one.
Four anchor samples of degree 8 fix a key of rank 2 modulo Q: a short image has about 25 of 61 bits in each of 32 places, and the key has 16 places.
"""
import numpy as np

from _inputs_kit import H, Net, Refused, step
from _lasting_session import *

NA, SE, WIDE, X = 4, 3.0, 2.0**13, RANK * DEG  # honest sessions pass all tests also on noise of width WIDE
LOW = np.array([lag(COL[:K], c) for c in COL], object)  # values at the first K columns to values at all columns
BASE = {"size", "unmarked", "task", "store in the task", "own nonce", "vectors", "weights", "pad on samples", "K1", "own commitment", "differences first", "tag on differences",
        "echo", "commitments", "K2", "column test", "count", "order", "unmarked now", "tag on opening", "mark", "write first", "pad over all", "labels", "pad on products",
        "C7", "group", "claims hashed", "beta", "covers by group", "differences hashed", "tag names the group", "sum of R", "K9 bound", "K9 class"}


class Met(set):
    """The rules of the base model have their rows in lasting_pool_toy.py."""

    def add(s, x): return None if x in BASE else set.add(s, x)


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.reading, n.ideal, n.truth = Met(), "count", {}, {}
        keys = {(i, j): n.rng.bytes(32) for i in range(N) for j in range(i + 1, N)}
        n.ps = [Holder(n, i, {j: keys[min(i, j), max(i, j)] for j in range(N) if j != i}, i in (4, 5)) for i in range(N)]


def avec(root, sid, count): return [cut(res(X, Q, "anchor", root, sid, j)) for j in range(count)]
def wide(seed, cols): return np.rint(np.random.default_rng(list(H(seed, "wide"))).normal(0, S_G, (M, cols))).astype(int).astype(object)
def gram(G, bound): return np.linalg.eigvalsh(G.astype(float) @ G.astype(float).T)[-1] <= bound
def record(root, sid, t, A): return dict(sid=sid, t=t, A=A, mat=matrix(lambda x: inner(A, x), X), id=H("anchor", root, sid, t))
def seal(st): return H("seal", st["name"], st["f"], st["tied"])
def blank(p, root, name, f, anchors): return dict(key=p.me["key"], k=p.me["k"], root=root, name=name, f=f, p={}, v={}, lp={}, lv={}, tied=set(), begun=set(), marks=set(), anchors=anchors)
def rows_of(f): return f[:X].reshape(-1, K).dot(ENC.T) % Q
def fill(x): return np.concatenate([x, np.zeros((10 - len(x), COLS), object)])  # no rows on the square
def betas(lid, seed): return np.append(res(4, Q, "beta", lid, seed), 1)  # the weights on the four rows of a link and on its mask row


def first(net, S0):
    """The ideal set-up among S0: shares and tied links. It returns the name."""
    g = net.rng
    sk = O(g.integers(0, 2, X) - g.integers(0, 2, X))
    v = np.concatenate([sk] + [mul(cut(sk)[a], cut(sk)[b]) for a, b in PAIRS])
    co, name = [v] + [res(len(v), Q, g.bytes(16)) for _ in range(T - 1)], g.bytes(16)
    net.truth[name] = v % Q
    for i in S0:
        st = net.ps[i].stores[name] = blank(net.ps[i], name, name, sum(c * (i + 1) ** e for e, c in enumerate(co)) % Q, {})
    for j in S0:
        for h in S0:
            if h != j:
                a, b, lid = net.ps[j].stores[name], net.ps[h].stores[name], g.bytes(16)
                seeds, dig, tag = [[g.bytes(16) for _ in range(2**B)] for _ in COL], O(g.integers(0, 2**B, COLS)), res(4 * COLS, Q, g.bytes(16)).reshape(4, COLS)
                a["p"][h], a["lp"][h], b["lv"][j] = (seeds, fill(tag)), lid, lid
                b["v"][j] = [[s if x != dig[c] else None for x, s in enumerate(col)] for c, col in enumerate(seeds)], dig, fill((dig * rows_of(a["f"]) - tag) % Q)
                a["tied"].add(lid), b["tied"].add(lid), a["begun"].add(("p", h)), b["begun"].add(("v", j))
    for i in S0:
        net.ps[i].stores[name]["seal"] = seal(net.ps[i].stores[name])
    return name


class Holder(Signer):
    def __init__(s, net, i, keys, corrupt):
        s.me, s.stores, s.lk, s.lo, s.jn = dict(key=b"signing key", k=keys), {}, None, None, None
        super().__init__(net, i, dict(s.me, marks=set()), corrupt)

    def key_of(s, j): return s.me["k"].get(j, b"no key")
    def tag(s, j, frm, to, *m): return H("tag", s.key_of(j), s.me["key"], frm, to, m)
    def zs(s, count, m, *label, over=None): return sum((1 if j > s.i else -1) * res(count, m, "zs", s.key_of(j), label) for j in over or s.S if j != s.i) % m
    def stream(s, j, frm, to, count, *label): return res(count, Q, "cover", s.key_of(j), frm, to, label) if frm != to else O([0] * count)

    def held(s, name, *partners):
        if name not in s.stores or any(j not in s.me["k"] for j in partners):  # partners of links and sessions are members, as the base files test
            raise Refused("fields")
        s.need(tag_on_the_store=s.stores[name]["seal"] == seal(s.stores[name]))
        return s.stores[name]

    def turn(s, *at):
        super().turn(*at)
        s.need(pinned_links=s.pin == {j: (s.st["lp"].get(j), s.st["lv"].get(j)) for j in s.o})

    def begin(s, st, end):
        """On single links a party begins or answers one link for each partner and direction, the tied one included."""
        if getattr(s.net, "single", False) and not s.corrupt and end in st["begun"]:
            raise Refused("count of links")
        st["begun"].add(end)

    # A link from prover j to verifier h. Take, open and done answer once in a making, and a failed tag or opening ends it. Other refusals leave it as it stands.
    @step("name", "j")
    def link_ask(s, name, j):
        s.begin(s.held(name, j), ("v", j))
        s.lk = dict(st=s.held(name, j), j=j, nonce=s.fresh())
        return s.lk["nonce"]

    @step("name", "h", "nonce")
    def link_offer(s, name, h, nonce):
        st, mine = s.held(name, h), s.fresh()
        s.begin(st, ("p", h))
        lid, seeds = H("link", name, s.i, h, mine, nonce), getattr(s, "seeds", None) or [[s.fresh(16) for _ in range(2**B)] for _ in COL]
        s.net.ideal[lid] = seeds
        val = np.concatenate([rows_of(st["f"]), [ENC.dot(res(K, Q, s.fresh())) % Q]])
        u, tag = leaves(seeds, 5, "link", lid)
        s.lo, diff = dict(st=st, h=h, lid=lid, seeds=seeds, val=val, tag=tag), (val - u) % Q
        return mine, diff, s.tag(h, s.i, h, "link", lid, diff)

    @step("nonce", "diff", "tag")
    def link_take(s, nonce, diff, tag):
        k = s.lk
        if k is None or "lid" in k:
            raise Refused("link")
        lid = k["lid"] = H("link", k["st"]["name"], k["j"], s.i, nonce, k["nonce"])
        if tag != s.tag(k["j"], k["j"], s.i, "link", lid, diff):
            raise Refused("link")
        dig = k["dig"] = O(s.net.rng.integers(0, 2**B, COLS))
        k["seeds"] = [[x if c != dig[e] else None for c, x in enumerate(col)] for e, col in enumerate(s.net.ideal[lid])]
        u, t = leaves(k["seeds"], 5, "link", lid)
        k["key"], k["seed"] = (dig * (u + diff) - t) % Q, s.fresh()
        return k["seed"], s.tag(k["j"], s.i, k["j"], "seed", lid, k["seed"])

    @step("seed", "tag")
    def link_open(s, seed, tag):
        o = s.lo
        if o is None:
            raise Refused("link")
        s.need(one_opening="asked" not in o)
        o["asked"] = True
        if tag != s.tag(o["h"], o["h"], s.i, "seed", o["lid"], seed):
            raise Refused("link")
        o["st"]["p"][o["h"]], o["st"]["lp"][o["h"]] = (o["seeds"], fill(o["tag"][:4])), o["lid"]
        w = betas(o["lid"], seed)
        values = w.dot(o["val"])[:K] % Q
        x = values, H("tags", o["lid"], seed, values, w.dot(o["tag"]) % Q)
        return x, s.tag(o["h"], s.i, o["h"], "open", o["lid"], x)

    @step("x", "tag")
    def link_done(s, x, tag):
        k = s.lk
        if k is None or "key" not in k:
            raise Refused("link")
        s.need(one_pass_of_a_link=k.get("end") != "passed", a_failure_ends_a_link=k.get("end") != "failed")
        k["end"] = "failed"
        if tag != s.tag(k["j"], k["j"], s.i, "open", k["lid"], x) or x[1] != H("tags", k["lid"], k["seed"], x[0], (k["dig"] * LOW.dot(x[0]) - betas(k["lid"], k["seed"]).dot(k["key"])) % Q):
            raise Refused("link")
        k["end"] = "passed"
        k["st"]["v"][k["j"]], k["st"]["lv"][k["j"]] = (k["seeds"], k["dig"], fill(k["key"][:4])), k["lid"]
        k["st"]["marks"].discard(k["j"])
        return True

    # Both kinds of run start alike. The kind is "anchor" or "late".
    @step("S", "name", "form", "anchor?")
    def start(s, S, name, form, anchor=None):
        s.at = None if s.keeps("a start ends the open run") else s.at
        if form not in ("anchor", "late"):
            raise Refused("fields")
        s.st = s.held(name, *[j for j in S if j != s.i])
        s.need(size=len(S) >= T and len(set(S)) == len(S) and s.i in S, unmarked=not s.st["marks"] & set(S))
        s.S, s.o, s.form, s.opened = S, [j for j in S if j != s.i], form, [0, 1]
        if any(j not in s.st["p"] or j not in s.st["v"] for j in s.o) or form == "late" and anchor not in s.st["anchors"]:
            raise Refused("fields")
        if form == "anchor":
            s.need(tied_links=all(s.st[k][j] in s.st["tied"] for j in s.o for k in ("lp", "lv")))
        s.an, s.pin, s.nonce, s.at = s.st["anchors"].get(anchor), {j: (s.st["lp"][j], s.st["lv"][j]) for j in s.o}, s.fresh(), 0
        return s.nonce

    def names(s, j, h): return (s.pin[h] if j == s.i else s.pin[j][::-1]) if s.uses("names of links") else 0
    def label(s, j, h, use): return super().label(j, h, use), s.names(j, h)

    def commit(s, h, vals):
        diff = super().commit(h, vals)[0]
        return diff, s.tag(h, s.i, h, s.sid, s.names(s.i, h), diff)

    def tags(s, tags, rule, *m):
        if rule == "tag_on_differences":
            m = (m[0], {j: s.names(j, s.i) for j in s.o}, m[1])
            s.diffs = m[2]
        super().tags(tags, rule, *m)

    def verify(s, e, hand, target):
        s.key = {j: s.keys(j, s.diffs[j], "rows") for j in s.o}  # on the links that stand now, which are the pinned ones
        return super().verify(e, hand, target)

    @step("nonces", "A?")
    def upload(s, nonces, A=None):
        if s.form == "late":
            named = s.an["id"] if s.uses("anchor in the task") else 0
            s.form, out = ("late", named), None
            try:
                out = Signer.upload.__wrapped__(s, nonces)
            finally:
                s.form = "late"
            s.res = s.nz - s.ph
            return out
        s.turn(0)
        s.need(own_nonce=nonces.get(s.i) == s.nonce)
        s.sid = s.dg = H("sid", s.me["key"], s.st["name"], s.S, "anchor", nonces)
        count = NA if s.uses("four samples") else RANK
        s.a = avec(s.st["root"], s.sid, count) if A is None or s.uses("anchor vectors") else A
        s.lam = weight(s.S, s.i)
        s.f, s.ph, s.y = s.lam * s.st["f"] % Q, s.gauss(SE if s.uses("narrow noise") or s.corrupt else WIDE, DEG * count), s.gauss(SY, M)
        s.pad = s.zs(DEG * count, Q, "anchor", s.sid) if s.uses("pad on anchor samples") else O([0] * DEG * count)
        s.ct, s.rnd, s.rows, s.cover = (inner(s.a, s.f[:X]) + s.ph + s.pad) % Q, [s.fresh() for _ in range(4)], {}, {}
        hand, s.at = {h: s.commit(h, s.y % Q) for h in s.o}, 1
        return dict(ct=s.ct, cm=[H("cm", s.sid, s.i, e, r) for e, r in enumerate(s.rnd)], hand=hand)

    @step("ct", "cm", "hand")
    def toss1(s, ct, cm, hand):
        out = Signer.toss1.__wrapped__(s, ct, cm, hand)
        s.sum = ct % Q if s.form == "anchor" else s.sum
        return out

    @step("rnd", "tags")
    def project(s, rnd, tags):
        s.turn(2)
        seed, s.at = s.total(0, rnd, tags), 3
        if s.form == "anchor":
            s.G = wide(seed, len(s.ph))
            s.need(K2=gram(s.G, 2 * GRAM))
            s.z = s.y + s.G.dot(s.ph)
            return s.z
        s.G, s.G2 = gmat(seed), wide(seed, len(s.an["t"])) * s.uses("anchor in the test")
        s.need(K2=gram(s.G, GRAM), K2_on_the_anchor=gram(s.G2, 2 * GRAM))
        s.z = (s.y + s.G.dot(s.ph) - s.G2.dot(s.an["mat"].dot(s.f[:X]))) % Q
        return (s.z + (s.zs(M, Q, "project", s.dg) if s.uses("pad on z") else 0)) % Q

    @step("z")
    def toss2(s, z):
        s.turn(3)
        if s.form == "anchor":
            s.need(anchor_K3=lambda: sum((z - s.z) ** 2) <= len(s.o) * B1)
            s.zsum = z
        else:
            s.zsum = cen(z + s.G2.dot(s.an["t"]), Q)
            off = s.G.dot(s.res) if s.uses("K3 on shown values") else -s.y - s.G.dot(s.ph)
            s.need(K3=lambda: sum((s.zsum + off) ** 2) <= (len(s.S) - 7 / 8) * B1)
        s.view(z)
        return s.opening(1, 4)

    @step("rnd", "tags")
    def early(s, rnd, tags):
        s.turn(4)
        s.chi, s.at = res(M, Q, s.total(1, rnd, tags)), 5
        if s.form == "anchor":
            return s.test(0, np.concatenate([-s.chi.dot(s.G).dot(matrix(lambda x: inner(s.a, x), X)) % Q, O([0] * 3 * DEG)]), s.chi)
        wl, wf = early_weights(s.a, s.G, s.chi, "late")
        wl[:X] = (wl[:X] - s.chi.dot(s.G2).dot(s.an["mat"])) % Q
        return s.test(0, wl, wf)

    @step("hand")
    def multiply(s, hand):
        if s.form != "late":
            raise Refused("fields")
        s.zsum = s.zsum - s.G2.dot(s.an["t"])  # the target: z less G' t', less the own value with no pad
        s.dg0 = s.dg
        return Signer.multiply.__wrapped__(s, hand)

    @step("hand")
    def anchored(s, hand):
        if s.form != "anchor":
            raise Refused("fields")
        s.turn(5)
        s.need(anchor_K4=s.verify(0, hand, s.chi.dot(s.zsum - s.z - s.G.dot(s.sum - s.ct + s.pad))))
        r = record(s.st["root"], s.sid, s.sum, s.a)
        s.st["anchors"][r["id"]] = r
        return {h: s.vouch(h, s.st["root"], r["id"]) for h in range(N) if h != s.i}

    def vouch(s, h, root, aid): return s.tag(h, s.i, h, "anchor", root if s.uses("anchor tag names the store") else 0, aid)

    @step("name", "anchor", "h")
    def vouch_for(s, name, anchor, h):
        s.need(vouch_for_a_held_anchor=anchor in s.held(name)["anchors"])
        return s.vouch(h, s.held(name)["root"], anchor)

    @step("name", "sid", "t", "tags")
    def take_anchor(s, name, sid, t, tags):
        st = s.held(name)
        r = record(st["root"], sid, t, avec(st["root"], sid, len(t) // DEG))
        good = [j for j, x in tags if j in s.me["k"] and x == s.tag(j, j, s.i, "anchor", st["root"] if s.uses("anchor tag names the store") else 0, r["id"])]
        s.need(T_tags=len(good) >= T, distinct_tags=len(set(good)) >= min(T, len(good)), four_samples=len(t) == NA * DEG)
        st["anchors"][r["id"]] = r
        return True

    # Join: the holders in S give n its point.
    @step("S", "n", "name", "root", "anchor")
    def join_start(s, S, n, name, root, anchor):
        s.jn = None
        s.need(join_size=len(set(S)) == len(S) >= T, join_members=set(S) <= set(range(N)), joiner_outside=n not in S, joiner_a_member=n in range(N))
        if s.i in S and s.held(name)["root"] != root or s.i not in S and s.i != n:
            raise Refused("fields")
        if s.i in S:
            s.need(holder_has_the_anchor=anchor in s.held(name)["anchors"])
        if s.i not in S:
            s.need(no_store_stands=name not in s.stores)
        s.jn = dict(S=S, n=n, name=name, root=root, anchor=anchor, nonce=s.fresh())
        return s.jn["nonce"]

    def run_id(s, r, kind, nonces):
        s.need(own_nonce_in_a_join=nonces.get(s.i) == r["nonce"])
        r["sid"] = s.last = H(kind, s.me["key"], [r[k] for k in sorted(r) if k not in ("nonce", "sid")], nonces)
        return r["sid"], r["sid"] if s.uses("pad on sid") else 0, r["sid"] if s.uses("cover on sid") else 0

    @step("nonces", "point?", "factor?")
    def join_give(s, nonces, point=None, factor=None):
        r, s.jn = s.jn, None
        if r is None or s.i not in r["S"]:
            raise Refused("fields")
        sid, pad, lab = s.run_id(r, "join", nonces)
        S, n, f = r["S"], r["n"], s.held(r["name"])["f"]
        w = lag([j + 1 for j in S], n + 1 if point is None or s.keeps("join point") else point)[S.index(s.i)]
        out = (w if factor is None or s.keeps("join weights") else factor) * f
        out = out + (s.zs(len(f), Q, "join", pad, over=S) if s.uses("join pad") else 0) + (s.stream(n, s.i, n, len(f), "join", lab) if s.uses("join cover") else 0)
        return out % Q, s.tag(n, s.i, n, "join", sid)

    @step("nonces", "total", "tags", "sid", "t")
    def join_take(s, nonces, total, tags, sid, t):
        r, s.jn = s.jn, None
        if r is None or s.i != r["n"]:
            raise Refused("fields")
        run, _, lab = s.run_id(r, "join", nonces)
        a = record(r["root"], sid, t, avec(r["root"], sid, len(t) // DEG))
        s.need(anchor_fits_the_task=a["id"] == r["anchor"])
        s.need(join_tags=all(tags.get(j) == s.tag(j, j, s.i, "join", run) for j in r["S"]))
        s.need(no_store_stands=r["name"] not in s.stores)
        covers = sum(s.stream(j, j, s.i, len(total), "join", lab) for j in r["S"]) if s.uses("join cover") else 0
        st, old = blank(s, r["root"], r["name"], (total - covers) % Q, {a["id"]: a}), s.stores.get(r["name"])
        s.keeps("no links after a join")
        st.update({k: old[k] for k in ("p", "v", "lp", "lv")} if old and not s.keeps("no links after a join") else {})
        st["seal"], s.stores[r["name"]] = seal(st), st
        return True
