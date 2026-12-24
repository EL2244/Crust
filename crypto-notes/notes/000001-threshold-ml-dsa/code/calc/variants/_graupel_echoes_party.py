"""Parties that take messages, for graupel_echoes_inputs.py (Table A of proofs/resets-graupel.md).

Rings, rows and the checks of rounds 24 to 31 and of a resharing come from _smooth_keygen_party.py and _smooth_keygen_table.py. They stand for the base and are never dropped here.
"""
import copy

from _inputs_kit import xor
from _smooth_keygen_lead import *

OWN = {"sound KEM key", "sound secret", "form told", "one form", "form in task", "secret in coins", "sid in coins", "digest at all", "digest of points", "names", "sender", "key in draws", "rid in draws", "coin key in draws"}
OWN |= {"verdicts from log", "orders in log", "log first", "log sum", "log chain", "log count", "log not restored", "first ends", "one log", "closed replay", "one act"}
OWN |= {"%s %s" % (x, r) for x in ("echo", "all senders", "digest", "order") for r in ("23a", "25a")}
Q0, NAME, WIDE = 1048573, {"23a": "upload", "25a": "project"}, 256 * q
S1, DELTA, EVEN = (13, 14), (Q + q // 2) // q, 2 * np.arange(8)      # the rows that hold s1 under the opening key
P, PV, LOCK, KAPPA, TWO = 769, 769**3, 32, 4.72705, np.array(PR[:2])[:, None]      # v has three digits, and each of four lock secrets 32 values
# The deviation of x, the weight of u and the constant in the noise of the test. A wide nonce is about 20 times the usual shift c s, as at true sizes, and a narrow one about twice.
TEST = {"wide": (470, 78, 7 * PV // 320), "narrow": (40, 5410, 0)}
def drawn(source, use, size): return flow(size, "drawn", source, use)
def twin(p): return copy.deepcopy(p, {id(p.net): p.net})
def task_of(net, com, form): return (b"graupelB" if form == "B" and net.uses("form in task") else b"graupel1", H(com))
def early(net, hk, string, sid): return flow(32, "coins", hk if net.uses("secret in coins") else b"", string, sid if net.uses("sid in coins") else b"")
def masks(key): return gauss(MASK, NX, key, 1)
def coins(net, key, n, string, use, k, tid, rid=None): return flow(64, "reshare-draw", key if net.uses("key in draws") else b"", n, string, use, k, rid if rid and net.uses("rid in draws") else tid)


def pair(i, j, out, got, ctx):
    """The key of a pair at party i, from the ciphertext and secret that it sent and those that it got."""
    cts = (out[0], got[0]) if i < j else (got[0], out[0])
    return xor(flow(32, "pair", out[1], i, j, ctx, cts), flow(32, "pair", got[1], j, i, ctx, cts))


class Land(World):
    """The evaluation of a block and the product by a lock secret are ideal: ciphertexts under the opening key with the right phase and a short error.
    plain holds what each block encrypts, and only the last test of a play reads it. Three choices of a host are left open by the rules of the table:
    named, its framing names the session; hoards, it logs a message before it tests the order; prompt, a write that comes after its step ends before the next step."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.kept, n.plain, n.test, n.named, n.hoards, n.prompt = {}, {}, "wide", True, False, False

    def uses(n, rule): return rule not in OWN or super().uses(rule)
    def widths(n): return (lambda x: (x, 0.0913 * KAPPA * x, 0.0913 * KAPPA * x / 6))(TEST[n.test][0])      # of x, and of a signer's noise on both parts of the nonce

    def once(n, make, *key):
        if key not in n.kept:
            n.kept = dict(list(n.kept.items())[-600:]) if len(n.kept) > 1200 else n.kept
            n.kept[key] = make()
        return n.kept[key]

    def secrets(n, tab):
        M, z = n.halves(tab["seed"], Q0), ZERO[0]
        return n.once(lambda: next(x for x in n.truth.values() if abs(centred(tab["ct0"][z][0] + M[z, PR[0]] @ part(x, "ok"), PR[0])).max() < 999), "secrets", tab["seed"])

    def seal(n, tab, payload, *label):
        g = np.random.default_rng(list(flow(16, "half", tab["seed"], label)))
        half = np.array([g.integers(0, p, (payload.shape[1], 16)) for p in PR[:2]])
        return (payload + gauss(3.2, payload.shape[1], n.root, tab["seed"], label) - half @ part(n.secrets(tab), "ok")) % TWO, half

    def scaled(n, tab, values, m, *label): return n.seal(tab, np.rint(values * (Q / m)).astype(np.int64) % TWO, *label)

    def gamma(n, tab):
        sx, wu, _ = TEST[n.test]
        return n.once(lambda: n.scaled(tab, np.rint(wu / (2 * KAPPA) * part(n.secrets(tab), "a") * [3, 2, 2, 2]) % PV, PV, "gamma"), "gamma", tab["seed"])

    def block(n, tab, id):
        def make():
            (sx, wu, e0), g, s = TEST[n.test], np.random.default_rng(list(flow(16, "generator", n.root, tab["seed"], id))), part(n.secrets(tab), "s").reshape(4, 8)
            x, r = np.rint(g.normal(0, sx, (7, 4, 8))).astype(np.int64), g.integers(0, PV, 7)
            E, cell = np.rint(wu * KAPPA * sx**2 * g.exponential(1, 7)).astype(np.int64) + e0, 32 * r // PV
            u = sum(w * x[:, j] @ turns(s[j]) for j, w in enumerate((1, 1, 6, 6)))
            out = dict(x=n.scaled(tab, (x * KAPPA / np.array([1, 1, 6, 6])[:, None]).ravel(), q, id, "x"), u=n.scaled(tab, (wu * u % PV).ravel(), PV, id, "u"),
                       head=n.scaled(tab, (E + r) % PV, PV, id, "head"), hot=n.scaled(tab, np.eye(32)[cell].ravel(), P, id, "hot"))
            n.plain[id] = dict(x=x, u=u, cell=cell)
            return out | dict(hash=H(out), id=id)
        return n.once(make, "block", id)

    def lock(n, tab, j): return (lambda g: g[0] - g[1])(np.random.default_rng(list(flow(16, "lock secret", n.root, tab["seed"], j))).integers(0, 2, (2, LOCK)))
    def switch(n, tab, j, ct): return n.seal(tab, (ct[0] + ct[1] @ part(n.secrets(tab), "ok")) * n.lock(tab, j) % TWO, "switch", j, H(ct))


class Place(Holder):
    """One party of one committee. source is what the adversary puts behind its generator. A ghost is a stand-in of the adversary, which gets nothing from the engine."""

    def __init__(s, net, name, corrupt=False, source=None, ghost=False):
        Party.__init__(s, net, name, corrupt)
        s.build, s.told, s.store, s.run, s.ghost = {}, {}, {}, None, ghost
        sound = s.keeps("sound KEM key"), s.keeps("sound secret")
        s.dk = s.fresh(32) if sound[0] or source is None else drawn(source, "kem", 32)
        s.hk = s.fresh(64) if sound[1] or source is None else drawn(source, "secret", 64)
        s.ek = flow(32, "kem", s.dk)

    def keeps(s, rule): return super().keeps(rule) if rule in OWN else not s.corrupt
    def link(s, j): return s.run["keys"][j]
    def keyed(s, b, cts, ctx): return {j: pair(b["i"], j, b["out"][j], (ct, s.net.decaps(s.dk, ct)), ctx) for j, ct in cts.items()}
    def tag(s, peer, name, sender, view): return H("tag", s.link(peer), NAME[name] if s.net.uses("names") else "echo", sender if s.net.uses("sender") else 0, view)

    def write(s, place, gk, share, tab):
        b = s.run
        s.base("place free", place not in s.store)
        kept = {j % 128: flow(32, "stored", s.link(j), b.get("rid") or b["sid"]) for j in b["new"] if j != b["i"]}
        expect = {j: H("tag", s.link(j), "stored", j, H(gk)) for j in b["new"] if j != b["i"]}
        s.store[place] = dict(gk=gk, share=share, table=tab, expect=expect, mark=False, keys=kept, i=b["i"] % 128, ck=flow(32, "coin-key", s.hk, gk["handle"], H(share, kept)))
        out, s.run = s.tags("stored", H(gk), b["new"]), None
        return out

    # Key generation
    @step("task", "i", "string")
    def admit(s, task, i, string):
        com, form = s.told["generate"]
        s.base("admission", 1 <= i <= com["N"] and com["keys"][i - 1] == s.ek and len(set(com["keys"])) == com["N"] and (H(com), i) not in s.store and "note" not in s.store and len(string) == 64 and task in (task_of(s.net, com, "A"), task_of(s.net, com, "B")))
        s.need(form_told=task == task_of(s.net, com, form))
        form = form if task == task_of(s.net, com, form) else "AB"[task[0] == b"graupelB"]
        every = range(1, com["N"] + 1)
        s.run = dict(at=0.2, task=task, com=com, i=i, T=com["T"], all=every, new=every, head=head(5, {}), q0=Q0, form=form, string=string, up=int(i <= com["T"]),
                     nonce=flow(64, s.hk if s.net.uses("secret in coins") else b"", string, task))
        return s.run["nonce"]

    @once(0.2, "nonces")
    def r1(s, b, nonces):
        s.base("own nonce", len(nonces) == len(b["all"]) and nonces[b["i"] - 1] == b["nonce"])
        b["sid"] = b["dg"] = H("sid", b["task"], nonces)
        b["key"] = early(s.net, s.hk, b["string"], b["sid"])
        b.update(at=0.5, out={j: s.net.encaps(b["com"]["keys"][j - 1], flow(32, b["key"], "kem", j)) for j in b["all"] if j != b["i"]})
        return dict(cts={j: x[0] for j, x in b["out"].items()})

    @once(0.5, "cts")
    def final(s, b, cts):
        s.base("count", cts.keys() == b["out"].keys())
        b["keys"] = s.keyed(b, cts, H(b["com"]))
        s.took(1, "engine")
        return dict(tags=s.tags("final", b["dg"], b["all"]))

    @once(1, "tags")
    def r23(s, b, tags):
        s.base("final", s.tagged("final", b["dg"], tags, b["all"]))
        s.took(24)
        b["cl"] = claims(True)
        counts, up, key = [width(p) for _, p in b["cl"]], b["up"], b["key"]
        b["e"] = s.net.engine(b["sid"], len(b["all"]), NR * KR + KR + sum(counts), b["i"])
        b["e"] = {f: v * (not s.ghost) for f, v in b["e"].items()}
        b["a"], b["m2"] = up * masks(key), up * gauss(M2, KR, key, 5)
        b["m"] = up * np.array([gauss(WIDTH[v], KR, key, 3, r) for r, v in enumerate(VALUES)])
        b["n"] = [up * gauss(MASK, n, key, 6, c) for c, n in enumerate(counts)]
        for c, (kind, p) in enumerate(b["cl"]):
            if kind != "shares":
                b["n"][c] -= digits(np.array(centred(sum(3**k * int(x) for k, x in enumerate(b["n"][c])), p)), counts[c])
        mine = np.r_[b["a"], 0, 0, b["m"].ravel(), b["m2"], np.concatenate(b["n"])]
        return dict(open=(b["e"]["value"][:-12] - mine + s.pad(23, len(mine))) % PM, coin=s.coin(0))

    def ahead(s, b, name, before, make, then):
        """After the reply to round 23 or 25. Form A sends the next round. Form B sends its tags."""
        if b["form"] == "A":
            b["at"] = then
            return dict(body=make(b))
        b["wait"] = view = b["dg"] if s.net.uses("digest " + name) else before
        out = dict(tags={j: s.tag(j, name, b["i"], view) for j in b["all"][:b["T"]] if j != b["i"]})
        if not s.net.uses("order " + name):      # the next round rides with the tags
            now, b["dg"] = b["dg"], H("view", b["dg"])
            out["body"], b["dg"] = make(b), now
        return out

    def passed(s, b, name, tags, make, then):
        others = [j for j in b["all"] if j != b["i"]]
        s.base("form", sorted(tags) == (others if b["up"] else []) and all(len(x) == 32 for x in tags.values()))
        if b["up"]:
            of = [j for j in others if s.keeps("all senders " + name) or j <= b["T"]]
            s.need(**{"echo " + name: all(tags[j] == s.tag(j, name, j, b["wait"]) for j in of)})
        if b["up"] or s.net.uses("digest at all"):
            s.took(then)
        b["at"] = then
        return dict(body=make(b))

    @once(24, "open", "coin")
    def r24(s, b, open, coin):
        s.base("form", len(open) == len(b["e"]["value"]) - 12 and len(coin) == 3 and min(open.min(), coin.min()) >= 0 and max(open.max(), coin.max()) < PM)
        s.base("bits", open[NX] == 1 and open[NX + 1] == 1)
        before = b["dg"]
        s.took(24.2, open, coin)
        s.store["note"] = b["sid"]
        b.update(o=centred(open[:NX], PM), bits=open[NX:NX + 2], d=open[NX + 2:], coins={0: coin}, rho=H("rho", coin), seed=H("seed", coin), dg23=b["dg"])
        return s.ahead(b, "23a", before, s.upload, 24.5)

    @once(24.2, "tags")
    def e24(s, b, tags): return s.passed(b, "23a", tags, s.upload, 24.5)

    def upload(s, b):
        if not b["up"]:
            return {}
        M, i, T = s.net.halves(b["seed"], Q0), b["i"], b["T"]
        b["err"] = [gauss(SIG, v, b["key"], 7, b["dg23"], r) for r, v in enumerate(VALUES)]
        ct0 = [np.array([(phi(M, Q0, r, p, b["a"]) + b["err"][r]) % p for p in row[2]]) for r, row in enumerate(rows(Q0))]
        sums = [[sum(3**k * int(x) for k, x in enumerate(n)) % p for n, c in zip(b["n"], b["cl"]) if c == ("shares", p)] for p in PR[:2]]
        follow = [(i - 1 + d) % len(b["all"]) + 1 for d in range(1, T)]
        pts = [{0: np.r_[part(b["a"], "ok") % p, sums[t]]} | {j: s.point("point", i, j, p) for j in follow} for t, p in enumerate(PR[:2])]
        b["mine"] = np.array([through(x, i, p) for x, p in zip(pts, PR)])
        sent = {j: np.array([(through(x, j, p) + s.point("encrypt", i, j, p)) % p for x, p in zip(pts, PR)]) for j in b["all"] if j != i and j not in follow}
        return dict(ct0=ct0, t=matrix(b["rho"]) @ (part(b["a"], "s") % q) % q, points=sent)

    def point(s, label, j, i, p):
        late = s.run.get("next") if s.name == i and not s.net.uses("digest of points") else None      # a receiver that first takes in the reply to round 24
        return below(p, 16 + CLAIMS, label, s.link(i + j - s.run["i"]), s.run["sid"], j, i, late or s.run["dg"], p)

    def table(s, **m):
        if s.run:
            s.run["next"] = H("view", s.run["dg"], m["ct0"], m["t"])
        return super().table(**m)

    @once(25.5, "coin")
    def r26(s, b, coin):
        s.base("form", len(coin) == 3 and coin.min() >= 0 and coin.max() < PM)
        before = b["dg"]
        s.took(25.7, coin)
        b["coins"][1], b["Pi"] = coin, projection(b["sid"], coin.tobytes())
        return s.ahead(b, "25a", before, s.project, 26.5)

    @once(25.7, "tags")
    def e26(s, b, tags): return s.passed(b, "25a", tags, s.project, 26.5)

    def project(s, b):
        z, m2, _ = s.shared("value")
        pr = [b["Pi"][:, :v] @ b["err"][r] + b["m"][r] for r, v in enumerate(VALUES)] if b["up"] else None
        return dict(pr=pr, masks=(b["Pi"] @ z[NX:] + m2 + s.pad(26, KR)) % PM)

    # Resharing. Steps 4 to 7 are those of the base.
    @step("request", "i", "string", "table?")
    def move(s, request, i, string, table=None):
        gk, old, new, S = s.told["move"]
        s.base("request", request == (H(gk), H(old), H(new), S) and rising(S) and len(S) >= gk["T"] and len(string) == 48)
        s.base("committees", (gk["T"], gk["N"]) == (old["T"], old["N"]) and 1 <= S[0] and S[-1] <= old["N"] and len({*old["keys"], *new["keys"]}) == old["N"] + new["N"])
        ek = dict(zip(range(1, 129), old["keys"])) | dict(zip(range(129, 257), new["keys"]))
        s.base("own key", ek[i] == s.ek)
        b = dict(at=41, i=i, gk=gk, S=S, com=new, T=new["T"], new=range(129, 129 + new["N"]), tid=H("task", request), fresh=string, keys={}, key=s.hk)
        if i > 128:
            s.base("place free", (H(new), i - 128) not in s.store)
            b.update(tab=table, M=s.load(gk, table))
        else:
            rec = s.store[H(old), i]
            s.base("own share", i in S and H(rec["gk"]) == H(gk))
            b.update(share=rec["share"], keys=dict(rec["keys"]), key=rec["ck"])
        peers = [j for j in (*S, *b["new"]) if j != i and max(i, j) > 128]
        b.update(nonce=coins(s.net, b["key"], i, string, "nonce", 0, b["tid"]), out={j: s.net.encaps(ek[j], coins(s.net, b["key"], i, string, "capsule", j, b["tid"])) for j in peers})
        s.run = b
        return dict(nonce=b["nonce"], cts={j: x[0] for j, x in b["out"].items()})

    @once(41, "nonces", "cts")
    def m2(s, b, nonces, cts):
        s.base("own nonce", nonces.keys() == set(b["S"]) | set(b["new"]) and nonces[b["i"]] == b["nonce"] and cts.keys() == b["out"].keys())
        b["keys"] |= s.keyed(b, cts, b["tid"])
        b.update(rid=H("rid", b["tid"], b["S"], nonces), at=43 if b["i"] <= 128 else 44)
        return dict(tags=s.tags("joined", b["rid"], b["S"]))

    @once(43, "tags")
    def m3(s, b, tags):
        s.base("joined", s.tagged("joined", b["rid"], tags, set(b["S"]) | set(b["new"])))
        j, bl = b["i"], gauss(BLIND, BLINDS, coins(s.net, b["key"], b["i"], b["fresh"], "blinds", 0, b["tid"], b["rid"]))
        pts = [{0: np.r_[b["share"][n] * lagrange(b["S"], j, 0, p) % p, bl % p]} | {i - 128: s.dealt("point", j, i, p) for i in b["new"][:b["T"] - 1]} for n, p in enumerate(PR[:2])]
        out = dict(tags=s.tags("dealt", b["rid"], b["new"]), points={i: np.array([(through(x, i - 128, p) + s.dealt("pad", j, i, p)) % p for x, p in zip(pts, PR)]) for i in b["new"][b["T"] - 1:]})
        s.run = None
        return out


def challenge(mu, w):
    c, at = np.zeros(8, np.int64), np.argsort(np.frombuffer(flow(64, "challenge", mu, w), np.uint64))[:3]
    c[at] = 1 - 2 * (np.frombuffer(flow(3, "signs", mu, w), np.uint8) & 1).astype(np.int64)
    return c


def message(gk, msg): return H("mu", gk["pk"], (0, msg) if msg is not None else (255, H("report", gk)))      # None names the key file
def join(x): return x[0] + PR[0] * ((x[1] - x[0]) * pow(PR[0], -1, PR[1]) % PR[1])      # a value below Q from its two residues
def noisy(stream, y, m, w): return np.floor(y * (m / Q) + np.random.default_rng(list(stream)).normal(0, w, len(y)) + 0.5).astype(np.int64) % m
def mix(w, ct): return (ct[0] @ w % TWO[:, 0])[:, None], (w @ ct[1] % TWO)[:, None]      # the sum of ciphertexts with small weights
def const(ct, y): return (ct[0] + int(np.rint(y % PV * (Q / PV)))) % TWO, ct[1]
def refused(v): return ~np.isin((32 * (v // P**2) // P - np.arange(32)) % 32, np.arange(5, 26)) * 1
def encode(uk): return np.c_[np.frombuffer(uk, np.uint8) & 15, np.frombuffer(uk, np.uint8) >> 4].ravel().astype(np.int64) * 128
def decode(y): return (lambda d: bytes((d[0::2] + 16 * d[1::2]).tolist()))((y + 64) % 2048 // 128)
def strings(lock, S): return {i: decode(lock[64 * n:64 * n + 64]) for n, i in enumerate(S)}


@functools.lru_cache(256)
def lock_matrix(lines, *label): return np.frombuffer(flow(4 * lines * LOCK, "lock", label), np.uint32).reshape(lines, LOCK).astype(np.int64) % P - 384


def scalar(net, tab, block, k, c):
    """ct_v of attempt k, from the heads and strands of the block."""
    ac = np.r_[1, (turns(c).T @ c)[1:4]]
    rows = [np.concatenate([block["head"][h][:, k:k + 1], block["u"][h][:, 8 * k:8 * k + 8], net.gamma(tab)[h]], 1) for h in range(2)]
    return mix(np.r_[1, -c, -ac], rows)


def locked(net, tab, block, k, c, v):
    """The ciphertexts that R3 reads: ct_v, and the products of ct_delta and ct_b by the lock secrets. Anyone can form them."""
    def make():
        ct = scalar(net, tab, block, k, c)
        hot = mix(refused(v), [block["hot"][h][:, 32 * k:32 * k + 32] for h in range(2)])
        out = [net.switch(tab, j, const(ct, -v)) for j in range(3)] + [net.switch(tab, 3, hot)]
        return out, H("lock-ciphertexts", H(ct), [x[1] for x in out])
    return net.once(make, "locked", block["id"], k, c.tobytes(), v)


class Signer(Party):
    """One process of a signer, by section 12 of specs/graupel.md. It sends w unrounded, and the challenge is a hash with no offset and no filter."""

    def __init__(s, net, name, rec, corrupt=False):
        super().__init__(net, name, corrupt)
        s.rec, s.at, s.open = rec, 1, None

    def base(s, name, holds, ends=True):
        if not (holds or s.corrupt):
            s.at, s.open = (0, None) if ends else (s.at, s.open)
            raise Refused(name)
    def draw(s, size, *label): return flow(size, "draw", s.rec["ck"] if s.net.uses("coin key in draws") else b"", s.rec["i"], s.string, label)
    def pad(s, m, n, *label): return sum((1 if s.rec["i"] < j else -1) * uniform(m, n, "pad", s.rec["keys"][j], label) for j in s.S if j != s.rec["i"])
    def share(s, ct): return ((ct[1] * s.rec["share"][:, None] % TWO[..., None]).sum(2) % TWO * s.weight + ct[0] * (s.rec["i"] == s.S[0])) % TWO

    def due(s, name, on=None):
        if name in ("r2", "r3", "abandon"):
            return s.open is not None and (name == "abandon" or s.open["at"] == int(name[1]) and (on == s.open["on"] or not s.net.named))
        return s.at == 1 + ("p1", "p2", "p3", "end", "r1").index(name) and s.open is None

    @step("task", "string")
    def p1(s, task, string):
        s.base("order", s.due("p1"), False)
        s.base("C1", task[0] == H(s.rec["gk"]) and 1 <= task[1] <= 8 and rising(task[2]) and len(task[2]) >= s.rec["gk"]["T"] and s.rec["i"] in task[2] and len(string) == 48)
        s.blocks, s.S, s.tid, s.string, s.at = task[1], task[2], H(task), string, 2
        s.weight = np.array([[lagrange(s.S, s.rec["i"], 0, p)] for p in PR[:2]])
        s.op = s.draw(48, "coin", 0, s.tid)
        return H("commit-coin", s.tid, s.rec["i"], s.op)

    @step("cms")
    def p2(s, cms):
        s.base("order", s.due("p2"), False)
        s.base("C2", cms.keys() == set(s.S) and cms[s.rec["i"]] == H("commit-coin", s.tid, s.rec["i"], s.op))
        s.cms, s.at = cms, 3
        return s.op

    @step("ops")
    def p3(s, ops):
        s.base("order", s.due("p3"), False)
        s.base("C3", ops.keys() == set(s.S) and ops[s.rec["i"]] == s.op and all(H("commit-coin", s.tid, j, ops[j]) == s.cms[j] for j in s.S))
        s.block, s.bid = batch(s.net, s.rec["table"], s.tid, s.S, s.blocks, s.cms, ops)
        i, s.at, A, (_, w1, w2) = s.rec["i"], 4, matrix(s.rec["gk"]["pk"][0])[:, :16], s.net.widths()
        X = join(np.concatenate([s.share(b["x"]) for b in s.block], 1)).reshape(-1, 32)
        s.y = {j: noisy(s.draw(16, "y", j, s.bid), x[:16], q, w1) for j, x in enumerate(X)}
        s.ow = {j: s.draw(48, "opener", j, s.bid) for j in s.y}
        s.mine = [H("commit-w", s.bid, j, i, s.ow[j]) for j in s.y]
        w = [A @ y % q + noisy(s.draw(16, "y-prime", j, s.bid), X[j, 16:], q, w2) + s.pad(q, 16, "w", s.bid, j) for j, y in s.y.items()]
        return dict(bid=s.bid, cms=s.mine, bodies=np.array([(x + uniform(q, 16, "hide", s.bid, j, i, s.ow[j])) % q for j, x in enumerate(w)]))

    @step("cms", "sums")
    def end(s, cms, sums):
        s.base("order", s.due("end"), False)
        s.base("C6", cms.keys() == set(s.S) and cms[s.rec["i"]] == s.mine and len(sums) == len(s.mine))
        s.cw, s.sums, s.view0, s.used, s.at = cms, sums, H("view-bodies", s.bid, cms, sums), set(), 5
        return True

    @step("bid", "J", "msg", "verdict")
    def r1(s, bid, J, msg, verdict):
        s.base("order", s.due("r1"), False)
        s.base("C7", verdict, False)
        s.base("C8", bid == s.bid and J and rising(J) and all(j in s.y and j not in s.used for j in J), False)
        s.used |= set(J)
        mu, i = message(s.rec["gk"], msg), s.rec["i"]
        view = H("opening-view", s.view0, J, mu)
        s.open, gate = dict(at=2, on=view, J=J, mu=mu), lambda l, to: flow(32, "view-key", s.rec["keys"][l], view, to)
        key = functools.reduce(xor, (gate(l, i) for l in s.S if l != i))
        return dict(ops=[xor(s.ow[j], flow(48, "view-mask", view, i, key, j)) for j in J], gate={l: gate(l, l) for l in s.S if l != i})

    @step("on", "ops")
    def r2(s, on, ops):
        s.base("order", s.due("r2", on), False)
        o, i = s.open, s.rec["i"]
        s.base("C9", ops.keys() == set(s.S) and ops[i] == [s.ow[j] for j in o["J"]] and all(len(ops[l]) == len(o["J"]) and all(H("commit-w", s.bid, j, l, x) == s.cw[l][j] for j, x in zip(o["J"], ops[l])) for l in s.S))
        o.update(at=3, view=H("view-openers", o["on"], ops), c=[challenge(o["mu"], w) for w in opened(s.bid, s.sums, o["J"], ops)])
        out = []
        for j, c in zip(o["J"], o["c"]):
            ct = scalar(s.net, s.rec["table"], s.block[j // 7], j % 7, c)
            out.append((noisy(s.draw(16, "v", j, o["view"], H(ct)), join(s.share(ct)), 256 * PV, 2.0) + s.pad(256 * PV, 1, "v", o["view"], j, H(ct)))[0] % (256 * PV))
        return np.array(out)

    @step()
    def abandon(s):
        s.base("order", s.due("abandon"), False)
        [s.y.pop(j) for j in s.open["J"]]
        s.open = None
        return True

    @step("on", "v")
    def r3(s, on, v):
        s.base("order", s.due("r3", on), False)
        o, i, tab, out = s.open, s.rec["i"], s.rec["table"], []
        s.base("C10", len(v) == len(o["J"]) and all(0 <= x < PV for x in v))
        view, M, lines = H("view-values", o["view"], v), s.net.halves(tab["seed"], Q0), 64 * len(s.S)
        rows = [[(M[r, p] @ s.rec["share"][n] % p * s.weight[n, 0] + tab["ct0"][r][n] * (i == s.S[0])) % p for n, p in enumerate(PR[:2])] for r in S1]
        for j, small, x in zip(o["J"], o["c"], v):
            cts, src = locked(s.net, tab, s.block[j // 7], j % 7, small, int(x))
            uk, own, c = s.draw(32, "unlock", j, view, src), np.zeros(lines, np.int64), np.zeros(16, np.int64)
            own[64 * s.S.index(i):64 * s.S.index(i) + 64], c[EVEN] = encode(uk), small
            B = [lock_matrix(lines, s.bid, j, small.tobytes(), n, int(x) // P**(2 - n) % P if n < 3 else None) for n in range(4)]
            f = sum(s.share(ct) @ b.T % TWO * w % TWO for ct, b, w in zip(cts, B, (1, P, P**2, 1))) % TWO
            lock = (noisy(s.draw(16, "lock", j, view, src), join(f), 2048, 4.25) + own + s.pad(2048, lines, "lock", view, j, src)) % 2048
            X, name = np.concatenate([join(np.array(r) @ turns(c).T % TWO)[EVEN] for r in rows]), H(small, tab["seed"])
            out.append((lock, (256 * s.y.pop(j) + noisy(s.draw(16, "z", j, view, name), X, WIDE, 2.0) + s.pad(WIDE, 16, "z", view, j, name) + uniform(WIDE, 16, "mask-z", s.bid, j, i, uk)) % WIDE))
        s.open = None
        return out


def batch(net, tab, tid, S, blocks, cms, ops):
    """The blocks on the coin of these openers, and bid."""
    coin = H("coin", tid, S, cms, ops)
    block = [net.block(tab, H("block", coin, b)) for b in range(blocks)]
    return block, H("batch", tid, S, cms, coin, [b["hash"] for b in block])


def opened(bid, sums, J, ops): return [(sums[j] - sum(uniform(q, 16, "hide", bid, j, l, x[n]) for l, x in ops.items())) % q for n, j in enumerate(J)]


class Host(Party):
    """The host of a signer's processes, with its application, store and logs. An entry of a log is a step, its message, the verdict and a checksum, and the count of entries stands apart.
    during(name) stands for what the network and the timer try after each replayed step."""

    def __init__(s, net, name, rec, corrupt=False):
        super().__init__(net, name, corrupt)
        s.rec, s.approved, s.file, s.procs, s.logs, s.late, s.busy, s.during, s.count = rec, set(), False, {}, {}, [], False, None, {}

    def verdict(s, m): return dict(verdict=s.corrupt or (m["msg"] in s.approved if m["msg"] is not None else s.rec["mark"] and not s.file))
    def sum(s, before, name, m, said): return H(before if s.keeps("log chain") else b"", name, m, said if s.keeps("one act") else None)

    def note(s, id, name, m, said):
        """With the write before the step dropped, the inputs of a session reach the disk when the next one starts. So does a verdict that is written apart, and a missing one reads as no."""
        while s.late and (name == "r1" or s.net.prompt):
            s.late.pop(0)()

        def write(said):
            s.logs[id].append([name, m, said, s.sum(s.logs[id][-1][3] if s.logs[id] else b"", name, m, said)])
            s.count[id][0] += 1
        if not (s.keeps("log first") or s.corrupt or name in ("p1", "p2", "p3", "end")):
            return s.late.append(lambda: write(said))
        if said and not (s.keeps("one act") or s.corrupt):
            write(dict(verdict=False))
            return s.late.append(lambda entry=s.logs[id][-1]: entry.__setitem__(2, said))
        write(said)

    @step("id", "name", "m")
    def hand(s, id, name, m):
        s.need(closed_replay=not s.busy)
        if name == "p1" and id not in s.logs:
            s.procs[id], s.logs[id], s.count[id] = Signer(s.net, s.name, s.rec, s.corrupt), [], [0]
        if id not in s.procs or name not in ("p1", "p2", "p3", "end", "r1", "r2", "r3", "abandon"):
            raise Refused("process")
        if not (s.net.hoards or s.corrupt or s.procs[id].due(name, m.get("on"))):
            raise Refused("order")
        said = s.verdict(m) if name == "r1" else {}
        s.note(id, name, m, said)
        return getattr(s.procs[id], name)(**m, **said)

    @step("id")
    def timer(s, id):
        """The host gives a session up."""
        s.need(closed_replay=not s.busy)
        if s.keeps("orders in log") and s.procs[id].due("abandon"):
            s.note(id, "abandon", {}, {})
        return s.procs[id].abandon()

    def crash(s): s.procs, s.late = {}, []
    def image(s): return copy.deepcopy((s.rec, s.logs, s.count))

    def restore(s, image):
        s.crash()
        s.rec, s.count, s.logs = image[0], image[2], {id: None if s.keeps("log not restored") else log for id, log in image[1].items()}

    @step("id", "new")
    def replay(s, id, new):
        if not s.logs.get(id) or new in s.logs:
            raise Refused("no log")
        log, out = s.logs[id], []
        s.need(log_sum=all(s.sum(x[3], *y[:3]) == y[3] for x, y in zip([[b""] * 4] + log, log)), log_count=len(log) == s.count[id][0])
        if s.keeps("first ends"):
            s.procs = {k: p for k, p in s.procs.items() if s.logs[k] is not log}
        p = s.procs[new] = Signer(s.net, s.name, s.rec, s.corrupt)
        s.logs[new], s.count[new], s.busy = *((log, s.count[id]) if s.keeps("one log") else (list(log), list(s.count[id]))), True
        for name, m, said, _ in list(log):
            out.append(getattr(p, name)(**m, **(said if s.keeps("verdicts from log") or not said else s.verdict(m))))
            s.during and s.during(name)
        s.busy = False
        return out
