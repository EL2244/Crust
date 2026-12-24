"""The parties of ot_keygen_toy.py: Table G of proofs/nunatak-ot-keys.md at full size, over ideal channels, an ideal batch and ideal trees of tags. The parties of ot_move_inputs.py build on them."""
from functools import reduce

from _fips204 import *
from _inputs_kit import *
from _ntt_layers import intt, ntt

PL, SLOTS, CUT = 2816, 5642, (2816, 2823, 2832)
apply = lambda A, v: intt(mat(A, ntt(v)))
image = lambda A, x: (apply(A, x[..., :1280].reshape(x.shape[:-1] + (L, 256))) + x[..., 1280:PL].reshape(x.shape[:-1] + (K, 256))) % Q
inv = lambda x: pow(int(x) % Q, Q - 2, Q)
joined = lambda m: (m.reshape((-1, 3) + m.shape[1:]) * np.array([1, 256, 65536]).reshape((1, 3) + (1,) * (m.ndim - 1))).sum(1) % Q
value = lambda coef, x: reduce(lambda acc, c: (acc * x + c) % Q, coef[::-1])
at_zero = lambda pts, ys: sum(y * reduce(lambda a, o: a * o * inv(o - p) % Q, [o for o in pts if o != p], 1) % Q for p, y in zip(pts, ys)) % Q
tossed = lambda rid, use, pieces: flow(64, "coin", rid, use, reduce(xor, pieces))
def weights(coin): return [np.random.default_rng(list(flow(16, coin, w))).integers(0, Q, (7, n)) for w, n in (("share", PL), ("pad", 9))]
def phi(chi, x): return (x[..., :PL] @ chi[0].T + x[..., PL:CUT[1]]) % Q
def phi2(chi, x): return (x[..., CUT[1]:CUT[2]] @ chi[1].T + x[..., CUT[2]:]) % Q
def H(*a): return flow(64, "H", *a)
def times_x(a, k): return np.concatenate([2 * a[..., 9 - k:], a[..., :9 - k]], -1) % Q      # in F_q[X]/(X^9 - 2)
def mul(a, b): return sum(times_x(a, k) * b[..., k:k + 1] % Q for k in range(9)) % Q
def elements(x): return np.concatenate([x[..., :PL], 0 * x[..., :1], x[..., CUT[1]:CUT[2]]], -1).reshape(x.shape[:-1] + (314, 9))
def packed(m): return sum(times_x(elements(m)[:, :, k].T, k) for k in range(9)) % Q


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.chan, n.calls, n.batch, n.top, n.below = {}, {}, {}, 256, 9

    def keeps(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def enter(n, rid, idx, count, values):
        """The ideal batch. It runs when all dealers have entered, and opens the bit [v < 9] of each slot and g. A dealer whose values break a relation of the program makes it fail."""
        b = n.batch.setdefault(rid, dict(vals={}, ok=False, spoiled=False))
        b["vals"].setdefault(idx, wire(values))
        if len(b["vals"]) < count or "g" in b:
            return
        vals = [b["vals"][i] for i in range(count)]
        v = reduce(np.bitwise_xor, [x["v"] for x in vals])
        kept = np.nonzero(v < n.below)[0][:PL]
        again = [x["v"][kept] ^ x["flip"] for x in vals]
        b.update(v=v[kept], bit=v < n.below, g=sum(x["S"] for x in vals) + 15 - reduce(np.bitwise_xor, again), x=[np.append((x["S"] + x["off"]) % Q, x["mu"]) for x in vals],
                 ok=len(kept) == PL and not (n.keeps("copies") and any(x["flip"] for x in vals)) and not (n.keeps("bits of S") and any(x["off"] for x in vals)))
        b["M"] = {(j, h): n.rng.integers(0, Q, (6, CUT[1])) for j in range(count) for h in range(count) if j != h}


class Member(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.records, s.runs, s.waiting, s.lie, s.disk, s.old, s.room = [], {}, {}, {}, None, None, b""

    def copy(s):
        """A second process with the memory of this one, which no rule of Table G stops. It meets its partners in a batch of its own."""
        twin = Member(s.net, s.name, s.corrupt)
        twin.runs, twin.room = wire(s.runs), b"copy"
        return twin

    def form(s, rule):
        """For rules on how all parties form a value. A corrupt party forms it as the honest ones do."""
        return s.net.keeps(rule)

    def run(s, rid, after, now):
        r = s.runs.get(rid)
        if r is None or r["dead"] or after and after not in r["done"]:
            raise Refused("order")
        if now in r["done"] and not s.corrupt and not (now == "show" and not s.keeps("show once") or now == "image" and not s.keeps("one image") or now == "check" and not s.keeps("one try")):
            raise Refused({"show": "show once", "image": "one image", "check": "one try"}.get(now, "twice"))
        return r

    def test(s, r, **tests):
        try:
            s.need(**tests)
        except Refused:
            r["dead"] = s.keeps("failure ends")
            raise

    def send(s, r, to, label, msg): s.net.chan.setdefault((r["rid"], s.name, to, label), wire(msg))
    def heard(s, r, frm, label):
        if (r["rid"], frm, s.name, label) not in s.net.chan:
            raise Refused("not held")
        return wire(s.net.chan[r["rid"], frm, s.name, label])
    def seal(s, r, use, who, piece, salt): return H("com", r["rid"], use, who if s.form("owner named") else 0, salt, piece)
    def opens(s, r, use, opened): return all(r["coms"].get(i, (0, 0))[use] == s.seal(r, use, i, *opened[i]) for i in r["rest"])

    @step("parties", "T", "profile", "dealers")
    def start(s, parties, T, profile, dealers):
        if list(parties).count(s.name) != 1 or not 2 <= T <= min(len(parties), 40) or not set(dealers) <= set(parties) or sorted(dealers, key=parties.index) != list(dealers):
            raise Refused("start")
        s.need(T_dealers=len(dealers) == T, distinct_dealers=len(set(dealers)) == len(dealers))
        v = s.fresh(64)
        s.waiting[v] = (tuple(parties), T, profile, tuple(dealers))
        return v

    @step("values", "points?", "degree?", "width?")
    def join(s, values, points=None, degree=None, width=None):
        if values.get(s.name) not in s.waiting:
            raise Refused("not held")
        parties, T, profile, dealers = s.waiting.pop(values[s.name])
        rng, rid = s.net.rng, flow(64, "run", parties, T, profile, dealers, [values[i] for i in parties])
        draw = lambda m: rng.integers(0, np.minimum(s.net.top, np.tile([256, 256, 127], m)))
        s.old = s.old if s.old is not None and not s.keeps("fresh keys") else draw(9)
        s.runs[rid] = dict(rid=rid, parties=parties, T=T, profile=profile, dealers=tuple(dealers), rest=[i for i in parties if i != s.name], dead=False, done={"join"}, d=s.old, d2=joined(draw(6)),
                           point=dict(points) if points and not s.form("points formed") else {p: i + 1 for i, p in enumerate(parties)},
                           degree=degree if degree is not None and not s.form("sizes formed") else T - 1, width=width if width is not None and not s.form("sizes formed") else 20,
                           roles=[i for i, p in enumerate(dealers) if p == s.name], coms={}, pts={}, keys={}, F={}, seed=s.fresh())
        for i in s.runs[rid]["rest"]:
            s.send(s.runs[rid], i, "frame", b"")
        return rid

    @step("rid", "guess?")
    def trees(s, rid, guess=None):
        """It enters the use of its lasting key. The ideal trees let a cheater test a digit here, and a miss ends the run."""
        r = s.run(rid, "join", "trees")
        s.need(dealers_heard=all((rid, p, s.name, "frame") in s.net.chan for p in r["dealers"] if p != s.name))
        r["dead"] = guess is not None and int(r["d"][0]) != guess
        r["done"].add("trees")
        return not r["dead"]

    @step("rid", "frm", "sets")
    def probe(s, rid, frm, sets):
        """The test of the ideal trees: one set for each digit in turn, once for a partner, before its keys."""
        r, hits = s.run(rid, "trees", None), []
        if frm in r.setdefault("probed", set()) or frm in r["keys"]:
            raise Refused("twice")
        r["probed"].add(frm)
        for d, I in zip(r["d"], sets):
            hits.append(int(d) in I)
            if not hits[-1]:
                r.setdefault("missed", set()).add(frm)
            if not hits[-1] and s.keeps("failure ends"):
                r["dead"] = True
                break
        return hits

    @step("rid")
    def batch(s, rid):
        r = s.run(rid, "join", "batch")
        rng = np.random.default_rng(list(flow(16, r["seed"], "batch")))      # draws of this run
        r["vals"] = {i: dict(v=rng.integers(0, 16, SLOTS) ^ s.lie.get("slots", 0), S=rng.integers(0, 2 ** r["width"], PL), mu=rng.integers(0, Q, 7) * s.form("mask"), flip=s.lie.get("flip", 0), off=s.lie.get("off", 0)) for i in r["roles"]}
        for i, x in r["vals"].items():
            s.net.enter(rid + s.room, i, len(r["dealers"]), x)
        r["done"].add("batch")
        return True

    @step("rid", "g?")
    def deal(s, rid, g=None):
        r, b = s.run(rid, "batch", "deal"), s.net.batch[rid]
        if "g" not in b or not b["ok"]:
            raise Refused("batch")
        s.need(own_pass=not b["spoiled"])
        r["g"], r["f"] = b["g"] if g is None or s.form("g from memory") else g, {}
        r["tags"] = {(i, h): wire(m) for (i, h), m in b["M"].items() if i in r["roles"]}      # what the pass gives
        r["held"] = {(j, h): (m - r["d2"][:, None] * b["x"][j]) % Q for (j, h), m in b["M"].items() if h in r["roles"]}
        for i in r["roles"]:
            top = b["x"][i].copy()
            top[:PL] = (top[:PL] + (11 - r["g"]) * (i == 0) + s.lie.get("constant", 0)) % Q
            r["f"][i] = [top] + [s.net.rng.integers(0, Q, CUT[1]) for _ in range(r["degree"])]
            for p in r["parties"]:
                y = (value(r["f"][i], r["point"][p]) + s.lie.get(("point", p), 0)) % Q
                if p == s.name:
                    r["pts"][i] = y
                elif p not in s.lie.get("hold points", ()):
                    s.send(r, p, ("points", i), y)
        r["done"].add("deal")
        return True

    @step("rid")
    def commit(s, rid):
        r = s.run(rid, "trees", "commit")
        r["piece"] = [(s.fresh(), s.fresh()) for _ in "ab"]
        r["done"].add("commit")
        return tuple(s.seal(r, u, s.name, *r["piece"][u]) for u in (0, 1))

    @step("rid")
    def tag(s, rid):
        r, rng = s.run(rid, "join", "tag"), s.net.rng
        for i, p in enumerate(r["dealers"]):
            if i not in r["pts"] and (s.keeps("all dealers") or (rid, p, s.name, ("points", i)) in s.net.chan):
                r["pts"][i] = s.heard(r, p, ("points", i))
        if not r["pts"]:
            raise Refused("not held")
        r["x"] = np.concatenate([sum(r["pts"].values()) % Q, rng.integers(0, Q, 9), rng.integers(0, Q, 7) * s.form("pad mask")])
        r["M"] = {}
        for h in r["rest"]:
            if h not in s.lie.get("hold calls", ()):
                s.enter(r, h, s.lie.get(("column", h), 0))
        r["done"].add("tag")
        s.disk = wire(r)      # read only if the rule on memory is dropped
        return True

    def enter(s, r, h, error):
        r["M"][h] = s.net.rng.integers(0, Q, (27, CUT[2] + 7))
        s.net.calls.setdefault((r["rid"], s.name, h), (wire((np.tile(r["x"], (27, 1)) + error) % Q), wire(r["M"][h])))

    def keys(s, r):
        for i in r["rest"]:
            if i not in r["keys"]:
                s.need(trees_passed=i not in r.get("missed", ()))
                if (r["rid"], i, s.name) not in s.net.calls:
                    raise Refused("keys before coin")
                x, m = s.net.calls[r["rid"], i, s.name]
                r["keys"][i] = (m - r["d"][:, None] * x) % Q

    def hold(s, r, coms):
        for i, c in (coms or {}).items():
            if i not in r["coms"] or not s.keeps("commitments once"):
                r["coms"][i] = tuple(c)

    @step("rid", "coms")
    def first(s, rid, coms):
        r = s.run(rid, "commit", "first")
        for i, p in enumerate(r["dealers"]):      # points that came after step 4, which only a party with no rule on all dealers can lack
            if "tag" in r["done"] and i not in r["pts"] and (rid, p, s.name, ("points", i)) in s.net.chan:
                r["pts"][i] = s.heard(r, p, ("points", i))
        s.need(all_commitments=set(coms) >= set(r["rest"]), points_before_coin="tag" in r["done"] and len(r["pts"]) == len(r["dealers"]))
        if s.keeps("keys before coin"):
            s.keys(r)
        s.hold(r, coms)
        r["done"].add("first")
        return r["piece"][0]

    @step("rid", "opened", "coin?", "coms?")
    def show(s, rid, opened, coin=None, coms=None):
        r = s.run(rid, "first", "show")
        if "tag" not in r["done"] or not set(opened) >= set(r["rest"]):
            raise Refused("order")
        s.hold(r, coms)
        s.test(r, piece_opens=lambda: s.opens(r, 0, opened))
        r["opened"] = {**opened, s.name: r["piece"][0]} if s.keeps("own piece") else {s.name: r["piece"][0], **opened}
        chi = r["chi"] = weights(coin if coin is not None and not s.form("coin formed") else tossed(rid, 0, [r["opened"][i][0] for i in r["parties"]]))
        again, out = r.setdefault("shown", []), {}
        again.append(1)
        for i in r["roles"]:
            out[i] = r["F"][i] = np.array([phi(chi, c) for c in r["f"][i]])
            for h, p in enumerate(r["dealers"]):
                if p != s.name:
                    s.send(r, p, ("constant", i, h, len(again)), H("constant", rid, i, h, phi(chi, r["tags"][i, h])))
        for h in r["M"]:
            s.send(r, h, ("tags", len(again)), dict(theta=phi2(chi, r["x"]), share=phi(chi, r["M"][h]), pad=phi2(chi, r["M"][h]), own=phi(chi, r["x"])))
        r["done"].add("show")
        return out

    def fits(s, sent, keys, d, theta):
        gap = (sent - keys - d[:, None] * theta) % Q
        return not (gap if s.form("each tree") else joined(gap)).any()

    @step("rid", "F", "turn?")
    def check(s, rid, F, turn=1):
        r = s.run(rid, "show", "check")
        s.need(one_try="tried" not in r)
        chi, turn = r["chi"], 1 if s.keeps("one try") else turn
        s.keys(r)
        F = {**F, **r["F"]} if s.keeps("own F") else {**r["F"], **F}
        if not s.corrupt and set(F) != set(range(len(r["dealers"]))):
            raise Refused("form")
        s.need(degree=all(len(f) == r["degree"] + 1 for f in F.values()))
        got = {i: s.heard(r, i, ("tags", turn)) for i in r["rest"]}
        total = lambda i: sum(value(list(f), r["point"][i]) for f in F.values()) % Q if s.form("value formed") else got[i]["own"]
        shift = lambda j: (11 - r["g"]) % Q @ chi[0].T % Q * (j == 0)
        mine = [(j, h) for h in r["roles"] for j, p in enumerate(r["dealers"]) if p != s.name]
        want = lambda j, h: H("constant", rid, j, h, (phi(chi, r["held"][j, h]) + r["d2"][:, None] * ((F[j][0] - shift(j)) % Q)) % Q)
        hashes = {(j, h): s.heard(r, r["dealers"][j], ("constant", j, h, 1)) for j, h in mine if s.keeps("tag on constant")}
        r["tried"] = True
        s.test(r, F_at_own_point=lambda: all(j in r["pts"] and (value(list(F[j]), r["point"][s.name]) == phi(chi, r["pts"][j])).all() for j in F),
               tags_of_share=lambda: all(s.fits(got[i]["share"], phi(chi, r["keys"][i]), r["d"], total(i)) for i in r["rest"]),
               tags_of_pad=lambda: all(s.fits(got[i]["pad"], phi2(chi, r["keys"][i]), r["d"], got[i]["theta"]) for i in r["rest"]),
               tag_on_constant=lambda: all(hashes[j, h] == want(j, h) for j, h in mine))
        r["echo"] = H("echo", rid, {**r["coms"], s.name: tuple(s.seal(r, u, s.name, *r["piece"][u]) for u in (0, 1))}, r["opened"], F if s.form("F in the echo") else 0)
        for i in r["rest"]:
            s.send(r, i, "echo", r["echo"])
        r["done"].add("check")
        return True

    def echoes(s, r):
        came = [i for i in r["rest"] if (r["rid"], i, s.name, "echo") in s.net.chan]
        s.need(all_echoes=came == r["rest"])
        s.test(r, echoes_equal=lambda: all(s.heard(r, i, "echo") == r["echo"] for i in came))

    @step("rid")
    def second(s, rid):
        r = s.run(rid, "check", "second")
        if s.keeps("echoes before piece"):
            s.echoes(r)
        r["done"].add("second")
        return r["piece"][1]

    @step("rid", "opened", "rho?", "coms?")
    def image(s, rid, opened, rho=None, coms=None):
        r = s.run(rid, "second", "image")
        if not set(opened) >= set(r["rest"]):
            raise Refused("order")
        if not s.keeps("echoes before piece"):
            s.echoes(r)
        s.hold(r, coms)
        s.test(r, piece_opens=lambda: s.opens(r, 1, opened))
        opened = {**opened, s.name: r["piece"][1]} if s.keeps("own piece") else {s.name: r["piece"][1], **opened}
        r["rho"] = rho if rho is not None and not s.form("rho formed") else tossed(rid, 1, [opened[i][0] for i in r["parties"]])[:32]
        A = r["A"] = expand_a(r["rho"])
        r["image"], r["turns"] = image(A, r["x"]), r.get("turns", 0) + 1
        for h in r["rest"]:
            s.send(r, h, ("image", r["turns"]), H("image", rid, r["rho"] if s.form("hash names rho") else 0, s.name, h, image(A, joined(r["M"][h]))))
        r["done"].add("image")
        return r["image"]

    @step("rid", "images")
    def store(s, rid, images):
        r = s.run(rid, "image", "store")
        if not set(images) >= set(r["rest"]):
            raise Refused("order")
        s.need(form_of_images=set(images) <= set(r["parties"]) and all(x.shape == (K, 256) and 0 <= x.min() and x.max() < Q for x in images.values()))
        images = {**images, s.name: r["image"]} if s.keeps("own image") else {s.name: r["image"], **images}
        delta, keys = joined(r["d"]), {i: joined(k) for i, k in r["keys"].items()}
        label = lambda i: ("image", 2 if (rid, i, s.name, ("image", 2)) in s.net.chan else 1)
        came = [i for i in r["rest"] if (rid, i, s.name, label(i)) in s.net.chan]
        s.need(all_hashes=came == r["rest"])
        s.test(r, tags_of_image=lambda: all(s.heard(r, i, label(i)) == H("image", rid, r["rho"] if s.form("hash names rho") else 0, i, s.name, (image(r["A"], keys[i]) + delta[:, None, None] * images[i]) % Q) for i in came))
        head = r["parties"][:r["T"]]
        t = at_zero([r["point"][i] for i in head], [images[i] for i in head])
        pk = pk_encode(r["rho"], power2round(t)[0])
        s.need(one_record=all(x["pk"] != pk for x in s.records))
        s.records.append(dict(pk=pk, rho=r["rho"], t=t, share=r["x"][:PL], x=elements(r["x"]), delta=delta, digits=r["d"], macs={h: packed(joined(m)) for h, m in r["M"].items()},
                              keys={i: packed(k) for i, k in keys.items()}, kid=flow(64, "kid", pk, images, r["parties"], r["T"], r["profile"], r["echo"]), origin=rid))
        del s.runs[rid]
        return s.records[-1]["kid"]

    @step("record")
    def take(s, record):
        """A dealt or imported record, from a dealer that the caller has named."""
        s.need(one_record=all(x["pk"] != record["pk"] for x in s.records))
        s.records.append(dict(record))
        return True

    def restart(s):
        s.runs, s.waiting = ({} if s.keeps("memory only") or not s.disk else {s.disk["rid"]: wire(s.disk)}), {}


def sign(rng, rho, t, s, msg):
    """FIPS 204's loop on uniform nonces."""
    A, pk = expand_a(rho), pk_encode(rho, power2round(t)[0])
    s1, s2, t0, mu = ntt(s[:1280].reshape(L, 256)), ntt(s[1280:].reshape(K, 256)), ntt(power2round(t)[1]), message_rep(pk, msg)
    for _ in range(60):
        y = rng.integers(1 - G1, G1 + 1, (L, 256))
        w = apply(A, y)
        ct = challenge(mu, high_bits(w))
        c = ntt(sample_in_ball(ct))
        z, r, e = centre(y + intt(c * s1 % Q)), (w - intt(c * s2 % Q)) % Q, intt(c * t0 % Q)
        h = high_bits(r + e) != high_bits(r)
        if abs(z).max() < G1 - BETA and abs(centre(r - high_bits(r) * 2 * G2)).max() < G2 - BETA and (high_bits(r) == high_bits(w)).all() and h.sum() <= OMEGA:
            return sig_encode(ct, z, h)


def verifies(pk, sig, msg):
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
    try:
        return sig is not None and MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg) is None
    except InvalidSignature:
        return False
