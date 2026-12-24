"""The signer of moulin_seeds_inputs.py: batches of kind 4 (three rounds) and of kind 9 (a committed seed in four rounds), on the signer of moulin_late_inputs.py."""
from _moulin_late_lead import *
from _moulin_late import EXT

SIZE = {4: 64, 9: 48}
fold = lambda xs: functools.reduce(xor, xs, bytes(32))
packed = lambda w: w[0::2] + (w[1::2] << 21)


def select(ad):
    j, fine, coarse = next(x for x in range(120) if ad[x] and not ad[(x + 1) % 120]), [], []
    while j % 8 != 7 and ad[j]:
        fine.append(j); j = (j - 1) % 120
    while len(coarse) < 7 and all(ad[j - k] for k in range(8)):
        coarse.append(j // 8); j = (j - 8) % 120
    while len(fine) < 7 and ad[j]:
        fine.append(j); j = (j - 1) % 120
    return fine, coarse


def vanish(roots):
    c = [1]
    for x in roots:
        c = [(lo - x * hi) % P for lo, hi in zip([0] + c, c + [0])]
    return np.array(c + [0] * (8 - len(c)), np.int64)


def guards(S, i):
    """The parties that i guards."""
    n, p = len(S), S.index(i)
    return [S[(p + k) % n] for k in range(1, (n - 1) // 2 + 1)] + ([S[p + n // 2]] if n % 2 == 0 and p < n // 2 else [])


def mask(kind, sid, i, a, ws):
    """The commitment or fingerprint of a seed, and its stream."""
    if kind == 4:
        g = flow(64 + 3072, "mask", sid, i, a, ws)
        return g[:64], np.frombuffer(g[64:], "<u2").astype(np.int64) % 2**14
    g = flow(64 + 6144, "hide-w", sid, a, i, ws)
    return g[:64], (np.frombuffer(g[64:], np.uint64) % np.uint64(P)).astype(np.int64)


def unmask(kind, dw, streams): return packed((dw - sum(streams)) % 2**14) if kind == 4 else (dw + sum(streams)) % P
def hide(sid, i, a, dg, ks): return words(Q, 1280, "hide", sid, i, a, dg, ks)


class Rows(Engine):
    """The rows of a batch of this kind. Kind 9 has no digit rows, and kind 4 has lock rows in place of digit, cell and cover rows."""

    def __init__(e, g, K, S, na, kind):
        super().__init__(g, K, S, na)
        e.kind, n = kind, 2 * len(S) + 2
        for a in range(na if kind != 2 else 0):
            mine = [e.part[j]["attempts"][a] for j in S]
            if kind == 4:
                at = lambda k: mul(EXT[:n], sum(A[k] for A in mine) % P, P).sum(1) % P
                cel = K.cell(e.true[a]["r"])
                carried = np.array([np.c_[at("phi"), at("D"), np.tile([pow(b, k, P) for k in range(1, 8)], (n, 1))] for b in (cel, cel // 8)], np.int64)
                key = g.integers(0, P, (2, n, 3))
                for k, v in (("Dl", key), ("Ml", mul(carried[..., None], key[:, :, None], P))):
                    parts = [g.integers(0, P, v.shape) for _ in S[1:]]
                    for A, y in zip(mine, [(v - sum(parts)) % P] + parts):
                        A[k] = y
            for A in mine:
                for k in ("mw", "Dw", "Mw") + (("cells", "Dc", "Mcells", "Dr", "Mr") if kind == 4 else ()):
                    del A[k]

    def bit(e, a, x):
        if e.kind != 4:
            return super().bit(a, x)
        (fine, coarse), cel = select(e.K.admitted(e.scalar(a, x), ROW)), e.K.cell(e.true[a]["r"])
        return cel in fine or cel // 8 in coarse


class Seeded(Signer):
    def ring(s, B, x, m, *label, rule="pads"):
        x = np.array(x)
        for l in set(B["S"]) - {s.j} if s.forms(rule) else ():
            x = x + (1 if l > s.j else -1) * words(m, x.size, s.pairs[B["file"], l], min(l, s.j), max(l, s.j), label).reshape(x.shape)
        return x % m

    def mask(s, B, i, a, ws): return mask(B["kind"], B["sid"], i if B["kind"] == 4 or s.forms("index in the stream") else 0, a, ws)
    def tags(s, B, name, x): return {l: flow(32, s.pairs[B["file"], l], "echo", name, s.j, l, B["dg"], x) for l in B["S"] if l != s.j}

    def echoed(s, B, name, xs, tags):
        s.holds(set(xs) == set(B["S"]) and set(tags) == set(B["S"]) - {s.j})
        s.need(echo=all(t == flow(32, s.pairs[B["file"], l], "echo", name, l, s.j, B["dg"], xs[l]) for l, t in tags.items()))

    @step("kind", "file", "S", "na", "nonces")
    def start(s, kind, file, S, na, nonces):
        s.holds(kind in (2, 4, 9) and file in s.keys and nonces.get(s.j) == s.mine)
        s.newest, s.mine = dict(kind=kind, sid=H("sid", kind, file, S, na, nonces), file=file, K=file, S=S, place=s.place, key=s.fresh(), at=0, kept={}, listed=set(), noticed=[], words=0), None
        s.batches[s.newest["sid"]] = s.newest
        return True

    # The steps of kind 2 serve no other kind.
    @step("s1", "attempts")
    def load(s, **m): s.holds(s.newest and s.newest["kind"] == 2); return Signer.load.__wrapped__(s, **m)

    @step("dw")
    def loaded(s, **m): s.holds(s.newest and s.newest["kind"] == 2); return Signer.loaded.__wrapped__(s, **m)

    @step("rid", "W")
    def two(s, rid, W):
        if rid in s.R and s.R[rid]["B"]["kind"] != 2 and s.keeps("read by the kind"):
            del s.R[rid]
            raise Refused("read by the kind")
        return Signer.two.__wrapped__(s, rid, W)

    @step("rid", "v")
    def three(s, rid, v):
        if rid in s.R and s.R[rid]["B"]["kind"] != 2:
            del s.R[rid]
        return Signer.three.__wrapped__(s, rid, v)

    # Loading. The check of the key rows is ideal, and its two echoes are real.
    @step("s1", "attempts")
    def fix(s, s1, attempts):
        B = s.newest
        s.holds(B and B["at"] == 0 and B["kind"] != 2)
        B |= dict(at=1, s1=s1, A=attempts, dg=B["sid"])
        K, four, out = s.keys[B["K"]], B["kind"] == 4, []
        for a, A in attempts.items():
            A["y"], w = K.lift(A.pop("x"), gen(B["key"], "dither", a), ROW)
            A["ws"] = flow(SIZE[B["kind"]], B["key"], "seed", a if four or s.forms("a seed for each attempt") else 0, B["dg"])
            A["ks"], A["mw"] = words(P, 6, B["key"], "lock-seed", a, B["dg"]).reshape(2, 3), 0
            A["own"], stream = s.mask(B, s.j, a, A["ws"])
            out.append(K.unpack(w) + stream if four else w - stream)
            s.net.truth[B["sid"], s.j, a], s.net.truth["w", B["sid"], s.j, a] = A["y"], w
        B["own"] = [A["own"] for A in attempts.values()]
        return list(s.ring(B, out, 2**14 if four else P, "load", B["dg"])), B["own"] if four else None

    def commitments(s, B, lists):
        s.holds(isinstance(lists, dict) and set(lists) == set(B["S"]) and all(len(x) == len(B["A"]) and all(isinstance(c, bytes) and len(c) == 64 for c in x) for x in lists.values()))
        if B["kind"] == 4:
            s.holds(lists[s.j] == B["own"])
        else:
            s.need(own_fingerprints=lists[s.j] == B["own"])
        for t, A in enumerate(B["A"].values()):
            A["com"] = {l: x[t] for l, x in lists.items()}

    @step("dw", "lists")
    def fixed(s, dw, lists):
        B, s.newest = s.newest, None
        four = B and B["kind"] == 4
        s.holds(B and B["at"] == 1 and isinstance(dw, list) and len(dw) == len(B["A"]) and all(vec(x, (1536,), 2**14) if four else vec(x, (768,)) for x in dw) and (four or lists is None))
        four and s.commitments(B, lists)
        for A, x in zip(B["A"].values(), dw):
            A["dw"] = x
        B |= dict(at=1.3, dg=H("view", B["dg"], dw, lists))
        s.newest, x = B, None if four else B["own"]
        return x, s.tags(B, "load-commit", x)

    @step("xs", "tags")
    def listed(s, xs, tags):
        B, s.newest = s.newest, None
        s.holds(B and B["at"] == 1.3)
        B["kind"] == 9 and s.commitments(B, xs)
        s.echoed(B, "load-commit", xs, tags)
        B |= dict(at=1.6, dg=H("view", B["dg"], xs))
        s.newest = B
        return s.tags(B, "load-open", None)

    @step("tags")
    def ready(s, tags):
        B, s.newest = s.newest, None
        s.holds(B and B["at"] == 1.6)
        s.echoed(B, "load-open", dict.fromkeys(B["S"]), tags)
        B |= dict(at=2, dg=H("view", B["dg"]), spent=set())
        s.image = copy.deepcopy(B)
        return True

    # Round 1 makes the tests of Signer.one, and then sends this.
    def part(s, B, i, j, dg): return flow(32, s.pairs[B["file"], i + j - s.j], "gate", i, j, dg)

    def send(s, R, n, xs):
        B, dg = R["B"], R["dg"]
        if n > 1 or B["kind"] == 2:
            return super().send(R, n, xs)
        B["paid"] = B.get("paid") or R["paid"]
        if B["kind"] == 4:
            seeds, gk = b"".join(A["ws"] for A in R["A"]), fold(s.part(B, s.j, l, dg) for l in B["S"] if s.j in guards(B["S"], l))
            return xor(seeds, flow(len(seeds), "gate", dg, s.j, gk)) if s.forms("gate") else seeds, {l: s.part(B, l, s.j, dg) for l in guards(B["S"], s.j)}
        slots = np.zeros((len(R["A"]), len(B["S"]), 48), np.int64)
        slots[:, B["S"].index(s.j)] = [list(A["ws"]) for A in R["A"]]
        return s.ring(B, slots, 256, "online", 1, dg, rule="pad of round 1")

    @step("rid", "seeds")
    def picks(s, rid, seeds):
        """The reply to round 1: a list by party for kind 4, and a sum of slots for kind 9. Any failure ends the request."""
        R = s.R.pop(rid, None)
        s.holds(R and R["at"] == 2 and R["B"]["kind"] != 2)
        B, n = R["B"], len(R["A"])
        if B["kind"] == 4:
            s.holds(isinstance(seeds, dict) and set(seeds) == set(B["S"]) and all(isinstance(x, bytes) and len(x) == 64 * n for x in seeds.values()) and (s.corrupt or seeds[s.j] == b"".join(A["ws"] for A in R["A"])))
            ws = [{l: x[64 * t:64 * t + 64] for l, x in seeds.items()} for t in range(n)]
        else:
            s.holds(vec(seeds, (n, len(B["S"]), 48), 256))
            ws = [{l: bytes(x.astype(np.uint8)) for l, x in zip(B["S"], row)} for row in seeds]
        got = [{l: s.mask(B, l, A["a"], x) for l, x in w.items()} for A, w in zip(R["A"], ws)]
        fits = lambda who: all(g[l][0] == A["com"][l] for A, g in zip(R["A"], got) for l in who)
        if B["kind"] == 4:
            s.need(C15=fits(B["S"]))
        else:
            s.need(own_seed=fits([s.j]), other_seeds=fits(set(B["S"]) - {s.j}))
        for A, g in zip(R["A"], got):
            A["x"] = s.keys[B["K"]].chosen(R["mu"], unmask(B["kind"], A["dw"], [x for _, x in g.values()]).tobytes())
        R |= dict(at=3, dg=H("pick", H("view", R["dg"], seeds), [A["x"] and (A["x"]["k"], A["x"]["ct"]) for A in R["A"]]))
        R["A"] = [A for A in R["A"] if A["x"]]
        if not R["A"]:
            return []
        s.R[rid] = R
        v = [np.array([(mul(A["x"]["form"], A["test"][:-1], P).astype(object).sum() + A["test"][-1]) % P], np.int64) for A in R["A"]]
        if B["kind"] == 9:
            return s.send(R, 2, v)
        R["seen"] = not s.forms("test in the act that sends") and s.find(B, R["msg"]) is not None
        return list(s.ring(B, [np.r_[x, s.tested(A) - A["phi"]] for A, x in zip(R["A"], v)], P, "online", 2, R["dg"]))

    def tested(s, A): return (mul(A["x"]["form"][:, None], A["Mtest"][:-1], P).sum(0) + A["Mtest"][-1]) % P

    @step("rid", "v")
    def check(s, rid, v):
        """Round 3 of kind 9: the test row and the cell row."""
        if rid in s.R and s.R[rid]["B"]["kind"] != 9:
            del s.R[rid]
        R, out = s.reply(rid, 3, v, (1,)), []
        K = s.keys[R["B"]["K"]]
        for A, x in zip(R["A"], v):
            A["delta"] = ((s.tested(A) - mul(x[0], A["D"], P)) * s.forms("test row") + (A["Mcells"][K.admitted(int(x[0]), ROW)].sum(0) - A["Dc"]) * s.forms("cell row")) % P
            A["z"] = (A["y"] + K.times(A["x"]["c"], R["B"]["s1"])) % Q
            out.append(A["delta"] - A["phi"])
        R["seen"] = not s.forms("test in the act that sends") and s.find(R["B"], R["msg"]) is not None
        return s.send(R, 3, out)

    @step("rid", "d", "msg?")
    def locks(s, rid, d, msg=None):
        """Round 3 of kind 4, on the replies v' and the masked check."""
        if rid in s.R and s.R[rid]["B"]["kind"] != 4:
            del s.R[rid]
        R = s.reply(rid, 3, d, (4,))
        B, mine = R["B"], {A["a"] for A in R["A"]}
        try:
            if not s.forms("spent before round 1"):
                s.need(not_spent=not B["spent"] & mine)
            note = R["paid"] if s.forms("note kept by the request") else B["paid"]
            if not (note if s.forms("the request's own note") else s.place == 1) and not R["seen"] and s.forms("last round of the form"):
                s.spend(B, msg if msg and not s.forms("kept message") else R["msg"])
        except Refused:
            if s.forms("refusal ends the request"):
                del s.R[rid]
            else:
                R["at"] = 3
            raise
        B["spent"] |= mine
        K, n, p, lock, z = s.keys[B["K"]], len(B["S"]), B["S"].index(s.j), [], []
        for A, x in zip(R["A"], d):
            out = []
            for M, D, roots in zip(A["Ml"], A["Dl"], select(K.admitted(int(x[0]), ROW))):
                f = vanish(roots)
                delta = M[:, 0] - mul(x[0], M[:, 1], P) + mul((mul(EXT[:2 * n + 2], x[1:], P).sum(1) % P)[:, None], D, P)
                delta += fmul(Y[1], (mul(f[1:, None], M[:, 2:], P).sum(1) + mul(f[0], D, P)) % P, P)
                out.append(mul(powers(2 * n, 2 * n + 2, P)[..., None], delta % P, P).sum(1) % P)
                out[-1][2 * p:2 * p + 2] += A["ks"]
            lock.append(out)
            z.append(A["y"] + K.times(A["x"]["c"], B["s1"]) + hide(B["sid"], s.j, A["a"], R["dg"], A["ks"]))
        s.close(rid)
        return list(zip(s.ring(B, lock, P, "online", 3, R["dg"]), s.ring(B, z, Q, "online", 4, R["dg"])))
