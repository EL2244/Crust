"""The key, the ideal block and the signer of block_centred_inputs.py, block_centred_scalars.py and block_centred_late_file.py (proofs/block-sessions.md, Table B)."""
import copy

from _moulin_late import Key as Base, cover, each, ext, framed
from _moulin_pick import BIG as P, CELL, FILTER, H, Net, Party, Q, Refused, STEP, Y, centre, challenge, controls, flow, fmul, functools, gen, mul, np, rd, rising, step, thresholds, words

LINES, SMALL, LENGTH = 477308375200, 3, 512 + 8 * 512                          # 3 signers stand for 40, and 4,608 bytes for 619,840
ROOM = 2                                                                        # the application's bound on files that no live batch names
ROWS = [dict(g1=g, B=B, window=w, th=thresholds(LINES)) for g, B, w in ((4, .041594, (1080660820728, 11192940545858)), (5, .051993, (1348691429588, 10692616742653)),
                                                                         (6, .062391, (1616696263796, 10192341052131)))]


def make(v0, v1, steps=()):
    """A file: two polynomials, and for each of eight steps a row and a vector."""
    return np.r_[v0, v1, np.ravel(steps), np.zeros(LENGTH - 512 - np.size(steps))].astype(np.int8).tobytes()


def made(seed):
    """The file of an honest maker, with short random vectors and no reduced basis."""
    g = np.random.default_rng(seed)
    short = lambda n: np.bincount(g.integers(0, 256, n), g.choice([-1, 1], n), 256)
    return make(np.eye(256)[g.integers(256)], short(1), [[short(3), short(1)] for _ in range(8)])


def weights(x, row):
    """The public factors of v on u and on the stored autocorrelation."""
    return np.r_[x["form"][:256], x["form"][256:] * row["g1"] ** 2 % P]


class Key(Base):
    def __init__(K, seed, low):
        super().__init__(seed)
        K.low = low

    def nonce(K, g, r):
        x = np.rint(g.normal(0, LINES ** .5, 2816)).astype(np.int64)
        u = sum(m.T @ y for m, y in zip(K.rot, (K.scales(r) * x).reshape(11, 256)))
        return x % P, np.r_[u, K.gamma] % P

    def challenge(K, mu, p): return challenge(mu, p)

    def centring(K, file, row):
        """A stand-in for Centre, in the shape of nearest plane: each step rounds one inner product and moves the target. It reads the file, row 0 of w and the first entry of A, as Theorem A' admits."""
        u, t = np.zeros(256, np.int64), row
        for g, b in np.frombuffer(file[512:], np.int8).astype(np.int64).reshape(-1, 2, 256)[::-1]:
            k = min(max((int(g @ centre(t, 1024)) + 256) // 512, -1), 1)
            if k:
                u = u + k * b
                t = (row + rd(K.column[:256] @ u % Q)) % 2**14
        return u

    def ranking(K, W, file):
        w = K.unpack(W)
        return np.argsort(K.offsets(file[:512])[0].scores((w + rd(K.column @ K.centring(file, w[:256]) % Q)) % 2**14), kind="stable").tolist()

    @functools.lru_cache(256)
    def chosen(K, mu, W, file, head=None, u=None, k=None, test="before", columns=None, bound=FILTER):
        """Pick. With no file it is the plain one. head, u, k, the columns of another key and another bound in the filter on challenges are values that no rule admits."""
        w = K.unpack(np.frombuffer(W, np.int64))
        file = file and (file + bytes(512))[:max(512, len(file) // 512 * 512)]
        u = np.frombuffer(u, np.int64) if u else K.centring(file, w[:256]) if file else np.zeros(256, np.int64)
        table, vector = (columns or K).offsets(head or file and file[:512])
        w = (w + rd(K.column @ u % Q)) % 2**14
        ks = [k] if k is not None else np.argsort(table.scores(w), kind="stable")[:16].tolist()
        high = [((table.moved(w, k) + 512) % 2**14 // 1024).tobytes() for k in ks]
        if file and test == "before" and len(set(high)) < len(high):
            return None
        for n, k in enumerate(ks):
            if file and test == "late" and high[n] in high[:n]:
                return None
            w1, ct, c, auto = K.challenge(mu, table.moved(w, k))
            if (auto[1:] ** 2).sum() <= bound:
                return dict(k=k, w1=w1, ct=ct, c=c, form=-12 * np.r_[c, 49, 2 * auto[1:]], plain=vector(k), o=vector(k) + np.r_[u, np.zeros(1024, np.int64)])

    def lean(K, v, window, B):
        """The largest change of (chance to accept) / e^theta over the two ends of the range of theta, for an opened v."""
        th, G = np.array(ROWS[0]["th"]) / 2**46, np.arange(3 * 2**11)
        mass = np.array([1 - th[11], th[11] - th[12], th[12]])[G >> 11] * np.prod([np.where(G >> i & 1, th[i], 1 - th[i]) for i in range(11)], 0)
        below, spline = np.r_[0, np.cumsum(mass)], lambda t: sum((-1) ** j * (1, 4, 6, 4)[j] * max(t - j, 0) ** 4 for j in range(4)) / 24
        cdf = lambda x: below[min(max(int(x // STEP) - 3, 0), len(G))] + sum(mass[n] * spline(x / STEP - n) for n in range(max(int(x // STEP) - 3, 0), min(int(x // STEP) + 1, len(G))))
        lo = np.flatnonzero(K.admitted(v, dict(window=window))) * CELL
        a, b = ((v - np.minimum(lo + CELL, P) + 1) % P).min(), ((v - lo) % P + 1).max()
        p = lambda t: (cdf(b - t * 6 * LINES) - cdf(a - t * 6 * LINES)) * np.exp(-t)
        return max(abs(p(t) / p(0) - 1) for t in (9 * B, -16.8 * B))


class Engine:
    """The ideal block after its final check and the loading of the key, on the parameter set that the parties formed."""

    def __init__(e, g, K, S, na, row):
        e.K, e.row, e.true, e.part = K, row, {}, {j: dict(s1=None, attempts={}) for j in S}
        rand = lambda *n: g.integers(0, P, n)

        def split(v, m):
            parts = [g.integers(0, m, np.shape(v)) for _ in S[1:]]
            return [(v - sum(parts)) % m] + parts
        for j, x in zip(S, split(K.s1, Q)):
            e.part[j]["s1"] = x
        for a in range(na):
            (x, u), E, r = K.nonce(g, row), K.noise(g, row), int(g.integers(P))
            v = dict(x=x, test=np.r_[u, (E + r) % P], mw=rand(768), cells=(np.arange(120) == K.cell(r)).astype(np.int64), phi=rand(3), D=rand(3), Dc=rand(3), Dw=rand(256, 3), Dr=rand(429, 3))
            v |= dict(Mtest=mul(v["test"][:, None], v["D"], P), Mw=mul(v["mw"][:, None], np.repeat(v["Dw"], 3, 0), P), Mcells=mul(v["cells"][:, None], v["Dc"], P), Mr=mul(ext(v["phi"])[:, None], v["Dr"], P))
            for k in v:
                for j, y in zip(S, split(v[k], P)):
                    e.part[j]["attempts"].setdefault(a, {})[k] = y
            e.true[a] = dict(test=v["test"], r=r)

    def scalar(e, a, x): return int((mul(weights(x, e.row), e.true[a]["test"][:-1], P).astype(object).sum() + e.true[a]["test"][-1]) % P)
    def bit(e, a, x): return bool(e.K.admitted(e.scalar(a, x), e.row)[e.K.cell(e.true[a]["r"])])


class Signer(Party):
    """One machine, with a place in the committee of each key. A lean one drops its copy of the file after C1, once the file is kept. Tests with no name are those of the base."""

    def __init__(s, net, j, T, N, keys, pairs, lean, corrupt):
        super().__init__(net, j, corrupt)
        s.j, s.T, s.N, s.keys, s.pairs, s.lean, s.place = j, T, N, keys, pairs, lean, 1
        s.consents, s.batches, s.R, s.newest, s.disk, s.image = [], {}, {}, None, {}, None

    def holds(s, x):
        if not x:
            raise Refused("base")

    def forms(s, rule): return s.keeps(rule) or s.corrupt and rule not in s.net.drop      # a cheater forms values as the honest party does
    def tag(s, B, i, j): return H("echo", s.pairs[B["key"], i + j - s.j], i, j, B["dg"])

    def pad(s, B, x, *label):
        x = np.array(x)
        for l in set(B["S"]) - {s.j}:
            x = x + (1 if l > s.j else -1) * words(P, x.size, s.pairs[B["key"], l], min(l, s.j), max(l, s.j), label).reshape(x.shape)
        return x % P

    @step("place")
    def serve(s, place): s.place = place; return True

    @step("key", "sid", "msg")
    def approve(s, key, sid, msg): s.consents.append((key, sid, msg)); return True

    @step("file")
    def bring(s, file):
        """Anyone may bring a file. It is kept as public bytes."""
        s.keep(file)
        return True

    @step("part", "file")
    def swap(s, part, file):
        """No step of Table B. The kept bytes change on the disk under a name, by a fault or by a writer other than the party."""
        s.disk[s.under(part)] = file
        return True

    def under(s, part): return part if s.forms("kept under its hash") else 0    # with the rule dropped, all files share one slot

    def keep(s, file):
        """A file that a live batch names is not replaced or dropped. Of the others the oldest go. A batch is live from C1 on, until a new task drops it unready or a restart ends it."""
        live = {B["part"] for B in [*s.batches.values(), s.newest] if B and (B["at"] == 4 or B is s.newest)}
        stays = lambda f: s.forms("a named file stays") and H("basis", f) in live
        at = s.under(H("basis", file))
        if at not in s.disk or not stays(s.disk[at]):
            s.disk.pop(at, None)
            s.disk[at] = file
        for k in [k for k, f in s.disk.items() if not stays(f)][:-ROOM]:
            del s.disk[k]

    def restart(s):
        s.batches, s.R, s.consents, s.newest = ({} if s.forms("memory only") else {s.image["sid"]: copy.deepcopy(s.image)}), {}, [], None

    @step("key", "S", "na", "part?", "file?", "row?")
    def task(s, key, S, na, part=None, file=None, row=None):
        """C1 of a block, and round 0."""
        s.holds(key in s.keys and s.j in S and rising(S) and len(S) >= s.T and 1 <= S[0] and S[-1] <= s.N)
        low = s.keys[key].low
        s.need(file_by_the_digit=(part is not None) == (low == 4) and (file is None or low == 4))
        if part is not None:
            if file is None:                                                    # a kept file is looked up by the part
                file = s.disk.get(s.under(part))
                s.need(holds_the_file=file is not None)
            s.need(length=file is None or len(file) == LENGTH, hash_at_C1=file is None or H("basis", file) == part)
        row = row if row is not None and not s.forms("set from the size") else low - 4 if low > 4 else int(len(S) > SMALL)
        s.newest = dict(key=key, S=S, na=na, part=part, copy=file, head=file and file[:512], row=ROWS[row], at=0, nonce=s.fresh(), coins=s.fresh())
        part is not None and file and s.keep(file)
        if s.lean and s.disk.get(s.under(part)) == file:                        # the copy leaves memory only where a kept file holds its bytes
            s.newest["copy"] = None
        return s.newest["nonce"]

    @step("nonces")
    def start(s, nonces):
        B = s.newest
        s.holds(B and B["at"] == 0 and list(nonces) == B["S"] and nonces[s.j] == B["nonce"])
        B |= dict(at=1, sid=H("sid", B["key"], B["S"], B["na"], B["part"] if s.forms("hash in the name") else None, nonces))
        s.batches[B["sid"]] = B
        return B["sid"], ROWS.index(B["row"])

    @step("s1", "attempts")
    def load(s, s1, attempts):
        B = s.newest
        s.holds(B and B["at"] == 1)
        B |= dict(at=2, s1=s1, A=attempts, dg=B["sid"])
        for a, A in attempts.items():
            A["y"], w = s.keys[B["key"]].lift(A.pop("x"), gen(B["coins"], "dither", a), B["row"])
            A["out"] = w - A["mw"]
            s.net.truth[B["sid"], s.j, a] = A["y"]
        return list(s.pad(B, [A.pop("out") for A in attempts.values()], "load", B["dg"]))

    @step("dw")
    def loaded(s, dw):
        B = s.newest
        s.holds(B and B["at"] == 2 and each(dw, len(B["A"]), (768,)))
        for A, x in zip(B["A"].values(), dw):
            A["dw"] = x
        B |= dict(at=3, dg=H("view", B["dg"], dw), spent=set(), names=set())
        return {l: s.tag(B, s.j, l) for l in B["S"] if l != s.j}

    @step("tags")
    def ready(s, tags):
        B = s.newest
        s.holds(B and B["at"] == 3 and all(tags.get(l) == s.tag(B, l, s.j) for l in B["S"] if l != s.j))
        B["at"] = 4
        s.image = copy.deepcopy(B)
        return True

    def spend(s, B, msg):
        c = B["key"], B["sid"], msg
        s.need(consent=c in s.consents)
        c in s.consents and s.consents.remove(c)

    @step("rid", "sid", "attempts", "msg")
    def one(s, rid, sid, attempts, msg):
        B = s.batches.get(sid)
        s.holds(B and B["at"] == 4 and rid not in s.R and attempts and rising(attempts) and all(a in B["A"] for a in attempts) and framed(msg))
        s.need(unspent=not B["spent"] & set(attempts))
        s.holds(s.corrupt or attempts[0] not in B["names"])                     # a request is named by its sid and least attempt, which no other request has, and rid only routes
        again = s.again(B) if s.forms("read at the request") else None
        if s.place == 1:
            s.spend(B, msg)
        B["names"].add(attempts[0])
        R = s.R[rid] = dict(at=2, B=B, again=again, msg=msg, paid=s.place == 1, mu=s.keys[B["key"]].mu(msg), dg=H("sign", B["dg"], attempts, msg), A=[dict(B["A"][a], a=a) for a in attempts])
        if s.forms("spent before round 1"):
            B["spent"] |= set(attempts)
        return s.send(R, 1, [A["mw"] + A["dw"] * (s.j == B["S"][0]) for A in R["A"]])

    def send(s, R, n, xs): return [s.pad(R["B"], x, "online", n, R["dg"], t) for t, x in enumerate(xs)]

    def reply(s, rid, n, x, shape):
        """The request is taken out, so that a failed test ends it. A step that passes puts it back."""
        R = s.R.pop(rid, None)
        s.holds(R and R["at"] == n and each(x, len(R["A"]), shape))
        return R | dict(at=n + 1, dg=H("view", R["dg"], x))

    def now(s, B): return s.newest if s.newest and s.newest["part"] else B

    def again(s, B):
        """The second reading, if the batch has a file and no copy."""
        if B["part"] is None or B["copy"] is not None:
            return None
        part = (B if s.forms("hash of the batch") else s.now(B))["part"]
        file = s.disk.get(s.under(part))
        s.holds(file is not None)
        s.need(length=len(file) == LENGTH, hash_again=H("basis", file) == part)
        return file

    def read(s, R, told):
        """The file that Pick reads."""
        B = R["B"]
        if B["part"] is None:
            return None
        if told is not None and not s.forms("no file in the reply"):
            return told
        return (B if s.forms("copy of the batch") else s.now(B))["copy"] or R["again"] or s.again(B)

    @step("rid", "W", "file?", "u?", "k?")
    def two(s, rid, W, file=None, u=None, k=None):
        R = s.reply(rid, 2, W, (768,))
        B = R["B"]
        file = s.read(R, file)
        how = dict(head=None if s.forms("tables of the batch") else s.newest["head"], u=None if s.forms("u") else u, k=None if s.forms("offset") else k,
                   columns=None if s.forms("tables of the key") or s.now(B)["part"] != B["part"] else s.keys[s.now(B)["key"]],
                   test=None if not s.forms("distinct points") else "before" if s.forms("before any hash") else "late")
        for A, w in zip(R["A"], W):
            A["W"], A["x"] = w, s.keys[B["key"]].chosen(R["mu"], w.tobytes(), file, **how)
        R["dg"] = H("pick", R["dg"], [A["x"] and (A["x"]["k"], A["x"]["ct"]) for A in R["A"]])
        R["A"] = [A for A in R["A"] if A["x"]]
        if not R["A"]:
            return []
        s.R[rid], row = R, (B if s.forms("factor of the batch") else s.newest)["row"]
        for A in R["A"]:
            A["form"] = weights(A["x"], row)
            s.net.truth["factor", B["sid"], s.j, A["a"]] = row["g1"] ** 2
        return s.send(R, 2, [np.array([(mul(A["form"], A["test"][:-1], P).astype(object).sum() + A["test"][-1]) % P], np.int64) for A in R["A"]])

    @step("rid", "v")
    def three(s, rid, v):
        R, out = s.reply(rid, 3, v, (1,)), []
        K, row = s.keys[R["B"]["key"]], (R["B"] if s.forms("window of the batch") else s.newest)["row"]
        for A, x in zip(R["A"], v):
            rest = (fmul(Y, A["Mw"].reshape(-1, 3, 3), P).sum(1) - fmul((A["W"] - A["dw"]).reshape(-1, 3), A["Dw"], P)).sum(0)
            rest += mul(A["form"][:, None], A["Mtest"][:-1], P).sum(0) + A["Mtest"][-1] - mul(x[0], A["D"], P)
            A["z"] = (A["y"] + K.times(A["x"]["c"], R["B"]["s1"])) % Q
            out.append((rest + A["Mcells"][K.admitted(int(x[0]), row)].sum(0) - A["Dc"] - A["phi"]) % P)
            s.net.truth["window", R["B"]["sid"], s.j, A["a"]] = int(x[0]), row["window"]
        s.R[rid] = R
        return s.send(R, 3, out)

    @step("rid", "d")
    def four(s, rid, d):
        R = s.reply(rid, 4, d, (3,))
        B, mine = R["B"], {A["a"] for A in R["A"]}
        s.holds(s.forms("spent before round 1") or not B["spent"] & mine)
        if not (R["paid"] if s.forms("note of round 1") else s.place == 1):
            s.spend(B, R["msg"])
        B["spent"] |= mine
        B["A"] = {a: A for a, A in B["A"].items() if a not in mine}             # round 4 erases its attempts, and ends each other request that holds one
        s.R = {k: X for k, X in s.R.items() if X["B"] is not B or not mine & {A["a"] for A in X["A"]}}
        return s.send(R, 4, [(A["z"] + cover((A["Mr"] + mul(ext(x)[:, None], A["Dr"], P)) % P)).astype(np.int64) for A, x in zip(R["A"], d)])
