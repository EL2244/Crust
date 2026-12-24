"""The coordinator, the applications and the judge of block_joined_inputs.py."""
from _block_joined_place import *

MSG, OTHER, FILE = b"\0\3ctxblock", b"\0\3ctxnever approved", made(1)


class Run:
    """One session, reply by reply. p maps numbers to processes. lie(step, number, common, private) may change a reply before it leaves."""

    def __init__(r, net, p, task, lie=None, other={}):
        r.net, r.p, r.task, r.lie, r.log = net, dict(p), task, lie, {}
        r.kind, r.S, r.at = task["kind"], task["S"], 0
        r.out = r.ask(lambda j, x: x.task(**task | other.get(j, {})))
        r.route = r.out and dict(r.out)
        r.steps = r.out and max((x.mem[r.route[j]]["steps"] for j, x in r.p.items()), key=len)

    def B(r, j): return r.p[j].mem.get(r.route[j])

    def branch(r, who, lie=None):
        """The same session, with copies of these processes."""
        b = copy.copy(r)
        b.p, b.log, b.lie = {j: x.fork() if j in who else x for j, x in r.p.items()}, dict(r.log), lie
        return b

    def ask(r, f, who=None):
        out = r.raw = {j: f(j, r.p[j]) for j in sorted(who or r.p, key=lambda j: r.p[j].corrupt)}
        return None if any(x is None for x in out.values()) else out

    def common(r, name):
        """The true common part and the handed parts of the reply that this step takes."""
        o, S, listed = r.out, r.S, lambda k, who: {j: o[j][k] for j in sorted(who)}
        hand = lambda k: {j: {k: {l: o[l][k][j] for l in o if j in o[l].get(k, {})}} for j in r.p}
        both = lambda *ds: {j: {k: v for d in ds for k, v in d[j].items()} for j in r.p}
        none = {j: {} for j in r.p}
        if name == "upload":
            return dict(nonces=dict(sorted(o.items()))), none
        if name == "joint":
            r.ct = tuple(o[j]["ct"] for j in S)
            return dict(coms=listed("coms", S), ct=r.ct), hand("kem")
        if name == "multiply":
            d = hand("dealt")
            return dict(opens=listed("value", o)), both(hand("tags"), {j: d[j] if j > 128 or r.kind == 1 else {} for j in r.p})
        if r.steps[r.at - 1] == "multiply":
            B, T = r.B(S[0]), len(S)
            sq = layout(r.kind, B["sets"])[2]
            if r.task["first"] == "u":
                x = r.net.decode(r.kind, B["sets"], B["ct"])
                total = x[len(x) - sq:]
            else:
                x = -(-sum(o[j]["cy"] for j in S) // T)
                total = (sum(o[j]["ps"] for j in S) - mul(x[len(x) - sq:], Q1)) % P
            return dict(sum=total), {j: dict(handed=x[:len(x) - sq][holder(len(x) - sq, T) == S.index(j)]) if j in S else {} for j in r.p}
        if name in ("program", "toss", "commit", "seed"):
            return dict(sum=sum(o[j]["sum"] for j in S) % P), none
        field = dict(check="opens", open="values", ready="values", store="seeds").get(name)
        return {field: listed("value", S)} if field else {}, hand("tags")

    def parts(r, j, name, c, p):
        c, p = wire(c), wire(p)
        if j > 128 and name in ("check", "load", "open", "ready"):
            p = {}
        r.lie and r.lie(name, j, c, p)
        star = STAR.get(name, set())
        return dict(common=c, private=p) if j < 128 else dict(common={k: c[k] for k in star & set(c)}, private=p, rest=H("rest", {k: v for k, v in c.items() if k not in star}))

    def step(r, only=None):
        """only names the parties that get this reply."""
        name = r.steps[r.at]
        c, p = r.common(name)
        who = only or ([j for j in r.p if j > 128] if r.kind == 3 and name in ("store", "mark") else None)
        out = r.ask(lambda j, x: x.reply(route=r.route[j], **r.parts(j, name, c, p[j])), who)
        if out and name == "upload":
            r.route, r.sid = {j: x["sid"] for j, x in out.items()}, out[r.S[0]]["sid"]
        if out and r.kind == 3 and name == "ready":
            out = {j: out[j] for j in r.S}
        r.log[r.at], r.out, r.at = (c, r.out), out, r.at + 1
        return out is not None

    def go(r, until=None):
        """Runs up to the step until, which it leaves out. True if no party refused."""
        while r.out is not None and r.at < len(r.steps) and r.steps[r.at] != until:
            r.step()
        return r.out is not None


class Group:
    """A committee with its places."""

    def __init__(g, net, T, N, byte, bad=(), order=0, lean=False, forms="uc", flag=None):
        g.net, g.p = net, {j: Place(net, (order, j), flag or ("join" if order else "make"), j in bad, lean) for j in range(1, N + 1)}
        g.com = dict(T=T, keys=[x.disk["ek"] for x in g.p.values()], byte=byte, order=order)
        g.all = list(g.p)
        [x.told(com=g.com, forms=set(forms)) for x in g.p.values()]

    def say(g, word, who=None): [g.p[j].consent(word=word) for j in who or g.all]
    def share(g, j=None): return list(g.p[j or g.all[0]].disk["shares"].values())[-1]
    def key(g): return public(g.share()["rho"], g.share()["t"].tobytes())

    def generate(g, first="u", lie=None, word=True, **extra):
        word and g.say(("make", H(g.com)))
        return Run(g.net, g.p, dict(first=first, kind=1, na=0, com=H(g.com), S=g.all, name=None) | extra, lie)

    def move(g, to, S=None, first=None, lie=None, word=True, **extra):
        S, sh, first = S or g.all, g.share(), first or g.net.form
        for j in S:
            g.p[j].app.setdefault("known", {})[H(to.com)] = to.com
        word and g.say(("move", sh["name"], H(to.com)), S)
        to.say(("join", g.com, sh["name"], sh["rho"], sh["t"].tobytes()))
        return Run(g.net, {j: g.p[j] for j in S} | {128 + j: x for j, x in to.p.items()}, dict(first=first, kind=3, na=0, com=H(g.com), S=S, name=sh["name"], new=H(to.com), key=H("key", sh["rho"], sh["t"])) | extra, lie)

    def block(g, S=None, first=None, file=FILE, lie=None, other={}, hand=True, name=None, bring=True):
        """hand puts the file beside the task, and with bring such a file is first handed in for keeping."""
        S, has, first = S or g.all, g.com["byte"] & 15 == 4, first or g.net.form
        for j in S if has and hand and bring else ():
            g.p[j].bring(file=other.get(j, {}).get("file", file))
        named = dict(part=H("basis", file)) | (dict(file=file) if hand else {}) if has else {}
        r = Run(g.net, {j: g.p[j] for j in S}, dict(first=first, kind=5, na=NA, com=H(g.com), S=S, name=name or g.share()["name"]) | named, lie, other)
        r.K, r.file, r.sharing = g.key(), file if has else None, keyfile(g.p[S[-1]].disk["shares"].get(name) or g.share())
        low = g.com["byte"] & 15
        r.row, r.s = ROWS[low - 4 if low > 4 else int(len(S) > SMALL)], g.net.truth["key", H("key", g.share()["rho"], g.share()["t"])]
        return r


SAVED = {}


def keyed(net, T=2, N=2, byte=0x05, bad=(2,), lean=False, seed=0):
    """A committee after its key generation. The run on messages is made once, under all rules, and its stores are copied."""
    if (T, N, byte, seed) not in SAVED:
        W = World(100 + seed)
        g = Group(W, T, N, byte)
        while not g.generate().go():                                            # a key that fails its test is made again
            pass
        SAVED[T, N, byte, seed] = g, W.truth
    old, truth = SAVED[T, N, byte, seed]
    g = copy.copy(old)
    g.net, g.p = net, {j: x.fork() for j, x in old.p.items()}
    for j, x in g.p.items():
        x.net, x.corrupt, x.lean = net, j in bad, lean
    net.truth.update(truth)
    return g


def sign(r, a, msg=MSG, word=True, lie=None, upto=4, file=None, low=None):
    """One request for attempt a of a ready block, beside a lower attempt if low names one. Gives the pick and the summed response of a, with the public part of the nonce."""
    at = [a] if low is None else [low, a]
    for x in r.p.values() if word else ():
        x.consent(word=("sign", r.sharing, r.sid, msg))
    bad = next((j for j in r.S if r.p[j].corrupt), r.S[0])
    A = r.B(bad) and r.B(bad).get("A", {}).get(a)
    out, R = r.ask(lambda j, x: x.one(sid=r.sid, attempts=at, msg=msg)), dict(a=a, msg=msg)
    for n in range(2, upto + 1):
        if not out or not A or not len(out[r.S[0]]):
            return None
        x = R[n] = sum(out.values()) % P
        x = lie(n, x, R) if lie else x
        if n == 2:
            R["x"], R["ypub"], R["wpub"] = r.K.pick(r.K.mu(msg), x[-1], A["wpub"], file or r.file), A["ypub"], A["wpub"]
        out = r.ask(lambda j, y: y.online(rid=(r.sid, at[0]), x=x))
    if not out or not R["x"] or not len(out[r.S[0]]):
        return None
    return R | dict(out=out, z=(sum(out.values())[-1] % P + R["ypub"]) % Q) if upto == 4 else R | dict(out=out)


def signature(r, R): g = R and r.K.assemble(R["z"], R["x"], R["x"]["o"]); return g if g and r.K.valid(R["msg"], g) else None
def spend(r, msg=MSG, void=False, **how): return [R for a in (range(NA) if void else list(r.B(r.S[-1])["A"])) for R in [sign(r, a, msg, **how)] if R]


# The judge.
def true(r, R): return (R["z"] == (sum(r.net.truth[r.sid, j, R["a"]] for j in r.S) + R["ypub"] + r.K.times(R["x"]["c"], r.s[:1280])) % Q).all()


def bit(r, R):
    """The verdict of the test on the true nonce, key and mask, in the set that the table gives."""
    t, a, x = r.net.truth[r.sid], R["a"], R["x"]
    u = sum(rotations(b).T @ y for b, y in zip(r.s[:DIM].reshape(11, 256), (r.K.scales(r.row) * t["x"][a]).reshape(11, 256)))
    m = int(t["r"][a, t["use"][a]])
    v = (dot(x["form"][:256], u) + dot(x["form"][256:] * r.row["g1"] ** 2, r.s[DIM:DIM + 128]) + int(t["E"][a]) + m) % P
    return m < P and bool(r.K.admitted(v, r.row)[m >> 37])


def off_mac(r, Rs):
    """The loading differs from the stored shares in the part that holds the MACs, and not in the key or the MAC key."""
    off = (r.B(1)["D"] + sum(r.B(j)["kept"]["M"] - mul(lagrange(r.S, j, P), r.B(j)["share"]["sh"]) for j in r.S)) % P
    return off[2949:].any() and not off[:2949].any()


def leak(r, Rs): return any(true(r, R) and not bit(r, R) for R in Rs)
def above(r, Rs): t = r.net.truth[r.sid]; return any(true(r, R) and t["r"][R["a"], t["use"][R["a"]]] >= P for R in Rs)
def exact(r): t = r.net.truth[r.sid]; s = centre(t["src"], P); return (nonce(s[:NP], s[NP:NP + NL], s[NP + NL:NP + 2 * NL], s[OUT], r.B(r.S[0])["pub"]["signs"]) == t["x"].ravel()).all()
def opened_key(g, shares):
    """The key from stored shares, by number."""
    sh = next(iter(shares.values()))
    s = sum(mul(lagrange(list(shares), j, P), x["sh"]) for j, x in shares.items()) % P
    return (centre(s[:DIM], P) == g.net.truth["key", H("key", sh["rho"], sh["t"])][:DIM]).all()


def retag(r, name, l, j, p, x): B = r.B(l); p["tags"][l] = prf(B["keys"][j], "echo", name, l, j, r.B(j)["dg"], x)       # a cheater tags on the digest of its receiver, which follows from the replies
def filed(h, S=None):
    """The new committee signs its key file in blocks."""
    for _ in range(4):
        r = h.block(S)
        sig = r.go() and next((g for R in spend(r, keyfile(h.share())) for g in [signature(r, R)] if g), None)
        if sig:
            return dict(sh={k: h.share()[k] for k in ("com", "name", "rho", "t")}, sig=sig)


def is_key(r, s1): return s1 is not None and (s1 % Q == r.s[:1280] % Q).all()
def two(r, a, b): return bool(a and b and a["x"]["ct"] != b["x"]["ct"]) and is_key(r, r.K.quotient((a["z"] - b["z"]) % Q, a["x"]["c"] - b["x"]["c"]))
