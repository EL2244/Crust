"""Band opening on Shamir shares (proofs/band-opening.md, Table A): the tests of A.9, an ideal box for steps 1 and 2, and parties that take messages.

The box computes the rounding on the D that the least honest party holds, and its check passes on true claims only. The top bit of each mask comes from a told root.
The tape is a function of a lasting secret and the name of the batch, as on the shared seeds of B.9 in specs/gyre.md. The seeds of B.2 also read the fresh bytes of each member directly, and this box does not (band_opening_dealt.py deals as B.2 does).
Openings after the check are those of Gyre: f vectors of others, and tags of 2f + 1 members on one polynomial.
"""
from _unaided_gyre import *

V0, N1, N2 = 261880, 1280, 1536
WIDE = dict(form="wide", W=1 << 15, W2=1 << 13, cap=120)
TOP = np.r_[np.full(N1, 1 << 14), np.full(N2, 1 << 12)]
def offset(d): return d + 256 * ((Q - d) >> 8) - Q
def inside(a): return (8 * BETA <= a) & (a < Q - 8 * BETA)


def judge(a, o, w1, e):
    """The verdict of A.9 on each coefficient: 0 fail, 1 pass, 2 hint."""
    r = (a + w1) // 16 - V0
    ok = (o + 16 * BETA <= a) & (a < o + Q - 16 * BETA) & (np.abs(r) < G2 - BETA)
    return np.where(ok, 1 + ((r + e > G2) | (r + e < -G2 + (w1 != 0))), 0)


def band_of(psi, o, w1, e, W=WIDE["W"], W2=WIDE["W2"]):
    a, b = psi[:N1], psi[N1:]
    lo, hi = judge(b - 16 * (W2 - 1), o, w1, e), judge(b, o, w1, e)
    return np.flatnonzero(np.r_[~(inside(a - 8 * (W - 1)) & inside(a)), (lo != hi) | (lo == 0)])


def bare(psi, band, masks):
    out = psi.copy()
    out[band] = (psi[band] - np.where(band < N1, 8, 16) * masks) % Q
    return out


def tests(psi, band, masks, o, w1, e):
    x = bare(psi, band, masks)
    v = judge(x[N1:], o, w1, e)
    return bool(inside(x[:N1]).all()), bool(v.all()), bool((v == 2).sum() <= OMEGA)


def high(digits_, d): return (digits(digits_, 16, 5)[:N2] + 1 - d) % 16
def low(c, t): return centre(by(c, power2round(t)[1]))
def mu_of(rho, t, msg): return message_rep(public(rho, t), msg)


def signature(rho, t, ct, w1, psi, m, h=None):
    z, c = (psi[:N1] - 8 * m) % Q // 8 - Y0, sample_in_ball(ct)
    h = high_bits(times(matrix(rho), z) - by(c, power2round(t)[0] << D)) != w1 if h is None else h
    return sig_encode(ct, z, h.reshape(6, 256)) if h.sum() <= OMEGA and np.abs(z).max() < G1 else None


class Box:
    """Steps 1 and 2 of one batch, on a tape that is drawn under its name. share(x) gives the shares of all parties."""

    def __init__(b, net, sid, share, own):
        b.net, b.sid, b.share, b.own, b.att, b.out, b.held = net, sid, share, own, {}, {}, {}

    def draw(b, a, A, plant=None):
        rng = np.random.default_rng(list(flow(32, b.net.hidden, b.sid, a)))
        at = dict(xi=rng.integers(0, Q, N1), u=rng.integers(0, 16, N2), R=rng.integers(0, Q, N2))
        for name, n, top in (("m", N1, 1 << 14), ("m2", N2, 1 << 12)):
            g = np.random.default_rng(list(flow(32, b.net.hidden, b.sid, name, a if b.own(name + " fresh") else 0)))
            at[name] = g.integers(0, top, n), g.integers(1, Q, n)
        at["rest"], at["a"] = np.r_[at["m"][0], at["m2"][0]], np.r_[at["m"][1], at["m2"][1]]
        at["y"] = at["xi"] // 8 - Y0
        at["x"] = (16 * (times(A, at["y"]) + V0) + at["u"]) % Q
        at["D"] = (at["x"] - at["R"]) % Q
        if plant:
            plant(at)
        at["root"] = np.minimum(at["a"], Q - at["a"])
        b.att[a], b.out[a] = at, {k: b.share(at[k]) for k in ("xi", "x", "rest", "a")}
        return at["root"], at["D"]

    def rounds(b, a, j, d):
        """The rounding, on the D of the least honest party."""
        at = b.att[a]
        if "E" not in at:
            wrap, r = (at["R"] >= 256 * ((Q - d) >> 8)).astype(np.int64), at["R"] % 16
            at["E"] = at["u"] - r + wrap + 16 * ((r > at["u"]) | (r == at["u"]) & (wrap == 0))
            at["used"], b.out[a]["E"] = d, b.share(packed(at["E"] - 1, 16, 5))
        b.held[a, j] = d

    def lets(b, a, j, claims):
        at = b.att[a]
        return np.array_equal(b.held[a, j], at["used"]) and all(np.array_equal(at[k], v) for k, v in claims.items())


class Signer(Party):
    """Steps that both kinds of engine share."""

    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.disk, s.runs, s.approved, s.new = j, {}, {}, set(), set()

    def copy(s, rule, own, told): return own if s.holds(rule) or told is None else told

    def holds(s, rule):
        """A rule on how a value is formed, which corrupt parties follow too so that shares fit."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def must(s, ok, why="form"):
        if not ok:
            raise Refused(why)

    def run(s, sid, a, k=None, rule=None):
        """Looks up an attempt at its step k. The test on repeats reads the farthest step reached, so one repeat frees no other step. A rule names this test where a play drops it."""
        s.must(sid in s.runs and a in s.runs[sid]["att"], "unknown")
        r = s.runs[sid]
        x = r["att"][a]
        x["top"] = max(x.get("top", 0), x["at"])
        if k is not None and not s.corrupt:
            s.must(x["at"] >= k, "order")
            s.need(**{rule: x["top"] == k}) if rule else s.must(x["top"] == k, "order")
        return r, x

    @step()
    def hello(s):
        s.new.add(x := s.fresh())
        return dict(nonce=x)

    @step("task", "nonces", "t?")
    def join(s, task, nonces, t=None):
        st, S = s.disk["key"], task["S"]
        s.must(rising(S) and s.j in S and set(S) <= set(range(1, st["N"] + 1)) and set(nonces) == set(S))
        s.need(setting=task["setting"] == st["setting"]["form"], T=task["T"] == st["T"], f=task["f"] == st["f"], members=len(S) <= min(st["T"] + st["f"], 2 * st["T"] - st["f"] - 1), own_bytes=nonces[s.j] in s.new)
        s.new.discard(nonces[s.j])
        sid, t = H("sid", task, nonces if s.holds("bytes in name") else 0), s.copy("t formed", st["t"], t)
        s.runs[sid] = dict(sid=sid, S=S, T=task["T"], f=task["f"], t=t, pair=s.net.pairs[s.j], att={}, s2=(s.one * t - times(matrix(st["rho"]), st["s1"])) % Q)
        return dict(sid=sid)

    @step("sid", "a", "roots", "d")
    def prepare(s, sid, a, roots, d):
        s.must(sid in s.runs and a not in s.runs[sid]["att"] and form(roots, N1 + N2) and roots.min() > 0 and roots.max() < HALF and form(d, N2))
        box = s.net.boxes[sid]
        box.rounds(a, s.j, d)
        o = {k: v[s.j] for k, v in box.out[a].items()}
        mask = (o["rest"] + TOP * ((s.one + o["a"] * inv(roots)) % Q * HALF % Q)) % Q
        s.runs[sid]["att"][a] = dict(at=0, roots=roots, d=d, xi=o["xi"], x=o["x"], E=o["E"], mask=mask, ready=False, spent=False)
        return {}

    @step("sid", "a", "d?")
    def check(s, sid, a, d=None):
        r, x = s.run(sid, a, 0)
        s.must(d is None or form(d, N2))
        s.need(no_check_after_vote=not r.get("voted"))
        x["d"], x["at"] = s.copy("one D", x["d"], d), 1
        claims = {k: v for k, v, rule in (("root", x["roots"], "check bits"), ("D", x["d"], "check D")) if s.keeps(rule)}
        x["ready"] = s.corrupt or s.net.boxes[sid].lets(a, s.j, claims)
        s.save(r)
        return dict(ready=x["ready"])

    def save(s, r):
        if not s.keeps("memory only"):
            s.disk[r["sid"]] = wire(r)

    def restart(s): s.runs, s.new = {k: wire(v) for k, v in s.disk.items() if k != "key"}, set()

    def admit(s, sid, a, msg, mu):
        r, x = s.run(sid, a)
        s.must(x["at"] >= 1, "order")
        s.need(ready=x["ready"], unspent=not x["spent"], once_3=x["top"] == 1, approval=msg in s.approved)
        x.update(spent=True, at=2, stopped=False, mu=s.copy("mu formed", mu_of(s.disk["key"]["rho"], s.disk["key"]["t"], msg), mu))
        return r, x

    def challenge(s, r, x, opened, ct):
        x["w1"] = high(opened, x["d"])
        x["ct"] = s.copy("c formed", challenge(x["mu"], x["w1"]), ct)
        x["c"] = sample_in_ball(x["ct"])

    def responses(s, r, x, kind):
        wide = s.copy("form formed", s.disk["key"]["setting"]["form"], kind) == "wide"
        return (np.r_[x["xi"] + 8 * by(x["c"], s.disk["key"]["s1"]), x["x"] - 16 * by(x["c"], r["s2"])] + wide * np.r_[np.full(N1, 8), np.full(N2, 16)] * x["mask"]) % Q

    def doubt(s, r, x, psi, told):
        """Step 5: the band and the cap. told holds copies in the message."""
        P, get = s.disk["key"]["setting"], lambda rule, own, k: s.copy(rule, own, told.get(k))
        x["psi"], x["o"], x["e"] = psi, get("o formed", offset(x["d"]), "o"), get("e formed", low(x["c"], r["t"]), "e")
        x["band"] = get("band formed", band_of(psi, x["o"], x["w1"], x["e"], get("W formed", P["W"], "W"), get("W2 formed", P["W2"], "W2")), "band")
        s.must(rising(list(x["band"])) and all(0 <= i < N1 + N2 for i in x["band"]))
        x["stopped"] = s.holds("cap") and len(x["band"]) > get("cap formed", P["cap"], "cap")
        if x["stopped"]:
            x["band"] = x["band"][:0]
        x["list"] = x["band"] if s.holds("one coefficient") else np.flatnonzero(np.isin(np.arange(N1 + N2) // 32, x["band"] // 32))

    def verdict(s, x, opened, accept):
        z, lo, hints = tests(x["psi"], x["band"], opened[np.isin(x["list"], x["band"])], x["o"], x["w1"], x["e"])
        own = all([not s.keeps(rule) or t for rule, t in (("test z", z), ("test low", lo), ("hints", hints), ("stop ends", not x["stopped"]))])
        x["ok"] = s.copy("verdict formed", own, accept)
        if not x["ok"] and not s.keeps("mark stays"):
            x["spent"] = False
        return x["ok"]


class Member(Signer):
    one = 1

    def tag(s, r, i, l, *what): return flow(32, r["pair"][l if i == s.j else i], i, l, r["sid"], what)
    def tags(s, r, *what): return {l: s.tag(r, s.j, l, *what) for l in r["S"] if l != s.j}
    def topic(s, a, k, v): return "open", a if s.holds("attempt in string") else 0, k, v
    def show(s, r, a, k, v): return dict(vec=v, tags=s.tags(r, *s.topic(a, k, v)))
    def count(s, r, tags, *what): return 1 + sum(tags.get(i) == s.tag(r, i, s.j, *what) for i in r["S"] if i != s.j)

    def true(s, r, a, k, own, vecs, tags):
        """The robust opening. It gives the value and whether 2f + 1 members stand for it."""
        s.must(len(vecs) == r["f"] and s.j not in vecs and set(vecs) <= set(r["S"]) and all(len(own) == len(v) == 0 or form(v, len(own)) for v in vecs.values()))
        pts = {s.j: own, **vecs}
        at = lambda z: sum(w * v % Q for w, v in zip(lagrange(list(pts), z), pts.values())) % Q
        return at(0), 1 + sum(tags.get(i) == s.tag(r, i, s.j, *s.topic(a, k, at(i))) for i in r["S"] if i != s.j) > 2 * r["f"]

    def echo(s, x, a): return "echo", a if s.holds("attempt in echo") else 0, x["mu"]

    @step("sid", "a", "msg", "mu?")
    def request(s, sid, a, msg, mu=None):
        r, x = s.admit(sid, a, msg, mu)
        x["spent"] = s.holds("spent before the tag")
        return dict(tags=s.tags(r, *s.echo(x, a)))

    @step("sid", "a", "b")
    def follow(s, sid, a, b):
        """Goes on from a rejected attempt to another one under the same mu."""
        (r, x), (_, y) = s.run(sid, a), s.run(sid, b)
        s.must(x["at"] == 6 and not x["ok"] and y["ready"] and not y["spent"], "order")
        s.need(agreement_for_each_set=False)
        y.update(spent=True, at=3, stopped=False, mu=x["mu"])
        return s.show(r, b, 3, y["E"])

    @step("sid", "a", "tags")
    def step3(s, sid, a, tags):
        r, x = s.run(sid, a, 2, "once_3")
        s.need(echo=s.count(r, tags, *s.echo(x, a)) >= r["T"])
        x["at"], x["spent"] = 3, True
        return s.show(r, a, 3, x["E"])

    @step("sid", "a", "vecs", "tags", "ct?", "kind?")
    def step4(s, sid, a, vecs, tags, ct=None, kind=None):
        r, x = s.run(sid, a, 3, "once_4")
        opened, ok = s.true(r, a, 3, x["E"], vecs, tags)
        s.need(w1_true=ok)
        s.challenge(r, x, opened, ct)
        x["resp"], x["at"] = s.responses(r, x, kind), 4
        return s.show(r, a, 4, x["resp"])

    @step("sid", "a", "vecs", "tags", "told?")
    def step5(s, sid, a, vecs, tags, told=None):
        r, x = s.run(sid, a, 4, "once_5")
        psi, x["sure"] = s.true(r, a, 4, x["resp"], vecs, tags)
        if s.keeps("psi early"):
            s.need(psi_true=x["sure"])
        s.doubt(r, x, psi, told or {})
        x["at"] = 5
        return s.show(r, a, 5, x["mask"][x["list"]])

    @step("sid", "a", "vecs", "tags", "accept?")
    def step6(s, sid, a, vecs, tags, accept=None):
        r, x = s.run(sid, a, 5)
        opened, ok = s.true(r, a, 5, x["mask"][x["list"]], vecs, tags)
        s.need(psi_true=x["sure"], masks_true=ok)
        x["at"] = 6
        return dict(vec=x["mask"][:N1] if s.verdict(x, opened, accept) else None)

    @step("sid", "a", "part")
    def trace(s, sid, a, part):
        r, x = s.run(sid, a)
        s.must(x["ready"], "order")
        s.need(**{"no_trace_of_spent" if x["spent"] else "no_trace_of_unspent": False})
        x["ready"] = False
        return dict(vec=x["mask"][:N1] if part == "m" else x["mask"][N1:])

    @step("sid")
    def vote(s, sid):
        r = s.runs[sid]
        s.need(no_vote_after_check=not any(x["ready"] for x in r["att"].values()))
        r["voted"] = True
        return dict(tags=s.tags(r, "vote"))

    @step("sid", "a", "tags")
    def disclose(s, sid, a, tags):
        r, x = s.run(sid, a)
        s.must(r.get("voted"), "order")
        s.need(votes=s.count(r, tags, "vote") >= r["T"])
        return dict(vec=np.r_[x["xi"], x["mask"][:N1]])


class Output(Party):
    """The last step of an honest coordinator. All fields but the shares stand for its own record and openings."""

    @step("rho", "t", "f", "msg", "ct", "w1", "psi", "shares", "hints?")
    def out(s, rho, t, f, msg, ct, w1, psi, shares, hints=None):
        who = list(shares)
        at = lambda base, z: sum(w * shares[j] % Q for w, j in zip(lagrange(base, z), base)) % Q
        fits = lambda base: sum(np.array_equal(at(base, j), shares[j]) for j in who) > 2 * f
        base = next((b for i in range(len(who)) for b in [(who[i:] + who[:i])[:f + 1]] if not s.keeps("decode") or fits(b)), None)
        sig = base and signature(rho, t, ct, w1, psi, at(base, 0), hints)
        s.need(verify=lambda: stock(rho, t, msg, sig))
        return dict(sig=sig)
