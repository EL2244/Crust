"""Parts that the toys of unaided Gyre and of its slim form share: the circuit at full size, an ideal engine, checks and a judge.

The engine evaluates the program modulo q on the formulas that the least honest party forms from the values returned to it.
It lets a party pass only if all values that the party holds are true and all honest parties hold one digest. The adversary may set sources to zero.
It may read all values of a run before the first pass, which dooms the run, and it is given all shares but those of the least honest party.
"""
from functools import cache

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import *
from _inputs_kit import *

Y0, HALF, NS, EDGE = 523776, (Q + 1) // 2, 2830, 8 * BETA
FWD, BACK = ntt(np.eye(256, dtype=np.int64)), intt(np.eye(256, dtype=np.int64))
NINE = dict(v0=261880, lo=-261683, hi=261682, up=9, dn=8, off=288, base=1024, edge=EDGE)
BITS = dict(v0=261881, lo=-261684, hi=261682, up=8, dn=7, off=256, base=512, edge=EDGE)
WIDE = dict(lo=-Q, hi=Q, up=-Q, dn=-Q, edge=0)
zeros = lambda *s: np.zeros(s, np.int64)
def fwd(v): return (v.reshape(-1, 256) % Q @ FWD % Q).ravel()
def back(v): return (v.reshape(-1, 256) % Q @ BACK % Q).ravel()
def slots(A, vh): return (A * vh.reshape(5, 256) % Q).sum(1).ravel() % Q
def times(A, v): return back(slots(A, fwd(v)))
def by(c, v): return back(fwd(v).reshape(-1, 256) * fwd(c) % Q)
def small(k): return (3 * k[0::2] + k[1::2]) % Q
def im(A, k): return (times(A, small(k)[:1280]) + small(k)[1280:]) % Q
def stream(n, *a): return np.random.default_rng(list(flow(32, *a))).integers(0, Q, n)
def number(bits): return (bits * (1 << np.arange(bits.shape[-1])) % Q).sum(-1) % Q
def digits(v, base, k): return (v[:, None] // base ** np.arange(k) % base).ravel()
def form(x, n): return isinstance(x, np.ndarray) and x.shape == (n if isinstance(n, tuple) else (n,)) and x.min() >= 0 and x.max() < Q


def power(a, e):
    out, a = np.ones_like(a), a % Q
    for bit in bin(e)[:1:-1]:
        out, a = out * a % Q if bit == "1" else out, a * a % Q
    return out


def inv(a): return power(np.asarray(a, np.int64), Q - 2)
def packed(v, base, k): return (np.append(v, zeros(-len(v) % k)).reshape(-1, k) % Q * base ** np.arange(k) % Q).sum(1) % Q


def lagrange(points, at):
    """Weights w with p(at) = sum of w[i] p(points[i]). A point that stands twice is passed over in its own weight."""
    out = []
    for x in points:
        w = 1
        for y in points:
            w = w * (at - y) * pow(x - y, -1, Q) % Q if y != x else w
        out.append(w)
    return out


@cache
def roots():
    a, r = np.arange(HALF, dtype=np.int64), np.full(Q, -1, np.int32)
    r[a * a % Q] = a
    return r


@cache
def matrix(rho): return expand_a(rho)


def solve(M, y):
    """Solves M x = y modulo q along the first axis, for invertible leading minors."""
    M = np.concatenate([M, y[..., None]], -1) % Q
    for i in range(M.shape[1]):
        M[:, i] = M[:, i] * inv(M[:, i, i])[:, None] % Q
        f = M[:, :, i].copy()
        f[:, i] = 0
        M = (M - f[:, :, None] * M[:, i][:, None]) % Q
    return M[..., -1]


def over(y, c):
    """The s with c s = y, if c is a unit."""
    ch = fwd(c)
    return back(fwd(y).reshape(-1, 256) * inv(ch) % Q) if ch.all() else None


def verdict(P, w1, psi, psi2, c, t):
    """Tests (a), (b) and (c) of the online game. A missing psi passes."""
    v, e = (psi2 + w1) // 16 - P["v0"], centre(by(c, power2round(t)[1]))
    a = psi is None or psi.min() >= P["edge"] and psi.max() < Q - P["edge"]
    return bool(a), bool(v.min() >= P["lo"] and v.max() <= P["hi"]), bool(((v + P["up"] + e > G2) | (v - P["dn"] + e <= -G2)).sum() <= OMEGA)


def public(rho, t): return pk_encode(rho, power2round(t)[0])
def challenge_on(mu, w1): ct = challenge(mu, w1); return ct, sample_in_ball(ct)


def assemble(P, rho, t, ct, w1, psi, m):
    z, c = psi // 8 - Y0 - (digits(m, P["base"], 2) - P["off"]), sample_in_ball(ct)
    h = high_bits(times(matrix(rho), z) - by(c, power2round(t)[0] << D)) != w1
    return sig_encode(ct, z, h.reshape(6, 256)) if h.sum() <= OMEGA and np.abs(z).max() < G1 else None


def stock(rho, t, msg, sig):
    try:
        return sig is not None and mldsa.MLDSA65PublicKey.from_public_bytes(public(rho, t)).verify(sig, msg) is None
    except InvalidSignature:
        return False


def wrongly(key, e, msg, x, P=NINE):
    """The judge: the true mask opened, though the challenge is false, the true values fail the public test, or the stock verifier refuses the result."""
    if not x or not np.array_equal(x["m"], e.att[x["a"]]["m"]):
        return False
    at = e.att[x["a"]]
    w1 = (digits(at["E"], 16, 5)[:1536] + 1 - at["D"]) % 16
    ct, c = challenge_on(message_rep(public(key["rho"], key["t"]), msg), w1)
    psi, psi2 = (at["xi"] + 8 * by(c, key["s1"])) % Q, (at["x"] - 16 * by(c, key["t"] - times(matrix(key["rho"]), key["s1"]))) % Q
    return ct != x["ct"] or not all(verdict(P, w1, psi, psi2, c, key["t"])) or not stock(key["rho"], key["t"], msg, assemble(P, key["rho"], key["t"], ct, w1, psi, at["m"]))


def wrap_by_pairs(b, Dv):
    """A.6: the comparison on pairs of bits."""
    th, eq, gt = (Q - Dv) >> 8, [], []
    for j in range(7):
        hi, lo, d = b[:, 2 * j + 10], b[:, 2 * j + 9], th >> (2 * j + 1) & 3
        one = [(1 - hi) * (1 - lo) % Q, (1 - hi) * lo % Q, hi * (1 - lo) % Q, hi * lo % Q]
        eq.append(np.choose(d, one))
        gt.append(sum(np.where(v > d, one[v], 0) for v in range(4)) % Q)
    w = np.where(th & 1, b[:, 8], 1)
    for j in range(7):
        w = (gt[j] + eq[j] * w) % Q
    return w


def digit_of_gyre(u, b, Dv):
    w, sg = wrap_by_pairs(b, Dv), (b[:, 0] - u[:, 0]) % Q
    for i in (1, 2, 3):
        sg = (b[:, i] - u[:, i] + (1 - u[:, i] - b[:, i] + 2 * u[:, i] * b[:, i]) % Q * sg) % Q
    s2 = sg * sg % Q
    return (number(u) - number(b[:, :4]) + w + 8 * (s2 + sg) + 16 * ((1 - s2) * (1 - w) % Q)) % Q


def digit_of_slim(r, u, b, Dv):
    th, w = (Q - Dv) >> 8, np.ones(1536, np.int64)
    for i in range(15):
        w = np.where(th >> i & 1, b[:, 8 + i] * w, b[:, 8 + i] + w - b[:, 8 + i] * w) % Q
    B = (1 - w) % Q
    for i in range(4):
        B = (r[:, i] * b[:, i] + (1 - r[:, i]) * B) % Q
    return (number(u) - number(b[:, :4]) + w + 16 * B) % Q


class Prep:
    """The ideal engine of one run."""

    def __init__(e, net, S, honest):
        e.rng, e.S, e.honest, e.h = net.rng, S, honest, min(honest, default=S[0])
        e.true, e.held, e.out, e.vals, e.outside, e.doomed, e.passed = [], {}, {j: {} for j in S}, {}, {}, False, False

    def draw(e, *shape): return e.rng.integers(0, Q, shape)
    def show(e, x): e.true.append(x % Q); return x % Q

    def keep(e, name, x):
        """Additive shares of an output."""
        e.vals[name], rest = x % Q, x % Q
        for j in e.S:
            if j != e.h:
                e.out[j][name] = e.draw(*x.shape)
                rest = rest - e.out[j][name]
        e.out[e.h][name] = rest % Q

    def rows(e, name, carried, bare=()):
        """Rows with six keys each. Carried values get masks, and the ties are returned. Bare values are their own masks."""
        masks = [e.draw(len(x)) for x in carried]
        every = np.array(list(bare) + masks)
        keys = e.draw(6, every.shape[1])
        e.keep((name, "key"), keys), e.keep((name, "mask"), every), e.keep((name, "prod"), every[:, None] * keys)
        return np.array([x - m for x, m in zip(carried, masks)]) % Q

    def leak(e):
        """All values of the run and the outside inputs that it has read, before the first pass."""
        if not e.passed:
            e.doomed = True
            return {**e.vals, "outside": e.outside}

    def named(e, j): return e.out[j] if j != e.h else None

    def lets(e, j, dg, held):
        good = not e.doomed and len(held) == len(e.true) and all(np.array_equal(a, b) for a, b in zip(held, e.true))
        e.held.update({j: dg} if good else {})
        return good

    def agreed(e):
        e.passed = not e.doomed and all(j in e.held for j in e.honest) and len({e.held[j] for j in e.honest}) <= 1
        return e.passed

    def bits(e, a, plan):
        idx, s = plan
        a = a[idx]
        x = np.where(a == s, 1, Q - 1)
        odd = (s * s % Q != a * a % Q) | (s == 0)
        x[odd] = a[odd] * inv(s[odd]) % Q
        return (1 + x) * HALF % Q

    def trits(e, a, plan):
        idx, s = plan
        z = a[idx] * inv(s) % Q
        return (z - z * z) % Q * pow(1898495, -1, Q) % Q

    def ranged(e, b):
        """The opened tests of slots, for bits of the shape (slots, 23)."""
        a, S1 = e.draw(len(b)), b[:, 13:].sum(1) % Q
        return a * a % Q * ((296 + S1) % Q) % Q * ((941781 + S1 + 13 - b[:, :13].sum(1)) % Q) % Q


def prepare(e, a0, A, P, zero=(), y0=None):
    """One attempt up to its ties. e.ask shows values and gives the formulas of the least honest party, or None if the attempt is void."""
    ask = e.ask
    nine, nx = P["base"] == 1024, 1280 if y0 is None else 0
    ns = NS - 1280 + nx
    need = 23 * ns + (6 * 1280 + 5 * 1536 if nine else 9 * 1280 + 8 * 1536)
    a = e.draw(need + 3)
    a[list(zero)] = 0
    if (plan := ask("squares", a * a, need)) is None:
        return None
    b = e.bits(a, plan)
    sl, rest = b[:23 * ns].reshape(ns, 23), b[23 * ns:]
    if nine:
        a = e.draw(5635)
        if (plan := ask("cubes", a * a % Q * a, 5632)) is None:
            return None
        sm = small(e.trits(a, plan))
        m, m2, u = sm[:1280] + 9 * number(rest[:7680].reshape(-1, 6)) - 284, sm[1280:] + 9 * rest[7680:9216] - 5, rest[9216:].reshape(-1, 4)
    else:
        m, m2, r = number(rest[:11520].reshape(-1, 9)) - 256, number(rest[11520:17664].reshape(-1, 4)) - 8, rest[17664:].reshape(-1, 4)
    if (kept := ask("slots", e.ranged(sl), nx + 1536)) is None:
        return None
    xb, rb = sl[kept[:nx]], sl[kept[nx:]]
    if not nine:
        u = (rb[:, :4] + r - 2 * rb[:, :4] * r) % Q
    y0 = (number(xb[:, 3:]) - Y0) % Q if nx else y0
    x, R = (16 * (times(A, y0 - m) + m2 + P["v0"]) + number(u)) % Q, number(rb)
    Dv = ask("values", x - R, (a0, "D"))
    E = digit_of_gyre(u, rb, Dv) if nine else digit_of_slim(r, u, rb, Dv)
    return dict(xi=number(xb) if nx else None, y0=y0, m=packed(m + P["off"], P["base"], 2), x=x, R=R, D=Dv, E=packed(E - 1, 16, 5))


class Member(Party):
    """Steps that both forms share. A failed test ends the run or request in s.cur."""

    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.disk, s.runs, s.reqs, s.consent, s.cur, s.new, s.lie = j, {}, {}, {}, [], None, {}, {}

    def need(s, **tests):
        try:
            super().need(**tests)
        except Refused:
            s.fail()
            raise

    def must(s, ok, why="form"):
        if not ok:
            s.fail()
            raise Refused(why)

    def fail(s):
        if s.cur is not None:
            s.cur["dead"] = True

    def at(s, table, key, k=None, rule=None):
        """Looks up a live run or request, at its step k. A rule names the test of the order where a play drops it."""
        s.cur = None
        s.must(key in table and not table[key].get("dead"), "unknown")
        r = table[key]
        if k is not None:
            s.need(**{rule: r["at"] == k}) if rule else s.must(r["at"] == k, "order")
            r["at"] = k + 1
        s.cur = r
        return r

    def holds(s, rule):
        """A rule on how a value is formed, which corrupt parties follow too so that sums fit."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def view(s, r, *common): r["dg"] = H("view", r["dg"], common)
    def copy(s, rule, own, told): return own if told is None or s.keeps(rule) else told

    def pad(s, r, n, label, rule):
        on = r["dg"] if s.holds("pad reads digest") else r["sid"]
        s.must(all(j in r["pair"] for j in r["S"] if j != s.j), "pair key")
        return 0 if not s.holds(rule) else sum((1 if s.j < j else -1) * stream(n, r["pair"][j], label, min(s.j, j), max(s.j, j), on) for j in r["S"] if j != s.j)

    def tags(s, r, name, x, to): return {j: flow(32, r["pair"][j], name, s.j, j, r["dg"], x) for j in to if j != s.j}
    def tagged(s, r, name, xs, tags, by): return all(tags.get(j) == flow(32, r["pair"][j], name, j, s.j, r["dg"], xs.get(j)) for j in by if j != s.j)

    def stored(s, task):
        s.cur = None
        s.must(task["name"] in s.disk, "name")
        st, S = s.disk[task["name"]], task["S"]
        s.need(size=len(S) >= st["T"], members=rising(S) and set(S) <= set(range(1, st["N"] + 1)))
        return st

    def hello(s, task, **r):
        nonce = s.fresh()
        s.new[nonce] = dict(r, task=task, S=task["S"], at=0, held=[], pub={}, spent=set())
        return dict(nonce=nonce)

    @step("nonces")
    def begin(s, nonces):
        s.cur = None
        s.must(nonces.get(s.j) in s.new, "own nonce")
        r = s.new.pop(nonces[s.j])
        r["sid"] = r["dg"] = H("sid", r["task"], nonces)
        s.runs[r["sid"]] = r
        return dict(sid=r["sid"])

    @step("sid", "kind", "values", "need")
    def seen(s, sid, kind, values, need):
        """A reply of the program. The field need, a count or a label, stands for the layout, which the toy does not form."""
        r = s.at(s.runs, sid, 0)
        r["at"] = 0
        s.must(values.min() >= 0 and values.max() < Q)
        r["held"].append(values), s.view(r, values)
        if kind == "values":
            r["pub"][need] = values
            return dict(plan=values)
        s0 = roots()[values].astype(np.int64) if kind != "cubes" else power(values, 1862315)
        if kind == "slots":
            idx = np.flatnonzero(s0 < 0 if s.keeps("non-residue") else s0 > -2)[:need]
            return dict(plan=idx if len(idx) == need else None)
        rooted = (s0 >= 0).all() if kind == "squares" else (s0 * s0 % Q * s0 % Q == values).all()
        idx = np.flatnonzero(values != 0 if s.keeps("zero") else values >= 0)[:need]
        return dict(plan=(idx, s0[idx] % Q) if len(idx) == need and (rooted or not s.keeps("root")) else None)

    @step("sid")
    def echo(s, sid):
        r = s.at(s.runs, sid, 0)
        s.must(s.corrupt or s.net.preps[sid].lets(s.j, r["dg"], r["held"]), "final check")
        return {}

    @step("sid")
    def passes(s, sid):
        r = s.at(s.runs, sid, 1)
        s.must(s.net.preps[sid].agreed(), "final check")
        return {}

    def own(s, r): return s.net.preps[r["sid"]].out[s.j]

    def commit(s, r, name, x):
        x, rnd = (x + s.lie.pop("shift", 0)) % Q, s.fresh()
        r["chk"] = dict(name=name, x=x, rnd=rnd, com=H("commit", r["sid"], s.j, name, rnd, x), at=0)
        return dict(com=r["chk"]["com"], tags=s.tags(r, name, r["chk"]["com"], r["S"]))

    def check(s, key, k):
        r = s.at(s.runs if key in s.runs else s.reqs, key)
        s.must(r.get("chk", {}).get("at") == k, "order")
        r["chk"]["at"] = k + 1
        return r, r["chk"]

    @step("key", "coms", "tags")
    def opens(s, key, coms, tags):
        r, c = s.check(key, 0)
        s.need(own_entry=coms.get(s.j) == c["com"], tags=lambda: s.tagged(r, c["name"], coms, tags, r["S"]))
        c["coms"] = coms
        s.view(r, coms)
        return dict(open=(c["rnd"], c["x"]), tags=s.tags(r, c["name"] + " open", (c["rnd"], c["x"]), r["S"]))

    @step("key", "opened", "tags")
    def closes(s, key, opened, tags):
        r, c = s.check(key, 1)
        s.must(all(form(x, c["x"].shape) for _, x in opened.values()))
        s.need(count=set(opened) == set(c["coms"]) == set(r["S"]), own_entry=lambda: np.array_equal(opened[s.j][1], c["x"]),
               tags=lambda: s.tagged(r, c["name"] + " open", opened, tags, r["S"]),
               binding=lambda: all(H("commit", r["sid"], j, c["name"], *opened[j]) == c["coms"][j] for j in r["S"]),
               **{"check " + c["name"].split()[0]: lambda: not (sum(x for _, x in opened.values()) % Q).any()})
        s.view(r, opened)
        return s.passed(r, c["name"])

    def admit(s, r, attempts, msg, lists=True):
        """The tests of C12, and the act that spends the attempts and the consent."""
        s.cur, mine = None, [c for c in s.consent if c[2] == msg and (c[:2] == (r["task"]["name"], r["sid"]) or not s.keeps("sharing"))]
        s.need(ready=r.get("ready"), consent=bool(mine), **(dict(rising=len(attempts) > 0 and rising(attempts)) if lists else {}), unspent=r["spent"].isdisjoint(attempts))
        s.must(all((a, "ties") in r["pub"] or (a, "E") in r["pub"] for a in attempts), "void")
        r["spent"].update(attempts)
        [s.consent.remove(c) for c in mine[:1]]


class World(Net):
    """One committee, the adversary's log, and the coordinator."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.preps, n.log = {}, []

    def seat(n, cls, T, N, C):
        n.T, n.N, n.C, n.p = T, N, set(C), {j: cls(n, j, j in C) for j in range(1, N + 1)}
        return n

    def pairs(n, who):
        k = {(i, j): n.rng.bytes(32) for i in who for j in who if i < j}
        return {i: {j: k[min(i, j), max(i, j)] for j in who if j != i} for i in who}

    def shamir(n, x, T, points):
        co = [x % Q] + [n.rng.integers(0, Q, x.shape) for _ in range(T - 1)]
        return {j: sum(c * pow(j, i, Q) % Q for i, c in enumerate(co)) % Q for j in points}

    def each(n, who, name, per=None, **msg):
        """Sends a message to each party and logs the answers. It gives None if a party refuses."""
        out = {j: getattr(n.p[j], name)(**dict(msg, **(per or {}).get(j, {}))) for j in dict.fromkeys(who)}
        n.log.append((name, out))
        return None if any(v is None for v in out.values()) else out

    def open(n, task, who=None, step="task", **more):
        who = who or task["S"]
        if (out := n.each(who, step, task=task, **more)) is None:
            return None
        sid = n.each(who, "begin", nonces={j: v["nonce"] for j, v in out.items()})[who[0]]["sid"]
        n.preps[sid] = e = Prep(n, task["S"], [j for j in task["S"] if j not in n.C])
        e.sid, e.lie = sid, {}
        e.ask = lambda kind, values, need=0: n.ask(e, kind, values, need)
        return e

    def ask(n, e, kind, values, need):
        told = e.lie.pop(kind, lambda v: v)(e.show(values))
        out = n.each(e.S, "seen", sid=e.sid, kind=kind, values=told, need=need)
        return out and out[e.h]["plan"]

    def final(n, e): return n.each(e.S, "echo", sid=e.sid) is not None and n.each(e.S, "passes", sid=e.sid) is not None
    def add(n, out, field): return sum(v[field] for v in out.values()) % Q

    def check(n, key, coms, how=None):
        """Commit and open. With how, the adversary tries to bring the sum to zero after it has seen the honest openings."""
        if coms is None:
            return None
        who, to = list(coms), lambda out: {j: dict(tags={i: v["tags"].get(j) for i, v in out.items()}) for j in out}
        listed, c = {j: v["com"] for j, v in coms.items()}, min(set(who) & n.C, default=None)
        at = lambda j: n.p[j].runs.get(key) or n.p[j].reqs[key]
        if how == "own":
            h, r = min(set(who) - n.C), at(c)
            fake = (b"r", -sum(at(j)["chk"]["x"] for j in set(who) & n.C) % Q)
            listed[h] = H("commit", r["sid"], h, r["chk"]["name"], *fake)
        if how == "other":      # the last honest party, whose share the engine names, is shown a false entry for the first
            g, h, r = min(set(who) - n.C), max(set(who) - n.C), at(c)
            fake = (b"r", -sum(at(j)["chk"]["x"] for j in who if j != g) % Q)
            listed[g] = H("commit", r["sid"], g, r["chk"]["name"], *fake)
            who = [j for j in who if j != g]
        if (out := n.each(who, "opens", to(coms), key=key, coms=listed)) is None:
            return None
        opened, per = {j: v["open"] for j, v in out.items()}, to(out)
        n.sum = sum(x for _, x in opened.values()) % Q
        if how == "other":
            opened[g] = fake
            [per[h]["tags"].update({i: n.p[i].tags(at(i), at(i)["chk"]["name"] + " open", opened[i], who)[h]}) for i in set(who) & n.C]
            return n.each([h], "closes", per, key=key, opened=opened)
        if how == "reopen":
            r = at(c)
            opened[c] = (opened[c][0], (opened[c][1] - n.sum) % Q)
            [per[j]["tags"].update({c: t}) for j, t in n.p[c].tags(r, r["chk"]["name"] + " open", opened[c], who).items()]
        if how == "extra":
            opened[99] = (b"", -n.sum % Q)
        if how == "own":
            opened[h] = fake
        return n.each(who, "closes", per, key=key, opened=opened)
