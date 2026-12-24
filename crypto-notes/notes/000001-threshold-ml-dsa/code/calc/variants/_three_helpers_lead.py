"""The coordinator for three_helpers_toy.py, and what judges a play. The coordinator holds no secret. Plays change the messages that it carries."""
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _three_helpers import *

INV = five_rows(KEY.A)


def split(net, H3, key=KEY, s1=None, job="made", move=False):
    """Key generation or a move of the base, as an ideal step. A corrupt helper learns its part only."""
    r = net.rng
    s1 = s1 or {0: r.integers(0, Q, (5, 256)), 1: r.integers(0, Q, (5, 256))}
    s1.setdefault(2, (key.s1 - s1[0] - s1[1]) % Q)
    pair, run = {J: r.bytes(32) for J in range(3)}, r.bytes(32)
    return [dict(run=run, rho=key.rho, t=key.t, pair={J: pair[J] for J in pair if J != h.num}, s1={J: s1[J] for J in s1 if J != h.num},
                 move=move, trio=tuple(x.vk for x in H3), job=job) for h in H3]


class Group:
    """Three helpers on one key, of which bad is corrupt, with honest signers h0, ... and corrupt ones c0, ..."""

    def __init__(g, net, T, good, evil, bad=None, key=KEY):
        g.net, g.T, g.bad, g.key, g.pk, g.S, g.old, g.n = net, T, bad, key, public(key.rho, key.t), {}, {}, 0
        g.H = [Helper(net, i, T, i == bad) for i in range(3)]
        g.trio = tuple(h.vk for h in g.H)
        [h.take_up(**x) for h, x in zip(g.H, split(net, g.H, key))]
        for j in ["c%02d" % i for i in range(evil)] + ["h%02d" % i for i in range(good)]:
            g.join(j)

    def join(g, j, p=None, to=(0, 1, 2), replaces=False):
        """Admission and registration. Echoes reach the helpers in to only."""
        p = g.S[j] = p or g.S.get(j) or Signer(g.net, j, g.trio, j[0] == "c")
        [h.admit(name=j, vk=p.vk) for h in g.H]
        hello = p.greet(trio=g.trio, replaces=replaces)
        offers = [h.offer(name=j, hello=hello) for h in g.H]
        got = None not in offers and p.reply(offers=offers)
        return bool(got) and g.carry(j, got[0], to)

    def carry(g, j, replies, to=(0, 1, 2)):
        echoes = [h.take(name=j, **r) for h, r in zip(g.H, replies)]
        return None not in echoes and all([g.H[i].enter(name=j, echoes={J: echoes[3 - J - i][J] for J in range(3) if J != i}) for i in to])

    def again(g, j):
        [h.remove(name=j) for h in g.H]
        return g.join(j)

    def anew(g, j):
        """The callers remove a name and admit it again. No try has begun."""
        [h.remove(name=j) for h in g.H], [h.admit(name=j, vk=g.S[j].vk) for h in g.H]

    def plan(g, names, nonces, roles=(0, 1, 2), form="plain", **more):
        """nonces holds a number for a new nonce, or the name of an old one."""
        return dict(rho=g.key.rho, t=g.key.t, run=g.H[roles[0]].run, roles=roles, S=tuple((j, prints(g.S[j].seeds)) for j in names), form=form, hd=g.H[roles[0]].hd, stage=g.H[roles[0]].stage,
                    new=1 + max([k for k in nonces if isinstance(k, int)], default=-1), plan=tuple((None, k) if isinstance(k, int) else k for k in nonces)) | more

    def request(g, plan, signers=True):
        one = {j: g.S[j].open(plan=plan) if signers else bytes(32) for j in dict(plan["S"])}
        ev = tuple(g.H[i].open(plan=plan) for i in plan["roles"][1:])
        return None not in ev and None not in one.values() and plan | dict(fresh=tuple(one[j] for j, _ in plan["S"]), ev=ev)

    def prepare(g, req, olds=None, between=lambda: None):
        """The three helpers on a request. Gives the public hand-off."""
        D, E1, E2 = (g.H[i] for i in req["roles"])
        olds = olds or {n: g.old[n] for n in req["plan"] if n[0]}
        rid, dealt = g.net.name(req), D.deal(req=req, olds={n: x[0] for n, x in olds.items()})
        if not dealt:
            return None
        b = [E.begin(req=req, olds=olds, part=x) for E, x in zip((E1, E2), dealt[0])]
        b = None not in b and [E.exchange(rid=rid, body=x) for E, x in zip((E1, E2), b[::-1])]
        between()
        b = b and None not in b and [E.exchange(rid=rid, body=x) or (None, None) for E, x in zip((E1, E2), b[::-1])]
        if not b:
            return None
        rows = [dealt[1], b[0][0], b[1][0]]
        if rows[1] and rows[2]:
            g.old |= {n: (req, x, (tok, rows[2]["g"][n][1])) for n, (x, tok) in rows[1]["g"].items()}
        shown = rows[1] and rows[2] and ([x | y for x, y in zip(rows[1]["shown"], rows[2]["shown"])] if req["form"] == "bare" else rows[2]["shown"])
        return dict(req=req, rid=rid, rows=rows, verdicts=[b[0][1], b[1][1]], shown=shown, g={n: x[1] for n, x in (olds | g.old).items()})

    def deliver(g, B, **more):
        v = lambda i: tuple(x[i] if x else None for x in B["verdicts"])
        names = [j for j, _ in B["req"]["S"]]
        return all([g.S[j].accept(req=B["req"], verdicts=v(names.index(j)), shown=B["shown"], **more) for j in dict.fromkeys(names)])

    def batch(g, names, nonces, **more):
        req = g.request(g.plan(names, nonces, **more))
        B = req and g.prepare(req)
        return B if B and g.deliver(B) else None

    def pairs(g): return {(j, p.vk) for j, p in g.S.items()}
    def approve(g, names, msg, pk=None): return {j: g.S[j].approve(ctx=b"", msg=msg, pk=pk or g.pk, prints=prints(g.S[j].seeds)) for j in names}

    def stock(g, rid, a, w1, c):
        """Do the true values of this attempt pass the test, and the loop of FIPS 204, under w1 and c?"""
        y, xi, low = (g.net.truth[rid, a, k] for k in ("y", "xi", "X"))
        z = centre(y) + centre(mul(c, g.key.s1))
        return low_test(w1, c, (low - 16 * mul(c, g.key.s2)) % Q, g.key.t0) and top_test((xi + 8 * mul(c, g.key.s1)) % Q) and g.key.stock(y, w1, c, z, high_bits((g.key.mul(z) - mul(c, g.key.t1 << D)) % Q) != w1)

    def verifies(g, sig, msg):
        try:
            MLDSA65PublicKey.from_public_bytes(g.pk).verify(sig, msg)
            return True
        except InvalidSignature:
            return False


class Attempt:
    """One attempt at the coordinator. Each step adds the replies and the corrections. It gives None if a signer refuses."""

    def __init__(t, g, B, a, msg):
        t.g, t.B, t.a, t.msg, t.req, t.rid = g, B, a, msg, B["req"], B["rid"]
        t.names, (old, k) = [j for j, _ in t.req["S"]], t.req["plan"][a]
        t.n, t.form = (old or t.rid, k), t.req["form"]

    def ask(t, what, each=lambda j: {}, **m):
        got = t.last = {j: getattr(t.g.S[j], what)(rid=t.rid, a=t.a, **(m | each(j))) for j in dict.fromkeys(t.names)}
        return None if any(x is None for x in got.values()) else sum(got[j] for j in t.names)

    def row(t, k, role=1): return t.B["rows"][0]["att"][t.a][k] + t.B["rows"][role]["att"][t.a][k]
    def s(t): return t.B["rows"][0].get("s", 0 * KEY.s1) + t.B["rows"][1].get("s", 0)

    def first(t, appr):
        x = t.ask("first", lambda j: dict(appr=appr[j]))
        return None if x is None else x % Q if t.form == "seeds" else (x + t.row("e")) % 64

    def second(t, e, msg=None, **m):
        t.e, t.w1 = e, (t.B["shown"][t.a] - sum(Ge(t.rid, t.a, J, e[J]) for J in range(3)) if t.form == "seeds" else e) % 16
        mu = rep(public(t.req["rho"], t.req["t"]), formatted(b"", msg or t.msg))
        t.ct = challenge(mu, t.w1)
        t.c = sample_in_ball(t.ct)
        x = t.ask("second", e=e, **(dict(mu=mu) if msg else {}), **m)
        return None if x is None else (x + t.row("low") + 16 * mul(t.c, times(t.req["rho"], t.s()) - t.g.key.t)) % Q

    def passes(t, low): return low_test(t.w1, t.c, low, power2round(t.req["t"])[1])

    def third(t, low, **m):
        t.low, x = low, t.ask("third", low=low, **m)
        return None if x is None else (x + 8 * mul(t.c, t.s())) % Q

    def shift(t, psi, low=None):
        """The terms of the coordinator in the three locks."""
        view = digest(t.rid, t.a, formatted(b"", t.msg), t.e, t.low if low is None else low, psi) * t.g.net.keeps("hash of the view")
        rows = t.B["rows"]
        return np.array([sum(rows[P]["att"][t.a]["ta"][J] + (ntt(t.c) @ rows[P]["sg"][J] if "sg" in rows[P] else 0) for P in COVER[J]) + inner(rows[min(COVER[J])]["M"][J], view) for J in range(3)]) % Q

    def fourth(t, psi, low=None, **m):
        x = t.ask("fourth", psi=psi, **({} if low is None else dict(low=low)), **m)
        return None if x is None else (x + t.shift(psi, low)[:, None] * np.array([1, 2])[:x.shape[1], None]) % Q

    def finish(t, psi, seeds):
        if t.form == "bare":
            o = t.ask("fifth", R=seeds[:, 0])
            if o is None:
                return None
            num = psi + t.B["g"][t.n] - centre(o + t.row("o"), 2 ** 14)
        else:
            num = psi + t.B["g"][t.n] - sum(Gu(t.n, J, seeds[J, 1]) + 8 * Gm(t.rid, t.a, J, seeds[J, 0]) for J in range(3))
        z = num // 8 - G
        h = high_bits((times(t.req["rho"], z) - mul(t.c, t.g.key.t1 << D)) % Q) != t.w1
        return sig_encode(t.ct, z, h) if np.abs(z).max() < G1 and h.sum() <= OMEGA else b""

    def opened(t, seeds):
        """Are these the seeds of the piece that the corrupt helper lacks?"""
        i = t.g.bad if t.g.bad is not None else t.req["roles"][0]
        J = abc(t.req["roles"]).index(i)
        return seeds is not None and same(seeds[J, 0], sum(F(t.g.S[j].seeds[i], t.rid, "R" if t.form == "bare" else "Rm", t.a) for j in t.names) % Q)

    def false(t, seeds): return t.opened(seeds) and not t.g.stock(t.rid, t.a, t.w1, t.c)

    def upto(t, appr, last=4, e=lambda x: x, low=lambda x: x, psi=lambda x: x):
        """The steps up to last, with changes to what the signers are told. It goes on only where the told values pass."""
        x = t.first(appr)
        x = x if x is None else t.second(e(x))
        if x is None or last == 2 or not t.passes(x := low(x)):
            return x if last == 2 else None
        x = t.third(x)
        if x is None or last == 3 or not top_test(x := psi(x)):
            return x if last == 3 else None
        t.psi = x
        return t.fourth(x)


def sign(g, names, msg, tries=8, **more):
    """An honest run: batches of eight attempts on left-over and new nonces, or of nine on three that are left over."""
    appr, free = g.approve(names, msg), g.__dict__.setdefault("free", {}).setdefault(repr((names, more)), [])
    for _ in range(tries):
        B = g.batch(names, (free + [0, 1, 2])[:3] * 2 + [max(2 - len(free), 0)] * 2 if len(free) < 3 else free[:3] * 3, **more)
        if not B:
            return None
        free += [(B["rid"], k) for k in range(B["req"]["new"])]
        for a in range(len(B["req"]["plan"])):
            t = Attempt(g, B, a, msg)
            if t.n in free:
                seeds = t.upto(appr)
                if hasattr(t, "low"):
                    free.remove(t.n)
                if seeds is not None:
                    sig = t.finish(t.psi, seeds)
                    return sig if g.verifies(sig, msg) and g.stock(t.rid, a, t.w1, t.c) else None


def quotient(x, c): return centre(intt(ntt(x) * inverse(ntt(c)) % Q))
def is_key(x): return x is not None and bool((centre(x) == KEY.s1).all())
def fake(x): return np.clip(x, 300000, Q - 300000)
