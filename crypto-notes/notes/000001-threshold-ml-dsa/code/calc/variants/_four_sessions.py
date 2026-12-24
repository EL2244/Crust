"""Keys and parties of the stateless signer for four parties (proofs/stateless-four.md, sections 2 and 3, and Table C), for four_near_forms.py and four_dealers_inputs.py.

Roles are numbered 0 for D, 1 and 2 for the evaluators, and 3 for a second dealer. A session of the base has three roles and no split.
A request names the role, so a party can hold two roles of a session that lists it twice. A party keeps one running session for each role, and a new start replaces it. It draws nothing at random, so a session that starts again gives the same bytes.
"""
import ast

from _stateless_helpers import FI, FOUR, FULL, G, G1, G2, Q, SMALL, ball, draw, index, matrix, neg, pack, unpack
from _four_adder import *

BASE = {"three roles", "mask view", "pad view", "slots", "check", "shift apart", "whole low part", "facts below", "one interval", "nonces below", "nonces between", "entry each", "one answer",
        "lower at E2", "lower at E1", "opened only", "last entry", "facts members", "pick members", "value members", "progress"}
OPTION = {"four roles", "split gap", "split once", "view split", "view roles", "view fourth", "fact count", "fact distinct", "slots second", "count halves", "prover name", "pad name",
          "mac alone", "cover all", "second proof", "one reason", "eta mac", "seed view", "seed alone"}
honest = lambda what, v, **e: v


@lru_cache(maxsize=300)
def rot(z, ct): return neg(ball(z, ct))
def times(z, ct, x): return (x.reshape(-1, z.n) @ rot(z, ct) % Q).reshape(-1)
def text(*x): return repr(x).encode()
def xor(a, b): return (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()


def seal(n, key, V, pad, i, l, x):
    """A ciphertext and its MAC. The same call on a ciphertext gives the text."""
    ct = xor(x, flow(len(x), "pad", key, n.tag, pad, i, l))
    return ct, flow(32, "link", key, n.tag, V, i, l, ct)


def transform(a, back=False):
    """The NTT of FIPS 204 and its inverse, one layer at a time."""
    shape, z = a.shape, np.array(FI._z)
    for k in (128, 64, 32, 16, 8, 4, 2, 1) if back else (1, 2, 4, 8, 16, 32, 64, 128):
        a = a.reshape(-1, k, 2, 128 // k)
        x, y = a[:, :, 0], a[:, :, 1]
        a = np.stack([x + y, (y - x) * z[2 * k - 1:k - 1:-1, None]] if back else [x + y * z[k:2 * k, None], x - y * z[k:2 * k, None]], 2) % Q
    return a.reshape(shape) * (8347681 if back else 1) % Q


def parse(x): return ast.literal_eval(x.decode())
def typed(x, *kinds): return type(x) is tuple and tuple(type(y) for y in x) == kinds      # exact types, so that a value has one form
def is_fact(f): return typed(f, str, int, bytes) and f[0] == "g" or typed(f, str, int, int) and f[0] == "low" or typed(f, str, int) and f[0] == "high"


MALFORMED = (ArithmeticError, AttributeError, LookupError, SyntaxError, TypeError, ValueError)


class World(Net):
    """The net, a dealt key, the values that follow from keys and labels, and a record of link pads. named holds the rules that a script drops by name."""

    named = BASE

    def __init__(n, seed=0, drop=(), z=SMALL, opened=False):
        super().__init__(seed, drop)
        n.z, n.opened, n.pads, n.J, n.memo, n.word = z, opened, {}, None, {}, 64 if z is FULL else 1
        n.rho, n.s = n.rng.bytes(32), n.rng.integers(-4, 5, z.w)
        n.A = FI.expand_a(n.rho) if z is FULL else matrix(z, n.rho)
        n.t = (n.apply(n.s[:z.hi]) + n.s[z.hi:]) % Q
        n.t1, n.t0 = FI.power2round(n.t)
        n.pk = FI.pk_encode(n.rho, n.t1)
        n.seed, n.piece = {j: n.rng.bytes(32) for j in FOUR}, {j: n.rng.integers(0, Q, z.w) for j in FOUR[1:]}
        n.piece[0] = (n.s - sum(n.piece.values())) % Q
        n.pairs = {frozenset((i, j)): n.rng.bytes(32) for i in FOUR for j in FOUR if i < j}
        n.tag = H("kd", n.rng.bytes(32), "version", opened)

    def has(n, rule):
        assert rule in BASE | OPTION, rule
        if rule in n.named:
            n.met.add(rule)
        return rule not in n.drop

    def apply(n, v): return transform(FI.mat(n.A, transform(v.reshape(5, 256) % Q)), True).reshape(-1) if n.z is FULL else n.A @ (v % Q) % Q      # A times v
    def mu(n, M): return FI.message_rep(n.pk, M)
    def nonce(n, k, mu, nu): return draw(k, n.z.hi, 8 * Q, ("nonce", n.tag, mu, nu))
    def shift(n, g): return (16 * n.apply(-(2 * G * g + G)) + 8 * G) % (16 * Q)
    def scaled(n, s): return np.concatenate([8 * s[:n.z.hi], -16 * s[n.z.hi:]]) % Q

    def masks(n, k, mu, it):
        v = draw(k, n.z.w, 252 * 18 * 16, ("attempt", n.tag, mu, it))
        return v[:n.z.hi] % 252 - 126, v[n.z.hi:] % 18 - 9, v[n.z.hi:] // 18 % 16

    def commit(n, k, mu, it):
        if (k, mu, it) not in n.memo:
            m, m2, u2 = n.masks(k, mu, it)
            n.memo[k, mu, it] = 16 * ((n.apply(n.nonce(k, mu, it[0]) // 8 - m) + m2) % Q) + u2
        return n.memo[k, mu, it]

    def summand(n, k, mu, kind, items): return np.concatenate([n.nonce(k, mu, it) if kind == "nonces" else n.commit(k, mu, it) for it in items])
    def idx(n, k, mu, kind, items): return index(n.summand(k, mu, kind, items), 17 if kind == "nonces" else 15)
    def xi(n, k, mu, it): return np.concatenate([n.nonce(k, mu, it[0]), n.commit(k, mu, it)]) % Q
    def psi(n, k, s, mu, it, ct): return (n.xi(k, mu, it) + times(n.z, ct, n.scaled(s))) % Q      # the part of (psi, psi') that one piece gives
    def chi(n, k, W): return draw(k, n.z.trows * n.z.w, Q, ("chi", n.tag, W)).reshape(-1, n.z.trows, n.z.n)
    def lasting(n, k, W): return draw(k, n.z.trows * n.z.w, Q, ("K", n.tag, W)).reshape(-1, n.z.n, n.z.trows)
    def pad(n, k, mu, it, p, P, W): return draw(k, n.z.trows, Q, ("tag pad", n.tag, mu, it[0] if p in n.z.top else it, p, P, W))
    def keytags(n, P, W): return np.stack([(neg(x) % Q @ n.chi(n.seed[P], W)[p].T + n.lasting(n.seed[P], W)[p]) % Q for p, x in enumerate(n.scaled(n.piece[W]).reshape(-1, n.z.n))])
    def out(n, v, slack=0): return v.min() < n.z.low or v.max() + slack >= Q - n.z.low
    def high(n, ps, among=None): return next((p for p, v in zip(among or n.z.top, ps.reshape(-1, n.z.n)) if v.min() < n.z.high[0] or v.max() >= Q - n.z.high[1]), None)

    def low(n, ps, w1, ct, slack=0):
        """The first polynomial that fails (T1), "hints" if (T2) fails, or None. With slack, a test fails if it fails for a value from ps to ps + slack."""
        for p, v in zip(n.z.bottom, ps.reshape(-1, n.z.n)):
            if n.out(v, slack):
                return p
        Y, u = ps + w1 - 8 * G, FI.centre(times(n.z, ct, n.t0 % Q))
        return "hints" if (((Y + slack + 576) // 16 + u > G2) | (-((572 - Y) // 16) + u <= -G2)).sum() > n.z.omega else None

    def lows(n, ct, z): return (n.apply(z) - times(n.z, ct, (n.t1 << 13) % Q)) % Q
    def triple(n, ct, z, w1): return ct, z, (FI.high_bits(n.lows(ct, z)) != w1).astype(np.int64)

    def verify(n, M, sig):
        """At full size the stock verifier, and else the same tests on short polynomials."""
        ct, z, h = sig
        if np.abs(z).max() >= G1 - n.z.beta or h.sum() > n.z.omega:
            return False
        if n.z is FULL:
            from cryptography.exceptions import InvalidSignature
            from cryptography.hazmat.primitives.asymmetric import mldsa
            try:
                return mldsa.MLDSA65PublicKey.from_public_bytes(n.pk).verify(FI.sig_encode(ct, z, h.reshape(6, 256)), M) is None
            except InvalidSignature:
                return False
        r = n.lows(ct, z)
        r1 = FI.high_bits(r)
        return FI.challenge(n.mu(M), (r1 + h * np.where(FI.centre(r - r1 * 2 * G2) > 0, 1, -1)) % 16) == ct

    # values in the clear, from all seeds, for the judges
    def rounding(n, mu, nu): return (sum(index(n.nonce(k, mu, nu), 17) for k in n.seed.values()) + 1 >> 17) % 8

    def attempt(n, mu, it):
        """w1, the challenge, psi and the verdicts of the low and the high tests."""
        sh = n.shift(n.rounding(mu, it[0]))
        w1 = (index(sh, 15) + sum(index(n.commit(k, mu, it), 15) for k in n.seed.values()) + 2 >> 15) % 16
        ct = FI.challenge(mu, w1)
        ps = sum(n.psi(n.seed[j], n.piece[j], mu, it, ct) for j in FOUR) % Q
        return w1, ct, ps[:n.z.hi], n.low((sh + ps[n.z.hi:]) % Q, w1, ct), n.high(ps[:n.z.hi])

    def clear(n, M):
        """sig(mu)."""
        mu = n.mu(M)
        for nu in range(1024):
            it, (w1, ct, ps, _, high) = next((x, v) for a in range(1024) for x in [(nu, a)] for v in [n.attempt(mu, x)] if v[3] is None)
            if high is None:
                u, m = (sum(f(k) for k in n.seed.values()) for f in (lambda k: n.nonce(k, mu, nu) % 8, lambda k: n.masks(k, mu, it)[0]))
                return n.triple(ct, (ps + n.rounding(mu, nu) - u) // 8 - G - m, w1)

    # labels
    def first(n, st):
        r = st["roles"] if len(st["roles"]) == 3 or n.has("view fourth") else st["roles"][:3]
        return H("V0", n.tag, n.mu(st["M"]), st["kind"], st["plan"], st["items"], r if n.has("view roles") else None, st["split"] if n.has("view split") else None)

    def view(n, V, d, counted=lambda k: True):
        """The next view, over slots or over a flat list of hashes."""
        return H("V", n.tag, V, {k: v for k, v in d["slots"].items() if counted(k)} if n.has("slots") else {*d["slots"].values(), *d.get("more", ())})

    def stream(n, k, V, V0, r, count, size): return bits(count, size, k, n.tag, "adder", V if n.has("mask view") else (V0, r))
    def padlabel(n, V, V0, r): return V if n.has("pad view") else (V0, r)
    def prover(n, role, V, *more): return H("VP", n.tag, role if n.has("prover name") else None, V, more)
    def proofkey(n, key, role, VP): return key, n.tag, role if n.has("pad name") else None, VP      # the source of the pads and masks of a proof
    def salt(n, key, V0): return flow(32, key, n.tag, "salt", V0)
    def etaseed(n, k, V, V0): return flow(32, k, n.tag, "eta seed", V if n.has("seed view") else V0)
    def eta(n, seed, top, M): return list(bits(top, M, seed, n.tag, "eta"))
    def mackey(n, k, V, V0): return flow(8, n.etaseed(k, V, V0), "mac") if n.opened and not n.has("seed alone") else flow(8, k, n.tag, "mac", V)
    def fact(n, key, mu, f, *names): return flow(32, key, n.tag, "fact", mu, f, names)


class Member(Party):
    def __init__(s, n, j, corrupt=False):
        super().__init__(n, j, corrupt)
        s.j, s.seed, s.piece = j, {x: k for x, k in n.seed.items() if x != j}, {x: v for x, v in n.piece.items() if x != j}
        s.pair, s.ck, s.U = {x: n.pairs[frozenset((j, x))] for x in FOUR if x != j}, n.rng.bytes(32), {W: n.keytags(j, W) for W in FOUR if W != j}
        s.ok, s.run, s.seen, s.lie = set(), {}, {}, honest

    def keeps(s, rule): return s.net.has(rule) and not s.corrupt

    def ask(s, role, start=None, delivery=None):
        """A request that starts a session in a role, or brings the next delivery. None means that the party has finished."""
        try:
            if start is not None:
                s.run[role] = s.session(wire(start), role)
                return wire(next(s.run[role]))
            return wire(s.run[role].send(wire(delivery)))
        except StopIteration:
            return None
        except (Refused, *MALFORMED) as e:
            why = e.args[0] if isinstance(e, Refused) else "base: form"
            s.net.refused.append((s.name, "ask", why))
            return dict(stop=s.seen.pop("reason", why))

    def session(s, st, role):
        n, me, sd, z = s.net, s.j, s.seed, s.net.z
        if set(st) != {"M", "kind", "plan", "roles", "split", "items", "facts"} or (st["plan"], st["kind"]) not in PLANS:
            raise Refused("base: fields")
        kind, roles, split, items = (st[f] for f in ("kind", "roles", "split", "items"))
        mu, plan, two = n.mu(st["M"]), PLANS[st["plan"], kind], len(roles) == 4
        b, top, E, C = plan.b, plan.top, plan.E, z.hi if kind == "nonces" else z.w - z.hi

        def base(ok, why):
            if not ok and not s.corrupt:
                raise Refused("base: " + why)

        base(st["M"] in s.ok and len(roles) in (3, 4) and set(roles) <= set(FOUR) and roles[role] == me and (split is not None) == two, "session")
        base(all(type(x) is int for x in (*roles, *(items if kind == "nonces" else sum(items, ())), *sum(split or (), ()))), "numbers")
        s.need(three_roles=len(set(roles[:3])) == 3)
        nus = list(items) if kind == "nonces" else sorted({nu for nu, _ in items})
        on = {nu: [it for it in items if it[0] == nu] for nu in nus} if kind == "attempts" else {}
        base(items and rising(items) and 0 <= nus[0] and nus[-1] < 1024 and (len(items) <= 8 if kind == "nonces" else nus[-1] < nus[0] + 4), "list")
        base(all(len(v) <= 16 and 0 <= v[0][1] and v[-1][1] < 1024 for v in on.values()), "list")
        s.need(one_interval=all(v[-1][1] - v[0][1] == len(v) - 1 for v in on.values()))
        if two:
            words = set(range(C // n.word))
            base(len(split) == 2 and all(rising(S) and set(S) <= words for S in split), "split")
            s.need(four_roles=len(set(roles)) == 4, split_gap=set(split[0]) | set(split[1]) == words, split_once=not set(split[0]) & set(split[1]))
        D, E1, E2 = roles[:3]
        M, V0, other, dealers = C * len(items), n.first(st), 3 - role, (0, 3)[:1 + two]
        at = {d: np.array([C * x + n.word * w + c for x in range(len(items)) for w in S for c in range(n.word)], int) for d, S in zip(dealers, split)} if two else {0: np.arange(M)}
        cover = at[0] if two and not n.has("cover all") else np.arange(M)
        macs = {d: at[d] for d in dealers} if two and not n.has("mac alone") else {0: np.arange(M)}
        counted = lambda k: 3 not in k or n.has("slots second")
        V, rd = V0, 0
        s.seen.update(V=[V0], plan=plan, at=at)

        def talk(out, due, pub=None):
            nonlocal V, rd
            s.lie("reply", None, kind=kind, rd=rd, role=role)
            sent = {to: seal(n, s.pair[roles[to]], V, n.padlabel(V, V0, rd), me, roles[to], x) for to, x in out.items() if roles[to] in s.pair}
            for to, m in sent.items():
                if not s.corrupt and roles[to] != n.J:
                    n.pads.setdefault((n.padlabel(V, V0, rd), me, roles[to]), set()).add(m[0])
            d = yield dict(out=sent, pub=pub)
            base(all(typed(m, bytes, bytes) for m in d["inbox"].values()) and all(typed(k, int, int) and type(v) is bytes for k, v in d["slots"].items()), "form")
            mine = {(role, to): H(n.tag, m) for to, m in sent.items()} | {(f, role): H(n.tag, m) for f, m in d["inbox"].items()}
            if set(d["inbox"]) != set(due):
                raise Refused("base: due")
            if n.has("slots"):
                base(all(len(k) == 2 and k[0] != k[1] and set(k) <= set(range(len(roles))) for k in d["slots"]), "slots")
                s.need(slots=set(d) == {"inbox", "slots"} and {k: v for k, v in d["slots"].items() if role in k and counted(k)} == {k: v for k, v in mine.items() if counted(k)})
            else:
                base(set(mine.values()) <= {*d["slots"].values(), *d.get("more", ())}, "list of hashes")
            got = {}
            for f, m in d["inbox"].items():
                got[f] = seal(n, s.pair[roles[f]], V, n.padlabel(V, V0, rd), roles[f], me, m[0])[0]
                base(m[1] == flow(32, "link", s.pair[roles[f]], n.tag, V, roles[f], me, m[0]), "link")
            V, rd = n.view(V, d, counted), rd + 1
            s.seen["V"].append(V)
            return got

        def report(fs): return s.lie("report", [(f, n.fact(s.ck, mu, f), {x: n.fact(k, mu, f, me, x) for x, k in s.pair.items()}) for f in fs], kind=kind, mu=mu, key=s.ck)
        def draws(j, count): return list(n.stream(sd[j], V, V0, rd, count, M))
        def tables(*sides, on): return [lanes(x, on) for x in sides]
        def hashed(*x): return H("verdict", n.tag, x)

        idx = lambda j: planes(n.idx(sd[j], mu, kind, items), b + top)
        zero, polys = np.zeros(M, np.uint8), [(it, p) for it in items for p in z.bottom] + [(on[nu][0], p) for nu in on for p in z.top]
        if role in dealers:
            I, h, joined = {1: idx(E2), 2: idx(E1)}, {1: {}, 2: {}}, {}      # h[2] holds the halves of E_2 as this dealer sends them, and joined as E_2 joins those of both dealers
            times_dealt = sum(np.isin(np.arange(M), at[d]).astype(np.uint8) for d in dealers) & 1
            [plan.grow(t, ("k", 0), zero, I[e]) for t, e in ((h[1], 1), (h[2], 2), (joined, 2))]
            s.seen.update(h=h, I=I)
            for r in range(E + 1):
                ms, deals = [("m", o) for o in plan.opens[r]], plan.deals[r]
                A, B = draws(E2, len(ms) + len(deals)), draws(E1, len(ms))
                h[1].update(zip(ms, A)), h[2].update(zip(ms, B)), joined.update(zip(ms, B))
                for (x, y, w, l), v in zip(deals, A[len(ms):]):
                    plan.grow(h[2], x, (h[1][y[0]] ^ h[2][y[1]]) & (h[1][w[0]] ^ h[2][w[1]]) ^ (h[1][l] ^ h[2][l] if l else 0) ^ v, I[2])
                    plan.grow(h[1], x, v, I[1])
                for x, v in s.lie("halves", {x: h[2][x] for x, *_ in deals}, r=r).items():
                    plan.grow(h[2], x, v, I[2])
                    plan.grow(joined, x, v & times_dealt, I[2])
                yield from talk({2: s.lie("deal", join([h[2][x][at[role]] for x, *_ in deals]), r=r)}, ())
            ms = [("m", o) for o in plan.opens[E + 1]]
            eta = {e: n.eta(n.etaseed(sd[j], V, V0), top, M) if n.opened else draws(j, top) for e, j in ((1, E2), (2, E1))}
            h[1].update(zip(ms, eta[1])), joined.update(zip(ms, eta[2]))
            VP, ((U, _), (W, _)) = n.prover(role, V), (plan.dealer_side(e, h[e]) for e in (1, 2))
            coins, values = prove(*tables(U, W, on=at[role]), plan.shape["dealer"], n.salt(sd[E1], V0), VP, n.proofkey(sd[E2], role, VP), n.proofkey(sd[E1], role, VP))
            tag = {e: mac(n.mackey(sd[roles[e]], V, V0), join([p[macs[role]] for p in eta[e]])) if role in macs else None for e in (1, 2)}
            tags = lambda P, W: pack(*((n.chi(sd[P], W)[p] @ n.xi(sd[W], mu, it)[z.at([p])] + n.pad(sd[P], mu, it, p, P, W)) % Q for it, p in polys)) if on and role == 0 else b""
            got = yield from talk({1: text(coins, tag[1], tags(E1, E2)), 2: text(values.tobytes(), tag[2], tags(E2, E1))}, (1, 2) if role == 0 else ())
            if role == 0:
                pairs = {}
                for e, t, j in ((1, h[1], E2), (2, s.lie("joined", joined), E1)):
                    VP, coins = parse(got[e])
                    pairs[3 - e] = text(first(*tables(*plan.halves_side(t), on=cover), plan.shape["evaluator"], coins, n.proofkey(sd[j], e, VP)), hashed(VP, coins))
                yield from talk(pairs, ())
            return

        # an evaluator: facts, and the public summand r
        g, sh, outside = {}, {}, [j for j in FOUR if j not in (E1, E2)]
        if kind == "attempts":
            given = {f: p for f, p in st["facts"].get(role, ())}
            for f, (how, p) in given.items():
                base(is_fact(f), "fact")
                if how == "cookie":
                    base(p == n.fact(s.ck, mu, f), "fact")
                    continue
                base(how == "macs" and p and all(type(x) is int and x in s.pair and t == n.fact(s.pair[x], mu, f, x, me) for x, t in p), "fact")
                who = [x for x, _ in p]
                if two:
                    s.need(fact_count=len(who) == 2, fact_distinct=rising(who))
                else:
                    base(len(who) == 2 and rising(who), "fact")
                    s.need(facts_members=set(who) <= set(roles))
            for nu in nus:
                f = next((f for f in given if f[:2] == ("g", nu)), None)
                if f is None:
                    raise Refused("base: fact")
                g[nu] = unpack(f[2], z.hi)
                sh[nu] = n.shift(g[nu])
            s.need(facts_below=all(("low", nu, a) in given for nu in nus for a in range(on[nu][0][1])), nonces_below=all(("high", nu) in given for nu in range(nus[0])),
                   nonces_between=all(("high", nu) in given for nu in range(nus[0], nus[-1]) if nu not in nus))
            shift = np.concatenate([sh[nu] for nu, _ in items])
            X = {j: n.summand(sd[j], mu, kind, items) for j in outside}
            r = (index(shift, b) + sum(index(v, b) for v in X.values()) if n.has("shift apart") else sum(index((v + shift * (j == D)) % (16 * Q), b) for j, v in X.items())) + 2
        else:
            r = sum(n.idx(sd[j], mu, kind, items) for j in outside) + 1
        own = roles[other]
        I, h, sent, e, said, heard = idx(own), {}, {d: {} for d in dealers}, {}, {}, {}
        [plan.grow(t, ("k", 0), zero, I) for t in (h, *sent.values())]
        s.seen.update(h=h, e=e, said=said, heard=heard, r=r, I=I, sent=sent)
        for i in range(E + 1):
            os, deals = plan.opens[i], plan.deals[i]
            A = draws(own, len(os) + (len(deals) if role == 1 else 0))
            [t.update(zip([("m", o) for o in os], A)) for t in (h, *sent.values())]
            said.update(s.lie("share", {o: plan.share(role, o, h, r, e) for o in os}, i=i))
            if role == 1:
                [plan.grow(h, x, v, I) for (x, *_), v in zip(deals, A[len(os):])]
            got = yield from talk({other: join([said[o] for o in os])} if i else {}, ((other,) if i else ()) + (dealers if role == 2 else ()))
            if role == 2:
                for d in dealers:
                    want = (len(deals) * len(at[d]) + 7) // 8
                    s.need(count_halves=len(got[d]) == want) if two else base(len(got[d]) == want, "length")
                    for (x, *_), p in zip(deals, read((got[d] + bytes(want))[:want], len(deals), len(at[d]))):
                        v = zero.copy()
                        v[at[d]] = p
                        plan.grow(sent[d], x, v, I)
                [plan.grow(h, x, functools.reduce(np.bitwise_xor, [sent[d][x] for d in dealers]), I) for x, *_ in deals]
            if i:
                base(len(got[other]) == (len(os) * M + 7) // 8, "length")
                heard.update(zip(os, read(got[other], len(os), M)))
                e.update({o: said[o] ^ heard[o] for o in os})
        os = plan.opens[E + 1]
        seed = n.etaseed(sd[own], V, V0) if n.opened else None
        eta = n.eta(seed, top, M) if n.opened else draws(own, top)
        h.update(zip([("m", o) for o in os], eta))
        said.update(s.lie("top", {o: plan.share(role, o, h, r, e) for o in os}))
        last, salt, key, Vp = join([said[o] for o in os]), n.salt(s.pair[own], V0), n.mackey(sd[own], V, V0), V
        VP = n.prover(role, V, salt, last)
        coins, values = prove(*tables(plan.halves_side(h)[0], plan.public_side(role, said, r, e)[0], on=cover), plan.shape["evaluator"], salt, VP, n.proofkey(sd[own], role, VP), n.proofkey(s.pair[own], role, VP))
        got = yield from talk({other: last + values.tobytes(), 0: text(VP, coins)}, dealers + (other,))
        base(len(got[other]) >= len(last), "length")
        heard.update(zip(os, read(got[other][:len(last)], top, M)))
        given, VQ = {d: parse(got[d]) for d in dealers}, n.prover(other, Vp, salt, got[other][:len(last)])
        theirs = second(*tables(*plan.public_side(other, heard, r, e), on=cover), plan.shape["evaluator"], salt, VQ, got[other][len(last):], n.proofkey(s.pair[own], other, VQ))
        pairs = {}
        for d in dealers:
            VD, side = n.prover(d, Vp), tables(*plan.dealer_side(role, h if role == 1 else sent[d]), on=at[d])
            if role == 1:
                pairs[d] = first(*side, plan.shape["dealer"], given[d][0], n.proofkey(sd[own], d, VD)), hashed(given[d][0])
            else:
                p, c = second(*side, plan.shape["dealer"], n.salt(sd[own], V0), VD, given[d][0], n.proofkey(sd[own], d, VD))
                pairs[d] = p, hashed(c)
        s.seen.update(given=given, Vp=Vp, eta=eta)
        got = yield from talk({other: text(pairs)}, (0, other))
        (p, x), (ps,) = parse(got[0]), parse(got[other])
        tests = [("evaluator", None, x == hashed(VQ, theirs[1]) and agree(p, theirs[0]))]
        tests += [("dealer", "second proof" if d else None, d in ps and ps[d][1] == pairs[d][1] and agree(ps[d][0], pairs[d][0])) for d in dealers]
        for why, rule, ok in tests:
            if s.keeps("check") and (rule is None or s.keeps(rule)) and not ok:
                s.seen["reason"] = "proof" if n.has("one reason") else why
                raise Refused(rule or "check")
        show, tags = s.lie("unmask", (seed if n.opened else join(eta), [given[d][1] for d in macs]), top=top, M=M)
        unfold = lambda x: n.eta(x, top, M) if n.opened else read(x, top, M)
        x, tags = parse((yield from talk({other: text(show, tags)}, (other,)))[other])
        base(len(x) == (32 if n.opened else len(last)), "length")
        s.seen["opened"], eo = x, unfold(x)
        s.need(eta_mac=lambda: tags == [mac(key, join([p[v] for p in eo])) for v in macs.values()])
        w = ((number([said[o] ^ heard[o] ^ u ^ v for o, u, v in zip(os, unfold(show), eo)]) + (r >> b)) % (1 << top)).reshape(len(items), C)
        s.seen["w"] = w
        if kind == "nonces":
            yield from talk({}, (), dict(facts=report([("g", nu, pack(v)) for nu, v in zip(items, w)])))
            return
        yield from s.responses(st, role, mu, on, g, sh, dict(zip(items, w)), dict(zip(polys, unpack(given[0][2], len(polys) * z.trows).reshape(len(polys), -1))), talk, report, base)

    def responses(s, st, role, mu, on, g, sh, w1, tag, talk, report, base):
        """Steps 6 to 9."""
        n, me, sd, z, items = s.net, s.j, s.seed, s.net.z, st["items"]
        you, ct = st["roles"][3 - role], {it: FI.challenge(mu, v) for it, v in w1.items()}
        part = lambda j, it: n.psi(sd[j], s.piece[j], mu, it, ct[it])
        name = lambda it, p: (on[it[0]][0] if p in z.top else it, p)

        def show(it, ps): return pack(part(you, it)[z.at(ps)], sum(tag[name(it, p)] + ball(z, ct[it]) % Q @ s.U[you][p] for p in ps) % Q)
        def rest(it): return pack(n.nonce(sd[you], mu, it[0]) % 8, n.masks(sd[you], mu, it)[0] + 126)

        def take(it, ps, box):
            v = unpack(box, len(ps) * z.n + z.trows)
            val = v[:-z.trows]
            want = sum(n.chi(sd[you], me)[p] @ x % Q + n.pad(sd[you], mu, it, p, you, me) + ball(z, ct[it]) % Q @ n.lasting(sd[you], me)[p] for p, x in zip(ps, val.reshape(-1, z.n)))
            base((v[-z.trows:] == want % Q).all(), "tag")
            s.seen.setdefault("shown", []).extend((mu, it, p, x, ct[it]) for p, x in zip(ps, val.reshape(-1, z.n)))
            return (val + (sum(part(j, it) for j in sd) + np.concatenate([np.zeros(z.hi, np.int64), sh[it[0]]]))[z.at(ps)]) % Q

        facts, slack = [], 0 if n.has("whole low part") else 127      # the other form sends the top 16 bits of the low part in step 6, with no tag
        if role == 2:
            rough = lambda it, ps, v: (v - (part(you, it)[z.at(ps)] & slack)) % Q
            yield from talk({1: text(*s.lie("six", [pack(part(you, it)[z.hi:] >> 7) if slack else show(it, z.bottom) for it in items]))}, ())      # step 6
            (entries,), o, free, used = parse((yield from talk({}, (1,)))[1]), [], True, 0
            for nu in on:      # step 8
                failed = passed = False
                for it in on[nu]:
                    if passed and s.keeps("one answer"):
                        break
                    if not passed:
                        s.need(entry_each=it in entries)
                    if it not in entries:
                        continue
                    (ps, box), used = entries[it], used + 1
                    base(typed(ps, *[int] * len(ps)) and (ps in (z.bottom, z.bottom + z.top) or len(ps) == 1 and ps[0] in z.bottom), "form")
                    v = take(it, ps, box)
                    if ps != z.bottom + z.top:
                        base(n.low(rough(it, ps, v), w1[it], ct[it], slack) is not None if ps == z.bottom else n.out(rough(it, ps, v), slack), "claim")
                        facts.append(("low",) + it)
                        continue
                    base(n.low(rough(it, z.bottom, v[:-z.hi]), w1[it], ct[it], slack) is None, "claim")
                    passed, p = True, n.high(v[-z.hi:])
                    s.seen.update({("passed", mu, nu): (it, p), "low part": v[:-z.hi]})
                    if p is not None:
                        o.append((it, (p,), show(it, (p,)), None))
                        facts.append(("high", nu))
                        failed = True
                    elif free or not s.corrupt and not n.has("lower at E2"):
                        o.append((it, z.top, show(it, z.top), rest(it)))
                free = free and failed
            s.need(one_answer=used == len(entries))
            yield from talk({1: text(s.lie("eight", o, release=lambda it: (it, z.top, show(it, z.top), rest(it))))}, (), dict(facts=report(facts)))
            return
        boxes, o, passed = parse((yield from talk({}, (2,)))[2]), {}, {}
        base(len(boxes) == len(items), "length")
        tops = lambda it, x: ((unpack(x, z.w - z.hi) << 7) + sum(part(j, it)[z.hi:] for j in sd) + sh[it[0]]) % Q
        verdict = {it: n.low(tops(it, x) if slack else take(it, z.bottom, x), w1[it], ct[it], slack) for it, x in zip(items, boxes)}
        s.seen["verdict"] = verdict
        for it, p in verdict.items():      # step 7
            if it[0] not in passed:
                ps = z.bottom + z.top if p is None else z.bottom if p == "hints" else (p,)
                o[it] = (ps, show(it, ps))
                passed.update({it[0]: it}) if p is None else facts.append(("low",) + it)
        yield from talk({2: text(s.lie("seven", o, verdict=verdict, entry=lambda it: (z.bottom + z.top, show(it, z.bottom + z.top))))}, (), dict(facts=report(facts)))
        (o,), free, facts, sig = parse((yield from talk({}, (2,)))[2]), True, [], None
        base(rising([x[0][0] for x in o]) and all(typed(x[0], int, int) and x[0] in items and typed(x[1], *[int] * len(x[1])) for x in o), "form")
        for nu in on:      # step 9
            mine = [x for x in o if x[0][0] == nu]
            if not mine:
                s.need(last_entry=not free or nu not in passed)
                free = False
            for it, ps, box, more in mine:
                s.need(opened_only=passed.get(nu) == it)
                if more is None:
                    base(len(ps) == 1 and ps[0] in z.top and n.high(take(it, ps, box), ps) is not None, "claim")
                    facts.append(("high", nu))
                    continue
                s.need(lower_at_E1=free)
                base(ps == z.top and sig is None, "form")
                v, (u, m) = take(it, ps, box), unpack(more, 2 * z.hi).reshape(2, -1) - np.array([[0], [126]])
                base(u.max() < 8 and m.max() < 126, "range")
                u = u + sum(n.nonce(k, mu, nu) % 8 for k in sd.values())
                base(n.high(v) is None and not ((v + g[nu] - u) % 8).any(), "claim")
                sig, free = n.triple(ct[it], (v + g[nu] - u) // 8 - G - m - sum(n.masks(k, mu, it)[0] for k in sd.values()), w1[it]), False
                base(n.verify(st["M"], sig), "verify")
                s.seen.setdefault("sigs", []).append(sig)
        yield from talk({}, (), dict(facts=report(facts), sig=s.lie("sig", sig)))


ORDER = ((0, 1, 2), (3, 0, 1), (2, 3, 0), (1, 2, 3))


class Lead:
    """The coordinator. run carries one session, and drive follows the rules of an honest coordinator. Plays of a lying coordinator call run with lists and facts of their own."""

    def __init__(L, n, J=None, plan="turn"):
        n.J, L.n, L.ps, L.jar, L.plan, L.sessions = J, n, [Member(n, j, j == J) for j in FOUR], {}, plan, 0

    def word(L):
        """A message that all parties approve."""
        M = L.n.rng.bytes(16)
        [p.ok.add(M) for p in L.ps]
        return M

    def proof(L, M, f, p, roles):
        """The cookie of party p on fact f, or two MACs for it, or None if the fact does not count for p."""
        by = L.jar.get((M, f), {})
        who = [x for x in by if x != p and (x in roles or not L.n.has("pick members"))][:2]
        return ("cookie", by[p][0]) if p in by else ("macs", [(x, by[x][1][p]) for x in sorted(who)]) if len(who) == 2 else None

    def rounding(L, M, nu, p, roles):
        """A value of g with its proof."""
        fs = [f for m, f in L.jar if m == M and f[:2] == ("g", nu)]
        f = next((f for f in fs if L.proof(M, f, p, roles)), None)
        return f and (f if L.n.has("value members") else fs[0], L.proof(M, f, p, roles))

    def facts(L, M, roles, items):
        nus = sorted({nu for nu, _ in items})
        want = [("low", nu, a) for nu in nus for a in range(min(y for x, y in items if x == nu))] + [("high", nu) for nu in range(nus[-1]) if nu not in nus]
        return {e: [x for x in [L.rounding(M, nu, roles[e], roles) for nu in nus] + [(f, L.proof(M, f, roles[e], roles)) for f in want] if x and x[1]] for e in (1, 2)}

    def run(L, M, kind, roles, items, split=None, upto=99, facts=None, file=True, edit=lambda r, x, d: d):
        """Gives the ciphertexts of each round, the reported facts and the reasons of stops by role, and a signature. edit may change a delivery."""
        st = dict(M=M, kind=kind, plan=L.plan, roles=roles, split=split, items=items, facts=facts or (L.facts(M, roles, items) if kind == "attempts" else {}))
        last, log, told, stops, sig = {x: L.ps[j].ask(x, start=st) for x, j in enumerate(roles)}, [], {}, {}, None
        L.sessions += 1
        for r in range(upto + 1):
            stops.update({x: a["stop"] for x, a in last.items() if a and "stop" in a})
            live = {x: a for x, a in last.items() if a and "stop" not in a}
            if not live:
                break
            log.append({(x, y): m for x, a in live.items() for y, m in a["out"].items()})
            for x, a in live.items():
                sig = sig or next((y for y in [(a["pub"] or {}).get("sig")] if typed(y, bytes, np.ndarray, np.ndarray)), None)
                for f, cookie, macs in (y for y in (a["pub"] or {}).get("facts", ()) if L.formed(roles[x], *y)):
                    told.setdefault(x, []).append(f)
                    file and L.jar.setdefault((M, f), {}).setdefault(roles[x], (cookie, macs))
            if r < upto:
                last = {x: L.ps[roles[x]].ask(x, delivery=edit(r, x, dict(inbox={f: m for (f, y), m in log[-1].items() if y == x}, slots={k: H(L.n.tag, m) for k, m in log[-1].items()}))) for x in live}
        return log, told, stops, sig

    def formed(L, j, f, cookie, macs): return is_fact(f) and (f[0] != "g" or len(f[2]) == 3 * L.n.z.hi) and set(macs) == set(FOUR) - {j}

    def valid(L, M, sig):
        try:
            return L.n.verify(M, sig)
        except MALFORMED:
            return False

    def drive(L, M, order=ORDER, sweeps=3, span=4, live=2, patience=6):
        """Gives the signature, or "struck" if each triple failed in each sweep, or "stalled" after patience sessions in a row with no failure and no new fact."""
        counts = lambda f, roles: all(L.proof(M, f, roles[e], roles) for e in (1, 2))
        held = lambda roles: sum(m == M and counts(f, roles) for m, f in L.jar)
        for roles in list(order) * sweeps:
            idle = 0
            while True:
                nus = [nu for nu in range(60) if not counts(("high", nu), roles)]
                nus = [nu for nu in nus if nu < nus[0] + live]
                fresh = tuple(nu for nu in nus if not all(L.rounding(M, nu, roles[e], roles) for e in (1, 2)))
                items = fresh or tuple((nu, a + i) for nu in nus for a in [next(a for a in range(999) if not counts(("low", nu, a), roles))] for i in range(span))
                had = held(roles)
                _, _, stops, sig = L.run(M, "nonces" if fresh else "attempts", roles, items)
                if sig and L.valid(M, sig):
                    return sig
                idle = (idle + 1) * (held(roles) == had)
                if stops or idle and L.n.has("progress"):
                    break
                if idle == patience:
                    return "stalled"
        return "struck"
