"""The adversary of dispersed_inputs.py. It reads messages, the state of the corrupt parties and the ideal evaluation, and nothing else.
Only the last line of a play compares what it found with the true key."""
from _dispersed_inputs import *

M1, M2 = b"\0\0pay one", b"\0\3ctxpay two"


def solve(rows, P):
    """Rows are coefficients with a right side. Gives the unknowns that the rows fix."""
    rows, n, r, out = [[x % P for x in row] for row in rows], len(rows[0]) - 1, 0, {}
    for c in range(n):
        p = next((t for t in range(r, len(rows)) if rows[t][c]), None)
        if p is not None:
            rows[r], rows[p] = rows[p], rows[r]
            rows[r] = [x * pow(rows[r][c], -1, P) % P for x in rows[r]]
            rows = [row if t == r or not row[c] else [(x - row[c] * y) % P for x, y in zip(row, rows[r])] for t, row in enumerate(rows)]
            r += 1
    for row in rows[:r]:
        lead = [c for c in range(n) if row[c]]
        out |= {lead[0]: row[-1]} if len(lead) == 1 else {}
    return out


class Com:
    """A committee with the corrupt set C. With apart, the approvers are a second committee of this size, with the corrupt set Ca. With made, a protocol makes the key."""

    def __init__(c, net, N=7, f=2, T=3, C=(1, 2), apart=0, Ca=(), deal=True, made=False, **kw):
        c.net, c.C, c.p = net, tuple(C), {i: Node(net, corrupt=i in C) for i in range(1, N + 1)}
        c.a, c.apart = {i: Light(net, corrupt=i in Ca) for i in range(1, apart + 1)} or c.p, apart
        c.dealer = Dealer(net, None, {p.id: p for p in (*c.p.values(), *c.a.values())})
        c.want = c.dealer.want = values([p.id for p in c.p.values()], f, T, approvers=tuple(p.id for p in c.a.values()) if apart else None,
                                        origin=("protocol", 0) if made else ("dealer", c.dealer.id, 0), **kw)
        c.good, net.peers = [i for i in c.p if i not in C], {i: p.ek for i, p in c.p.items()}
        for p in (*c.p.values(), *c.a.values()):
            p.want, p.build = c.want, CIRCUIT[c.want["variant"]]
        c.up(c.dealer.hand(**c.said()) if deal and not made else None)

    def said(c): return dict(said=[p.announce(None, None, c.want) for p in c.p.values()]) if c.want["moves"] else {}

    def up(c, pub, who=None):
        c.pub, c.ok, c.name = pub, False, None
        if pub:
            c.name, c.v, c.P, c.k = c.net.name(pub), pub["values"], pub["values"]["P"], c.net.true[c.net.name(pub)]
            c.E, c.chain, c.sigs = getattr(c, "E", c.v["err"]), getattr(c, "chain", [pub]), getattr(c, "sigs", [])      # the errors of the set-up, and the outputs since
            c.ok = all([c.p[i].load(name=c.name, pub=pub) for i in who or c.p])
        return c.ok

    def generate(c, v=None, string=None, members=None, build=None, only=None):
        who = [c.p[i] for i in members or c.p] + list(c.a.values()) * bool(c.apart)
        [p.join(values=v or c.want, string=string or p.string, members=tuple(q.id for q in who), build=build or p.build, **c.said()) for p in who]
        return c.up(c.net.F0(who, only and [c.p[i] for i in only]), only or members)

    def reports(c): return [(i, r) for i, p in enumerate([*c.p.values(), *c.a.values()][:len(both(c.v))], 1) for r in [p.report(name=c.name)] if r]

    def second(c, who):
        """A second dealer, which the callers of these parties admit with the same values beside its own origin. Gives it and its links."""
        z = Dealer(c.net, None, {c.p[i].id: c.p[i] for i in c.p})
        z.want = c.want | dict(origin=("dealer", z.id, 0))
        for i in who:
            c.p[i].others[z.want["origin"]] = z.want, c.net.rng.bytes(32)
        return z

    def at(c, i): return node(c.v, i)
    def rec(c, i): return c.p[i].disk[c.name]
    def mu(c, M): return rep(rep(c.pub["pk"], b""), M)
    def yes(c, who, M, S=None): [c.a[i].yes.add((c.name, M, S)) for i in who]
    def req(c, M, g=1, S=None, **more): return dict(name=c.name, M=M, g=g, J=list(range(c.v["formats"][g]["n"]))) | ({"S": S} if S else {}) | more
    def ask(c, i, M, g=1, S=None, **more): return c.p[i].answer(**c.req(M, g, S, **more))
    def vecs(c, M, g=1, S=None, build=None, pub=None, T=None, tokens=None): return c.net.evaluate(build or CIRCUIT[c.v["variant"]], pub or c.pub, c.mu(M), S, T or c.v["T"], tokens, g, c.v["formats"][g])
    def lift(c, y, g=1, b=None): return {nu: (2 * c.P * u + 2 ** b) >> b + 1 for b in [b or c.v["formats"][g]["b"]] for nu, u in y.items()}
    def own(c, M, S=None): return {i: c.net.tok(c.rec(i)["K"], c.mu(M), S) for i in c.C if not S or i in S}      # tokens of the cheaters

    def cheat(c, i, vecs):
        """What a cheater computes from its share at g = 1, on any vectors."""
        b = c.v["formats"][1]["b"]
        return {nu: (2 ** (b + 1) * dot(w[0], c.rec(i)["shares"][0], c.P) + c.P) // (2 * c.P) % 2 ** b for nu, w in enumerate(vecs)}

    def out(c, M, who, g=1, S=None, beside=None, **more):
        """The output of the circuit from the answers of who, and of the cheaters on the vectors beside."""
        ys = {i: c.ask(i, M, g, S, **more) for i in who} | ({i: c.cheat(i, beside) for i in c.C} if beside else {})
        try:
            return None if None in ys.values() else words(c.v, g, ys, more.get("subsets"))
        except ValueError:      # a system that cannot be solved
            return None

    def tokens(c, who, M, S=None, **more): return {i: c.a[i].token(**dict(name=c.name, M=M) | ({"S": S} if S else {}) | more) for i in who}
    def signs(c, M, out, tokens=None, T=None): return bool(out) and None not in (tokens or {}).values() and verify(c.pub["pk"], M, unwrap(c.v, c.mu(M), out, tokens or {}, T))

    def run(c, M, who, givers, g=1, S=None, **more):
        c.yes(givers, M, S)
        return c.ok and c.signs(M, c.out(M, who, g, S, **more), c.tokens(givers, M, S))

    # ---- roads to the key ----
    def form(c, i):
        """The first share of party i as (coefficient of the key, known vector)."""
        return gap(0, [c.at(x) for x in c.C], c.at(i)), interp({c.at(x): c.rec(x)["shares"][0] for x in c.C}, c.at(i), c.P)

    def from_share(c, i, share):
        t, u = c.form(i)
        return bool(share) and [(x - y) * pow(t, -1, c.P) % c.P for x, y in zip(share, u)] == c.k

    def exact(c, i, rows): return c.from_share(i, [x for _, x in sorted(solve(rows, c.P).items())] if len(solve(rows, c.P)) == DIM else None)

    def fit(c, M, g, seen, clean=None, room=1, S=None):
        """seen yields (lifted values, forms by place, place whose error is read). Errors that do not fit are struck out. Three known errors give the key."""
        x, P, E, vecs = c.v["formats"][g], c.P, c.E, c.vecs(M, g, S)
        clean = clean or c.out(M, c.good[:low(c.v) + 1], 1, S)
        if not clean:
            return False
        bar, left, tol = scales(clean, c.v, g, x), {}, room * (x["flood"] + (P >> x["b"]) + 2 ** 60)
        for y, forms, t in seen:
            for nu in list(y or ())[:3]:
                r = y[nu] - sum(u * bar[nu][j] + dot(vecs[nu][j], w, P) for j, (u, w) in forms.items())
                left[nu, t] = [e for e in left.get((nu, t), range(-E, E + 1)) if min((r - forms[t][0] * e) % P, (forms[t][0] * e - r) % P) <= tol]
            known = [vecs[nu][j][:-1] + [bar[nu][j] + e[0] - vecs[nu][j][-1]] for (nu, j), e in left.items() if len(e) == 1]
            if len(known) >= 3:
                return [*solve(known, P).values(), 1] == c.k
        return False

    # ---- runs of further sharings ----
    def desc(c, A, number=0, kind="rows", gmax=None):
        D = (c.name, number, gmax or c.v["gmax"], tuple(A), kind)
        [p.yes.add((c.name, "run", D)) for p in c.p.values()]
        return D

    def deals(c, D, who=None, **more): return {d: c.p[d].deal(D=D, **more) for d in who or D[3]}
    def mail(c, sent, i): return {d: out[i, c.at(i)] for d, out in sent.items() if out and d != i}
    def read(c, D, d, i, j, box, n=DIM, key=None): return unseal(c.net, key or c.rec(i)["pairs"][d], c.p[i].dk, c.v, D, d, i, j, box, n)      # i is a cheater, or the key has shown

    def extend(c, A, number=0):
        D = c.desc(A, number)
        sent = c.deals(D)
        return D, sent, all([p.receive(D=D, deals=c.mail(sent, i)) for i, p in c.p.items()])

    def piece(c, d, A):
        t, u = c.form(d)
        w = pow(prod(c.at(d) - c.at(k) for k in A if k != d), -1, c.P)
        return t * w % c.P, [x * w % c.P for x in u]

    def version(c, D, d, sent, j, i):
        """The form of the deal of honest d toward the node of i, from its deals to the cheaters."""
        (t, u), X, P = c.piece(d, D[3]), [c.at(x) for x in c.C], c.P
        w = interp({c.at(x): c.read(D, d, x, j, sent[x, c.at(x)][j]) for x in c.C}, c.at(i), P)
        return t * gap(j, X, c.at(i)) % P, [(a * gap(j, X, c.at(i)) + b) % P for a, b in zip(u, w)]

    def forged(c, D, d, i, y=(0,) * DIM, key=None):
        """Deals of a cheater, or of the network where no pair key is read."""
        return {j: seal(c.net, key or c.rec(d)["pairs"][i] if d in c.C else key, c.p[i].ek, D, d, i, j, pack(y, c.P), c.net.rng.bytes(32)) for j in range(D[4] == "rows", D[2])}

    def from_piece(c, d, A, y):
        t, u = c.piece(d, A)
        return [(a - b) * pow(t, -1, c.P) % c.P for a, b in zip(y, u)] == c.k


def plus(P, *forms): return sum(t for t, _ in forms) % P, [sum(x) % P for x in zip(*(u for _, u in forms))]
def times(P, a, form): return a * form[0] % P, [a * x % P for x in form[1]]
