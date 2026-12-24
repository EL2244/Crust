"""The coordinator and the receivers of votes for freshet_variants_inputs.py. Run carries messages and tests nothing. Lead is honest."""
import itertools

import numpy as np

from _freshet_variants_dealing import count, nu_of, slots
from _freshet_variants_party import Outsider, Reader, Voter, message, view_of
from _freshet_variants_values import fit, fold
from _inputs_kit import H, xor


def values(N, variant, **more):
    wide = variant in ("four", "pairs")
    return dict(N=N, variant=variant, form="front", domain=b"toy", ws=(90.5, 40.5), wy=(11314, 3030) if wide else (8000, 2142), bw=14 if wide else 13, R=42000, ny=2, xy=1, xs=1, L=4, ell=1, bounds=(7, 1.12)) | more


def terms(views=2, **more): return dict(chain=1, epoch=1, first=1, views=views, span=views, block=views) | more


class Run(Reader):
    """One session. twist maps a step to a function that changes the replies of cheaters. lost maps a step to parties whose request does not arrive."""

    def __init__(s, net, par, C=(), t=None, pars={}, places=None):
        super().__init__(net, "lead")
        N = par["N"]
        s.par, s.N, s.f, s.C, s.twist, s.lost, s.named, s.terms, s.seen = par, N, (N - 1) // 3, sorted(C), {}, {}, set(), t or terms(), {}
        s.nu, s.rho, s.all = nu_of(par, s.f), s.G("rho", par["domain"]), list(range(1, N + 1))
        s.T, s.D, s.e = N - s.f, s.f + 1, s.f + s.nu - 1
        s.p = places or {i: Voter(net, i, pars.get(i, par), i in C) for i in s.all}
        s.good, s.keys = [i for i in s.all if i not in C], [s.p[i].vk for i in s.all]
        s.heard, s.states, s.torn, s.vouches = [], {}, {}, {}      # replies of honest parties, states that were read, and what a fault left in a store
        net.start(s.rho)
        for name, empty in (("cast", {}), ("log", [])):
            vars(net).setdefault(name, empty)
        for x in s.p.values():
            x.begin(s.keys, s.terms)

    def ask(s, name, who=None, each=None, **msg):
        out = {}
        for l in s.all if who is None else who:
            try:
                m = msg | (each(l) if each else {})
                r = None if l in s.lost.get(name, ()) else getattr(s.p[l], name)(**s.net.show(m))
            except (KeyError, IndexError, AttributeError, TypeError):
                if l not in s.C:
                    raise
                r = None      # a cheater skips the tests, and has no value to send
            r = s.twist[name](l, r) if l in s.C and name in s.twist and r is not None else r
            if r is not None:
                out[l] = s.net.show(r)
                s.heard += [] if l in s.C else [(name, l, m, r, s.p[l].par)]      # the values of a build are public
        return out

    def echo(s, kind, *a, **msg): got = s.ask(kind, *a, **msg); s.seen.setdefault(kind, {}).update(got); return got

    def to(s, kind, digest):
        """The tags made for each party. Cheaters tag the digest that this party holds."""
        def each(l):
            d = getattr(s.p[l], digest, None)
            return dict(tags={i: t[l] for i, t in s.seen.get(kind, {}).items() if l in t} | ({c: s.p[c].tags(d)[l] for c in s.C if c != l and l in getattr(s.p[c], "out", {})} if d else {}))
        return each

    def low(s, got): who = sorted(got)[:s.D]; return s.net.move(who, [0], [got[l] for l in who])[0]

    def fitting(s, l, lives, joins):
        """The joins that pass under the build of party l."""
        x = Reader(s.net, "lead")
        x.par, x.keys = s.p[l].par, s.keys
        sid = x.G("session", x.G("rho", x.par["domain"]), x.list_id(s.keys), lives, s.terms)
        return {i: j for i, j in joins.items() if i != l and x.valid(i, j["sig"], "join", sid, i, j["keys"])}

    def deal(s, out=()):
        """Rounds 1 to 5. The parties of out get no request from round 5 on."""
        lives = s.ask("hello")
        lives = [lives.get(i) for i in s.all]
        joins = s.ask("join", lives=lives)
        s.front = s.ask("deal", joins, lambda l: dict(joins=s.fitting(l, lives, joins)))
        found = s.ask("check", s.front, lambda l: dict(fronts={i: (d["head"], d["seal"], d["cm"], d["parcels"][l]) for i, d in s.front.items() if i != l and l in d["parcels"]}))
        s.kept = {c: dict(s.p[c].pts) for c in s.C if c in found}      # cheaters erase nothing
        s.lid, s.here, salt = s.list_id(s.keys), [l for l in s.front if l not in out], s.fresh()
        s.dealers, s.sid = [i for i in sorted(s.front) if all(i in found[l] for l in s.here)], s.G("session", s.rho, s.lid, lives, s.terms)
        s.deal_ = s.G("deal", s.sid, salt, s.dealers, [H(s.front[i]["head"]) for i in s.dealers])
        s.echo("echo_deal", s.here, salt=salt, dealers=s.dealers)
        s.lots = {i: s.sort(s.deal_, i) for i in s.dealers}

    def spares(s):
        s.six, s.passing = s.ask("spares", s.here, s.to("echo_deal", "deal_")), s.dealers
        s.ask("columns", [l for l in s.six if l not in s.dealers[:s.T]], lambda l: dict(got={i: r["columns"][l] for i, r in s.six.items() if l in r["columns"]}))

    def laid(s, P):
        """Makers, sums of key bodies and the digest of the plan for this order."""
        K = sorted(P[:s.D])
        total = [sum(s.front[i]["back"][s.lots[i]["key"][k]] for i in K) % s.net.m for k in range(count(s.terms))]
        return K, total, s.G("plan", s.deal_, total, K, P)

    def plan(s, P=None, who=None):
        s.P = s.net.rng.permutation(s.passing).tolist() if P is None else P
        (s.K, s.total, s.plan_), s.void, s.ld = s.laid(s.P), [], None
        s.echo("echo_plan", who or s.here, total=s.total, K=s.K, P=s.P)
        s.g, s.two = s.pairs(s.plan_, s.P)

    def test(s, who=None, each=lambda l: {}, **msg): s.eight = s.ask("test", who or s.here, lambda l: s.to("echo_plan", "plan")(l) | each(l), **msg)

    def listing(s, void=None, who=None):
        s.void, salt = s.void if void is None else void, s.fresh()
        s.ld = s.G("void", s.plan_ if s.rule("list names plan") else None, s.void, salt)
        s.echo("echo_list", who or s.here, void=s.void, salt=salt)

    def open(s, who=None, **msg): s.ten = s.ask("open", who or s.here, s.to(*(("echo_list", "ld") if s.par["variant"] == "pairs" else ("echo_plan", "plan"))), **msg)

    def images(s):
        net, m = s.net, 1 << s.par["bw"]
        master = {i: s.low({l: r["master"][i] for l, r in s.ten.items()}) for i in s.P}
        bare = {(i, a): (v[0] - net.pad(m, s.sid, i, a, xor(v[1], s.G("listed", s.sid, i, a, master[i], size=48)))) % m for i in s.P for a, v in s.front[i]["back"].items() if isinstance(v, tuple)}
        s.w = lambda n: sum((net.turn(bare[i, a], g) for i, a, g in s.nonce(s.plan_, s.P, s.lots, n)), np.zeros(net.shape, np.int64)) % m

    def entry(s, j, n=None):
        kind = s.par["variant"]
        w = s.w(n if n is not None else s.two[j][0] if kind == "pairs" and j < len(s.two) else j)
        if kind == "shift":
            return j, w
        ab, w1 = s.net.best(w, s.par["bw"], s.par["R"])
        return j, ab, w if kind == "four" else w1

    def table(s, numbers=None, who=None, each=None, entries=None, drop=()):
        s.images()
        t, kind = s.terms, s.par["variant"]
        s.ops = [[s.low({l: r["op"][k][u] for l, r in s.ten.items()}) for u in range(s.D)] for k in range(count(t))]
        if not s.true_openings():
            s.entries, s.card = [], None
            return
        if numbers is None:
            left = [[j for j in range(k * t["block"], min((k + 1) * t["block"], len(s.two) if kind == "pairs" else s.nonces(s.P))) if j not in list(s.void) + list(drop)] for k in range(count(t))]
            numbers = [x[u] if u < len(x) else None for x in left for u in range(t["span"])][:t["views"]]
        s.entries = entries or [j if j is None else s.entry(j) for j in numbers]
        s.vouches |= s.ask("table", who or s.here, each, ops=s.ops, entries=s.entries)
        ts = [(x - sum(s.net.pad(s.net.m, s.sid, i, s.lots[i]["key"][k], op) for i, op in zip(s.K, s.ops[k]))) % s.net.m for k, x in enumerate(s.total)]
        s.pk, s.t0 = [s.net.pk(s.rho, x) for x in ts], [s.net.t0(x) for x in ts]
        hashed = s.entries if kind not in ("shift", "four") or s.rule("w in tab") else [e and e[:-1] for e in s.entries]
        s.tab = s.G("table", s.plan_, s.ld if s.rule("table names list") else None, s.pk, t, s.dealers[:s.T], hashed, size=64)
        s.card = dict(pk=s.pk, terms=t, tab=s.tab, vouches=s.vouches)

    def true_openings(s): return True

    def prepare(s, out=(), **table):
        s.deal(out), s.spares(), s.plan()
        if s.par["variant"] == "pairs":
            s.test(), s.listing()
        s.open(), s.table(**table)
        return s

    def outsider(s, par=None): o = Outsider(s.net, par or s.par, s.keys); return o if s.card and o.card(**s.card) else None

    def unlock(s, votes, label, d):
        """The polynomial at X = 0 from T rows, with the voters whose check passes. The search of the lock is a walk over subsets here."""
        for S in itertools.combinations(sorted(votes), s.T):
            phi = s.net.move(S, [0], [votes[l]["row"] for l in S])[0]
            W = [l for l, v in votes.items() if v["chk"] == s.G(label, d, l, s.ev(phi, l))]
            if len(W) >= s.T:
                return phi, W

    def gather(s, M, votes):
        """V2 on the votes that name one source of the nonce. Gives phi, signatures and this source, or None."""
        for u in sorted({v["u"] for v in votes.values()}, key=repr):
            some = {l: v for l, v in votes.items() if v["u"] == u or not s.rule("digest names u")}
            if got := s.unlock(some, "check", s.dig(M, u)):
                return dict(phi=got[0], sigs={l: votes[l]["sig"] for l in got[1][:s.T]}, u=u)

    def notarize(s, M, who=None, each=None, **more): return s.gather(M, s.ask("notarize", who, each, M=M, **more))

    def shares(s, M, cert, votes):
        d = s.second(s.dig(M, cert.get("u")), cert["phi"])
        got = s.unlock(votes, "key", d)
        return got and {l: (votes[l]["ct"] - s.net.hidden(s.G("pad", d, l, s.ev(got[0], l)), votes[l]["ct"].shape, "pad")) % s.net.m for l in got[1]}

    def vote(s, M, who=None, **more):
        """Both votes. Gives the notarization and the finalize votes."""
        cert = s.notarize(M, who, **more)
        return cert, cert and s.ask("finalize", who, M=M, **cert)

    def assemble(s, M, cert, votes):
        """V4. Gives salt and signature, or None."""
        net, v, u, got = s.net, view_of(M) - s.terms["first"], cert.get("u"), s.shares(M, cert, votes)
        if not got:
            return None
        key = v // s.terms["span"]
        ctx, msg, mu, w1, c, shift = s.challenge(M, s.dig(M, u), cert["phi"], s.pk[key], s.entries[v if u is None else u - s.terms["first"]], s.t0[key])
        tries = [net.rng.permutation(sorted(got)).tolist()]
        if s.nu == 1:
            who = fit(net, fold(net, got), s.f, s.T if s.rule("fits T") else (len(got) + s.f + 2) // 2)
            s.named |= set(got) - set(who or got)
            tries.append(who or [])
        for w in itertools.chain(tries, itertools.combinations(sorted(got), s.e + 1) if s.nu > 1 else ()):
            w = list(w)[:s.e + 1]
            if len(w) > s.e and (sig := net.finish(net.move(w, slots(s.nu), [got[l] for l in w]), s.pk[key], mu, c, shift, w1, ctx, msg)):
                return dict(salt=ctx or msg[:len(msg) - len(M)], sig=sig)

    def sign(s, M, who=None, **more):
        cert, votes = s.vote(M, who, **more)
        return cert and s.assemble(M, cert, votes)

    def forged(s, who, kind, *m):
        """Signatures under keys that the adversary holds: those of cheaters, and all keys in the game of six polynomials."""
        return {l: s.p[l].sign(kind, *m) for l in who}

    def read(s, more=()):
        [s.p[l].read() for l in list(s.C) + list(more)]
        s.states.update({l: dict(vars(s.p[l])) for l in more})

    def falls(s, more=()):
        """The number of sums that the view fixes on a key for which an honest party vouched. On the ring a thief computes them."""
        s.read(more)
        if s.net.el > 1:
            return s.net.steal(s)
        keys = next((s.net.vouched[l] for l in s.good if l in s.net.vouched), [])
        return sum(s.net.fixed(list(sum(s.net.lots[x] for x in lots).flat)) for lots in keys)


class Lead(Run):
    """The honest coordinator, on the ring. It names a dealer on decoded seeds and openings. Showings of P5 are left out."""

    def decode(s, got, mix=fold):
        who = fit(s.net, mix(s.net, got), s.f, 2 * s.f + 1 if s.par["variant"] != "one" or s.rule("two f and one") else (len(got) + s.f + 2) // 2)
        if who and all(s.net.same(s.net.move(who[:s.D], [l], [got[u] for u in who[:s.D]])[0], got[l]) for l in who):
            s.named |= set(got) - set(who)
            return s.net.move(who[:s.D], [0], [got[l] for l in who[:s.D]])[0]

    low = decode

    def p5(s, i, lots, got, dig):
        net, nk, true = s.net, count(s.terms) * (1 + s.par["xs"]), []
        for u, a in enumerate(lots):
            sd = s.decode({l: r["sd"][u] for l, r in got.items()})
            if sd is None:
                return False
            x, op, image = net.lot(s.sid, i, a, sd, s.par["ws"] if a < nk else s.par["wy"], s.nu, 0 if a < nk else s.par["bw"])
            body, mod = s.front[i]["back"][a], net.m if a < nk else 1 << s.par["bw"]
            if ((image + net.pad(mod, s.sid, i, a, op)) % mod != (body if a < nk else body[0])).any():
                return s.named.add(i)
            if a < nk and s.rule("spare openings"):
                shared = s.decode({l: r["op"][u] for l, r in got.items()}, lambda net, v: v)      # a short vector, read with no mixing
                if shared is None:
                    return False
                if not net.same(shared, op) or s.G("commit", s.sid, i, a, op) != s.front[i]["cm"][a]:
                    return s.named.add(i)
            true.append(x)
        at = np.array([s.sums(dig, i, [x[u] for x in true]) for u in range(s.nu)])
        if s.nu == 1:
            who = fit(net, {l: r["sums"] for l, r in got.items()}, s.f, 2 * s.f + 1 if s.rule("two f and one") else (len(got) + s.f + 2) // 2)
            s.named |= set(got) - set(who or got)
            return who and (net.same(net.move(who[:s.D], slots(1) if s.rule("sums at the slot") else [0], [got[l]["sums"] for l in who[:s.D]]), at) or s.named.add(i))
        return bool(fit(net, {l: r["sums"] for l, r in got.items()} | dict(zip(slots(s.nu), at)), s.e, 2 * s.f + s.nu))

    def spares(s):
        super().spares()
        s.passing = [i for i in s.dealers if s.p5(i, s.lots[i]["skey"] + s.lots[i]["sy"], {l: r["lots"][i] for l, r in s.six.items()}, s.deal_)]

    def true_openings(s):
        """A decoded key opening that misses its digest names the dealer and ends the attempt. One that does not decode names nobody."""
        false = {i: op for k, ops in enumerate(s.ops) for i, op in zip(s.K, ops) for a in [s.lots[i]["key"][k]] if s.G("commit", s.sid, i, a, op) != s.front[i]["cm"][a]}
        s.named |= {i for i, op in false.items() if op is not None}
        return not false

    def short(s, v, width): d = width * (2 * s.D) ** 0.5; return bool(np.abs(v).max() <= s.par["bounds"][0] * d and np.linalg.norm(v) <= s.par["bounds"][1] * d * v.size ** 0.5)

    def test(s):
        super().test()
        s.v = {}
        for j in range(len(s.two)):
            got = {l: r["v"][j] for l, r in s.eight.items()}
            one = fold(s.net, got)
            sets = {tuple(x for x, y in zip(sorted(one), s.net.move(S, sorted(one), [one[l] for l in S])) if s.net.same(y, one[x])) for S in itertools.combinations(sorted(one), s.e + 1)}
            found = [s.net.unpack(s.net.move(w[:s.e + 1], slots(s.nu), [got[l] for l in w[:s.e + 1]])) for w in sorted(sets) if len(w) >= s.T]
            fine = [v for v in found if s.short(v, s.par["wy"][0]) or not s.rule("first test")]
            if fine and (len(found) == 1 or not s.rule("one polynomial")):
                s.v[j] = fine[0]
            else:
                s.void.append(j)

    def open(s):
        super().open()
        for i in s.P if s.void else ():
            s.p5(i, s.listed(s.plan_, s.P, s.lots, s.two, s.void, i), {l: r["lots"][i] for l, r in s.ten.items()}, s.ld)

    def table(s, **more):
        drop = []
        if s.par["variant"] == "pairs":
            s.images()
            net, bw = s.net, s.par["bw"]
            rest = lambda j: (net.dec(s.w(s.two[j][0]), bw) + net.spin(net.dec(s.w(s.two[j][1]), bw), s.g) - net.image(s.v[j]) + net.m // 2) % net.m - net.m // 2
            drop = [j for j in s.v if s.rule("second test") and not s.short(rest(j), np.hypot(s.par["wy"][1], net.m / 2 ** bw / 12 ** 0.5))]
            drop += [j for j, two in enumerate(s.two) if s.rule("named out") and s.named & {i for n in two for i, _, _ in s.nonce(s.plan_, s.P, s.lots, n)}]
            if len(set(drop) | set(s.void)) == len(s.two) and s.rule("a pair is left"):
                s.entries, s.card = [], None
                return
        super().table(drop=drop, **more)
