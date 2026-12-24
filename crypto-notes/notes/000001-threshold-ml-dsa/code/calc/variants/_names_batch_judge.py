"""The coordinator of a batch, and the steps by which an honest one finds a cheater in a batch that failed."""
from _names_batch_party import *

PARTS = 4


class Out(Exception):
    def __init__(s, named=(), late=(), path=()): s.named, s.late, s.path = set(named), set(late), list(path)


class Quiet:
    """No cheater."""
    C = ()
    def hook(s, j, name, x): return x
    def rush(s, use, sent): pass


def request(keys, prep, kappa, flat, carried=()):
    for j in prep: keys.mem[j]["salt"] = keys.coin()
    return dict(prep=prep, kappa=kappa, flat=flat, carried=carried, salts={j: keys.mem[j]["salt"] for j in prep})


def add_up(pub, now, sent):
    reply = {}
    for pl in now:
        if not pl.pack: reply[pl.name] = sent[pl.senders[0]][pl.name] if pl.kind in ("input", "note") else [pl.fam.total(sent[j][pl.name][i] for j in pl.senders) for i in range(pl.n)]
        else: reply[pl.name] = [None] * pl.n
    for (r, fam), pk in pub.packs.items():
        for n, bundle in enumerate(pk.bundles if r == pub.r else ()):
            at = {t: fam.total(fam.mul(fam.L(j, t, pub.prep), sent[j][pk.name][n]) for j in pub.prep) for t in pub.slots}
            for (t, b), (pl, i) in bundle.items(): reply[pl.name][i] = COORD[at[t]] >> b & 1 if fam is K else at[t]
    return reply


def asked(pub, j, stage, more):
    """The form of the message of j: its places and bundles of this round, a digest, or a reveal."""
    if stage == "round": return {x.name: x.shape for x in [pl for pl in more if not pl.pack and j in pl.senders] + [pk for pk in pub.packs.values() if pk.r == pub.r]}
    return revealed(more) if stage == "reveal" else 32


def run(keys, req, prog, adv=Quiet(), drop=(), move=None, absent=()):
    """With no 'move' the coordinator is honest and raises Out at a fault. 'move' changes replies for single parties, and nothing is judged then."""
    party = {j: Party(keys, j, req, prog, drop, adv.hook if j in adv.C else None) for j in req["prep"] if j not in absent}
    pub = Party(keys, -1, req, prog, drop); J = Judge(keys, pub, party, adv, drop); adv.party = party
    live, out, reply = {j: x.run() for j, x in {**party, -1: pub}.items()}, {}, dict.fromkeys([*party, -1])
    while True:
        got = {}
        for j in list(live):
            try: got[j] = live[j].send(reply[j])
            except (Stop, StopIteration) as end: out[j] = end.value if isinstance(end, StopIteration) else str(end); del live[j]
        if -1 not in got: return out, J
        stage, _, more = got.pop(-1); sent = {j: x[1] for j, x in got.items()}
        if not move:
            if stage == "reveal": adv.rush(more, sent)
            free = "form of messages" in drop or stage == "commit" and "commit" in drop
            late = [j for j in pub.prep if sent.get(j) is None and not (stage == "commit" and "commit" in drop) or stage == "round" and None in sent[j].values() or stage == "reveal" and isinstance(sent[j], tuple) and sent[j][:1] == (None,)]
            if late: raise Out(late=late, path=["silent"])
            if not free and (odd := [j for j in sent if not meets(asked(pub, j, stage, more), sent[j])]): raise Out(odd, path=["form"])
        J.sent[stage, pub.r if stage == "round" else more] = sent
        if stage == "round": true = move(stage, more, sent, None, J) if move and absent else add_up(pub, more, sent)
        else: true = H("root", [sent[j] for j in sorted(sent)]) if stage == "commit" else sent
        reply = dict.fromkeys([*got, -1], true)
        if move: move(stage, more, sent, reply, J); continue
        if stage == "reveal":
            false = [j for j in sent if "commit" not in drop and H("commit", pub.g, j, *sent[j]) != J.sent["commit", more][j]]
            if false: raise Out(false, path=["commitment"])
            bad = [fam for i, fam in enumerate((K, F)[:1 + (more == "check")]) if fam.total(x[0][i] for x in sent.values())]
            if bad:
                for j in got: J.feed(live[j], true)
                J.join() if more == "join" else J.check(bad[0])
                raise Out(path=J.path + ["stuck"])
        if stage == "lock":
            false = [j for j in sent if H("lock", sent[j]) != pub.locks[j].e]
            if false: raise Out(false, path=["lock"])


class Judge:
    def __init__(s, keys, pub, party, adv, drop): s.keys, s.pub, s.party, s.adv, s.drop, s.sent, s.path, s.f, s.from_ = keys, pub, party, adv, drop, {}, [], keys.f, pub.prep

    def feed(s, g, reply):
        try: g.send(reply); raise AssertionError("a party passed a false sum")
        except Stop: pass

    def name(s, who, why):
        if who: raise Out(who, path=s.path + [why])

    def ask(s, q, who, gap=None, knobs=None, **more):
        """gap(j, answer) is the local identity that the answer of j must meet. knobs(j) tells the toy's cheaters which entries repair it, at which factor."""
        ans = {j: s.party[j].answer(q) for j in who}
        if s.adv.C: ans = s.adv.answer(q, ans, Box(gap=gap, knobs=knobs, judge=s, **more))
        late = [j for j in who if ans[j] is None]
        if late: raise Out(late=late, path=s.path + ["silent at " + q[0]])
        if "form of claims" not in s.drop: s.name([j for j in who if not meets(s.shape(q, j), ans[j])], "form at " + q[0])
        s.name([j for j in who if gap and gap(j, ans[j])], "identity at " + q[0])
        return ans

    def shape(s, q, j):
        """The form that the question q asks of party j."""
        V = s.pub
        if q[0] == "points": return [(w.fam, "whole") for w in q[1]]
        if q[0] in ("word", "split", "terms"): return [(q[1], "whole")] * (len(q[2]) if q[0] == "terms" else 1 + (q[0] == "split"))
        if q[0] == "gamma": return [[dict.fromkeys(V.slots if "one panel" in s.drop else [1], (q[1], "whole"))] * len(pl.wide) for pl in V.ck[q[1]].levels]
        if q[0] == "parts": return dict.fromkeys(V.packs[q[1]].bundles[q[2]], (q[1][1], "point"))
        if q[0] == "covers": return {B: (q[1][1], "point") for B in V.sets if j in B}
        pl = V.places[q[1]]
        return pl.shape if q[0] == "places" else {l: (pl.fam, pl.vkind if isinstance(q[3], int) else "whole") for l in pl.senders if l != j}

    def gather(s, fam, n, value):
        """All holders answer with n values. The coordinator takes the polynomial through 2f + 1 answers, or through f + 1 that name someone if the rule is dropped."""
        got = {l: x for l in s.keys.all if (x := s.adv.value(l, value(l), fam) if l in s.adv.C else value(l)) is not None}
        odd = {l for l in got if "form of values" not in s.drop and not meets([(fam, "whole")] * n, got[l])}
        got = {l: tuple(x) for l, x in got.items() if l not in odd}
        if "2f + 1 values" not in s.drop:
            if not (found := decode(fam, s.f, got)): raise Out(path=s.path + ["no values fit"])
            return found[0], found[1] | odd
        base = sorted(got, key=lambda l: l not in s.adv.C)[:s.f + 1]
        return (lambda x: (fam.at(x, {fam.pt(j): got[j][0] for j in base}),)), set()

    def valid(s, sig, j, *m): return (sig == (j, m) or "statement under a signature" in s.drop) and sig in s.keys.signed

    def accounts(s, st, why):
        s.path.append(why); named = set()
        for j, x in st.items():
            sig = s.adv.account(j, x) if j in s.adv.C else s.party[j].account(x)
            if not s.valid(sig, j, "account", summary(s.keys, j, x)): raise Out(late=[j], path=s.path + ["no account" if sig is None else "false signature on a summary"])
            fam = x[0][0][1]; at, off = s.gather(fam, 1, lambda l: None if (v := account_value(s.keys, l, j, x, sig)) is None else (v,))
            named |= off | ({j} if at(fam.pt(j))[0] else set())
        s.name(named, "decoded")

    def join(s):
        m = s.sent["reveal", "join"]
        s.accounts({j: ((s.pub.word(K, "join"), K.mul(m[j][0][0], K.inv(K.L(j, 1, s.pub.prep)))),) for j in m}, "word of Join")

    def linear(s, w, claims):
        """Points that fit no polynomial of degree f: halve the form down to one basic wire."""
        fam, t = w.fam, list(w.terms.items())
        if len(t) == 1: return s.accounts({j: ((("point", fam, t[0][0], w.slot), fam.mul(fam.sub(x, w.const), fam.inv(t[0][1]))),) for j, x in claims.items()}, "point of a %s wire" % t[0][0][0])
        s.name([j for j, x in claims.items() if not t and x != w.const], "constant")
        s.path.append("halve a form"); step = -(-len(t) // PARTS)
        parts = [W(fam, w.slot, 0, dict(t[i:i + step])) for i in range(0, len(t), step)]
        ans = s.ask(("points", parts), list(claims), lambda j, a: fam.sub(claims[j], fam.add(w.const, fam.total(a))), lambda j, a: [(i, 1) for i in range(len(parts))], fam=fam)
        i = next(i for i in range(len(parts)) if not fam.fits({j: a[i] for j, a in ans.items()}, s.f))
        s.linear(parts[i], {j: a[i] for j, a in ans.items()})

    def points(s, wires, gap=None, knobs=None):
        """Points that fit degree f among 2f + 1 or more parties are true. Gives a reader of points and one of values."""
        fam = wires[0].fam
        ans = s.ask(("points", wires), s.from_, gap and (lambda j, a: gap(j, lambda w: a[at[id(w)]])), knobs and (lambda j, a: [(at[id(w)], c) for w, c in knobs(j, lambda w: a[at[id(w)]])]), fam=fam, wires=wires, at=(at := {id(w): i for i, w in enumerate(wires)}))
        for i, w in enumerate(wires):
            if not fam.fits({j: a[i] for j, a in ans.items()}, s.f): s.linear(w, {j: a[i] for j, a in ans.items()})
        read = lambda x, w: fam.at(x, {fam.pt(j): ans[j][at[id(w)]] for j in list(ans)[:s.f + 1]})
        return lambda j, w: read(fam.pt(j), w), lambda w: read(fam.slot(w.slot), w)

    def check(s, fam):
        V, i = s.pub, fam is F
        m, C, L = {j: x[0][i] for j, x in s.sent["reveal", "check"].items()}, V.ck[fam], lambda j, t=1, panel=V.prep: fam.L(j, t, panel)
        s.path.append("check " + fam.name)
        word = s.ask(("word", fam), V.prep, fam=fam, m=m)
        if fam.total(fam.mul(L(j), x[0]) for j, x in word.items()): s.accounts({j: ((V.word(fam, "check"), x[0]),) for j, x in word.items()}, "word of the check")
        T = s.ask(("split", fam), V.prep, lambda j, a: fam.sub(fam.sub(m[j], fam.mul(L(j), word[j][0])), fam.total(a)), lambda j, a: [(0, 1), (1, 1)] if V.flat else [(1, 1)], fam=fam)
        s.name([j for j, a in T.items() if not V.flat and a[0] or V.flat and fam is K and a[1]], "a term that has no wire")
        if fam.total(a[0] for a in T.values()): return s.rows(fam, {j: a[0] for j, a in T.items()}, V.prep)
        tested = V.tested(fam); last = [] if V.flat else [w for t in V.slots for w in (C.Xf[t], C.Yf[t], C.Z0[t])] + [w for pl in C.levels for w in pl.mu]
        pt, val = s.points([w for _, b, x in tested for w in (b, x)] + last, lambda j, a: fam.sub(T[j][1], fam.total(fam.prod(L(j, t), a(b), a(w)) for t, b, w in tested)),
                           lambda j, a: [(w, fam.mul(L(j, t), a(b))) for t, b, w in tested])
        if fam is F and val(V.tie): return s.tie()
        for t in V.slots if "test after the fit" not in s.drop else ():
            if val(tested[2 * t - 2][2]): return s.place(C.open, t - 1)
        s.path.append("levels")
        one, panel = "one panel" not in s.drop, C.levels[0].senders      # with one panel its members claim weighted terms, as in the text
        slots, wt = ([1], lambda j, t, pl: 1) if one else (V.slots, lambda j, t, pl: L(j, t, pl.senders))
        hat = lambda a, n, t: fam.total(fam.mul(fam.weight(C.levels[n].z, x, C.levels[n].wide), g[t]) for x, g in zip(C.levels[n].wide, a[n]))
        head = lambda a, n, t: fam.total(g[t] for g in a[n][:C.levels[n].b])
        end = lambda j, t: fam.total(fam.prod(L(j, u, panel), pt(j, C.Xf[u]), pt(j, C.Yf[u])) for u in V.slots) if one else fam.mul(pt(j, C.Xf[t]), pt(j, C.Yf[t]))
        after = lambda j, a, n, t: head(a, n + 1, t) if n + 1 < len(C.levels) else end(j, t)
        term = lambda j, a, n, k: fam.sub(fam.total(fam.mul(wt(j, t, C.levels[n]), a[n][k + 1][t]) for t in slots), fam.mul(L(j, 1, C.levels[n].senders), pt(j, C.levels[n].mu[k])))
        G = s.ask(("gamma", fam), panel if one else V.prep, lambda j, a: any(hat(a, n, t) != after(j, a, n, t) for n in range(len(C.levels)) for t in slots), fam=fam, hat=hat, after=after, term=term, head=head, slots=slots, wt=wt)
        for n, pl in enumerate(C.levels):
            for k in range(pl.n):
                if fam.total(term(j, G[j], n, k) for j in pl.senders) != pl.e[k]: return s.pads(pl, k, {j: fam.sub(s.sent["round", pl.r][j][pl.name][k], term(j, G[j], n, k)) for j in pl.senders})
        s.rows(fam, {j: fam.sub(fam.total(fam.mul(wt(j, t, C.levels[0]), head(G[j], 0, t)) for t in slots), fam.total(fam.mul(L(j, t, panel), pt(j, C.Z0[t])) for t in V.slots)) for j in panel}, panel)

    def rows(s, fam, T, panel):
        V, C, rows = s.pub, s.pub.ck[fam], range(len(s.pub.rows[fam]))
        if not fam.total(T.values()): return
        while len(rows) > 1:
            s.path.append("halve rows"); step = -(-len(rows) // PARTS); parts = [rows[i:i + step] for i in range(0, len(rows), step)]
            a = s.ask(("terms", fam, parts, panel), panel, lambda j, a: fam.sub(T[j], fam.total(a)), lambda j, a: [(i, 1) for i in range(len(parts))], fam=fam)
            i = next(i for i in range(len(parts)) if fam.total(x[i] for x in a.values())); rows, T = parts[i], {j: x[i] for j, x in a.items()}
        row, o = V.rows[fam][rows[0]], C.w[rows[0]]
        b = {t: C.blind[0].to(t) if V.flat else W(fam, t, 1) for t in row.parts}
        form = lambda a, x: fam.add(fam.total(fam.mul(a(u), a(v)) for u, v in x[0]), a(x[1]))
        s.points(wires(row.parts) + list(b.values()), lambda j, a: j in panel and fam.sub(T[j], fam.total(fam.prod(fam.L(j, t, panel), a(b[t]), o, form(a, x)) for t, x in row.parts.items())),
                 lambda j, a: [(w, fam.prod(fam.L(j, t, panel), a(b[t]), o, c)) for t, x in row.parts.items() for w, c in [(x[1], 1)] + [(v, a(u)) for u, v in x[0]]])
        if row.origin[0] == "own": s.name([row.origin[1]], "own claim")
        s.place(*row.origin[1:])

    def place(s, pl, i):
        """The reply is false, so a message is. True points or claimed parts give each term, and what is left must be pads or a cover."""
        V, fam = s.pub, pl.fam
        ev = lambda pt, j: lambda fam, x: fam.add(fam.total(fam.mul(pt(j, u), pt(j, v)) for u, v in x[0]), pt(j, x[1]))
        if not pl.pack:
            pt, _ = s.points(wires(pl.forms[i]))
            return s.pads(pl, i, {j: fam.sub(s.sent["round", pl.r][j][pl.name][i], pl.term(i, ev(pt, j), j)) for j in pl.senders})
        pk = V.packs[pl.r, fam]; n, me = next((n, at) for n, x in enumerate(pk.bundles) for at, (q, k) in x.items() if q is pl and k == i)
        co = lambda j, at: fam.mul(fam.weight(fam.pt(j), fam.slot(at[0]), tuple(fam.slot(u) for u in V.slots)), EMB[1 << at[1]])
        s.path.append("parts"); part = s.ask(("parts", (pl.r, fam), n), V.prep, fam=fam, me=me, co=co)
        adds = lambda at: (lambda x: COORD[x] >> me[1] & 1 if fam is K else x)(fam.total(fam.prod(fam.L(j, me[0], V.prep), co(j, at), part[j][at]) for j in V.prep))
        for at, (other, k) in pk.bundles[n].items():      # true parts of another place add nothing to the coordinate of the false row
            if at == me or "other places" not in s.drop and adds(at):
                pt, _ = s.points(wires(other.forms[k])); s.name([j for j in V.prep if part[j][at] != ev(pt, j)(fam, other.forms[k][at[0]])], "part against points")
        s.path.append("covers"); q, z = ("covers", (pl.r, fam), n), lambda B, j: zword(fam, B, V.prep, V.kappa, j)
        rest = {j: fam.sub(s.sent["round", pl.r][j][pk.name][n], fam.total(fam.mul(co(j, at), part[j][at]) for at in pk.bundles[n])) for j in V.prep}
        a = s.ask(q, V.prep, lambda j, a: fam.sub(rest[j], fam.total(fam.mul(x, z(B, j)) for B, x in a.items())), lambda j, a: [(B, z(B, j)) for B in a], fam=fam)
        for B in V.sets:
            for j, l in combinations(B, 2):
                if a[j][B] != a[l][B]: return s.key(B, q, {j: a[j][B], l: a[l][B]}, lambda k: stream(k, ("cover", pk.r, pk.g), fam, "point" if fam is K else "small", len(pk.bundles))[n])

    def pads(s, pl, w, rest):
        s.path.append("pads"); fam, q = pl.fam, ("pads", pl.name, pl.fam, w)
        sign = lambda j, l: 1 if j < l else fam.sub(0, 1)
        a = s.ask(q, pl.senders, lambda j, a: fam.sub(rest[j], fam.total(fam.mul(x, sign(j, l)) for l, x in a.items())), lambda j, a: [(l, sign(j, l)) for l in a], fam=fam)
        for j, l in combinations(pl.senders, 2):
            if a[j][l] == a[l][j]: continue
            if not isinstance(w, int):      # weighted pads are cut down to one place
                b = s.ask(("places", pl.name, (j, l)), (j, l), lambda x, y: fam.sub(a[x][j + l - x], weigh(w, y)), lambda x, y: list(w), fam=fam)
                w = next(i for i, _ in w if b[j][i] != b[l][i]); q, a = q[:3] + (w,), {j: {l: b[j][w]}, l: {j: b[l][w]}}
            return s.key((j, l), q, {j: a[j][l], l: a[l][j]}, lambda k: stream(k, ("pad", pl.r, pl.g, pl.name), fam, pl.vkind, pl.n)[w])

    def tie(s):
        """The tested wire of the link splits by dealers. In an exact sum a sender's number is its message less pads plus its term of the mask."""
        V = s.pub; s.path.append("tie")
        pl = V.sums[0][1][0]; w = tuple((i, c) for c, (_, i) in V.sums)
        mu = sum((pl.mu[i].times(c) for i, c in w), W(F))
        pt, val = s.points([D.own for D in V.dealers.values()] + [mu])
        own = {q: F.add(val(D.own), D.note) for q, D in V.dealers.items()}
        s.name([q for q in own if q not in pl.senders and own[q]], "tie of a dealer")
        s.pads(pl, w, {j: F.sub(F.add(weigh(w, s.sent["round", pl.r][j][pl.name]), F.mul(F.L(j, 1, pl.senders), pt(j, mu))), own.get(j, 0)) for j in pl.senders})

    def key(s, B, q, value, give):
        s.path.append("key"); (j, a), (l, b) = value.items()
        cheat = lambda x: x in s.adv.C
        sig = {x: s.adv.sign(x, B, q, value[x], s) if cheat(x) else s.party[x].sign(B, q, value[x]) for x in value}
        for x in value:
            if sig[x] is None: raise Out(late=[x], path=s.path + ["no signature"])
        s.name([x for x in value if not s.valid(sig[x], x, B, s.pub.label(q), q, value[x])], "false signature")
        at, off = s.gather(K, 4, lambda h: key_points(s.keys, h, B, sig[j], sig[l]))
        s.name(off | {x for x in value if give(at(0)) != value[x]}, "key against claim")


def wires(parts): return [w for prods, lin in parts.values() for w in [u for x in prods for u in x] + [lin]]
