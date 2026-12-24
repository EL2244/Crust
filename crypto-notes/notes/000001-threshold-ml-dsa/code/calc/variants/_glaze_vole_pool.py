"""The signer of glaze_vole_inputs.py: pools and blocks. Each method marked as a step takes one message and makes the tests of Tables A, C, D and E in proofs/glaze-vole.md."""
from itertools import product

from _glaze_vole_stores import *

NK, NL, NC, NM, DEG, LINK, CELLS = 2, 7, 3, 4, 3, 2, 4      # positions for kappa, a leaf, the call and masks; degree; values of a link; cells
KB, LEVEL, WIDE, REACH, B2, ZERO = 3, 2000, 4000, 375, 40, bytes(32)
KEYROWS = {(3, 3): dict(T=3, N=3, level=LEVEL, ring=False), (3, 4): dict(T=3, N=4, level=LEVEL, ring=True)}
K0, K1, A, EX, MU, SL = 0, 1, 2, 6, 7, 9      # places in the witness: kappa, four digits of a, the shares of E and mu, three digits of the slack


def inside(level, v): return level <= v % P < level + WIDE
def expand(ct): return 1 + int.from_bytes(H("c", ct), "little") % (P - 1), (ct[0] % 5 - 2, ct[1] % 5 - 2)
def admissible(c): return 0 < c[1][0] ** 2 + c[1][1] ** 2 <= 4
def steer(mu, x): return next((y for n in range(4) for y in [H("pick", mu, x, n)] if admissible(expand(y))), None)
def pad(pid, j, b, seed, k): return np.frombuffer(flow(2 * CELLS, "pad", pid, j, b, seed, k), np.uint16).astype(I8) % 1024
def turn(toss, i, k): return np.frombuffer(flow(4, "turn", toss, i, k), np.uint8).astype(I8).reshape(2, 2) % 11 - 5
def lam(toss): return below(LINK, "link", toss)[0]


def forms_of(c, O):
    """theta = sum of kappa_s a_t W[s, t]."""
    (x, y), (r, t) = c[1], O
    return np.array([x * r + y * t, x * t - y * r])


def theta(w, c, O): return sum(int(forms_of(c, O)[s, t]) * w[..., K0 + s] * (w[..., A + 2 * t] + 3 * w[..., A + 2 * t + 1]) for s in (0, 1) for t in (0, 1))


RANGES = [[(1, (d, d, d)), (-1, (d,))] for d in [K1, *range(A, A + 4), *range(SL, SL + 3)]] + [[(1, (K0,) * 3), (-6, (K0,) * 2), (11, (K0,)), (-6, ())]]


def relation(c, O, la, o, share):
    """Each constraint is a list of monomials (coefficient, places)."""
    W, out = forms_of(c, O), list(RANGES)
    out.append([(o, ()), (-1, (EX,))] + [(-W[s, t] * 3 ** h, (K0 + s, A + 2 * t + h)) for s in (0, 1) for t in (0, 1) for h in (0, 1)] + [(-3 ** h, (SL + h,)) for h in range(3)])
    return out + [[(share[t], ()), (-1, (MU + t,)), (-la[t], (EX,))] for t in range(LINK)]


def value(f, w): return sum(int(a) % P * functools.reduce(lambda x, v: x * w[..., v] % P, at, 1) for a, at in f) % P


def lines(rel, chi, m, w):
    """The coefficients of sum chi_l g_l(x), on any leading axes of w and m."""
    out = np.zeros(w.shape[:-1] + (DEG + 1, 2), I8)
    for f, x in zip(rel, chi):
        g = np.zeros_like(out)
        for a, at in f:
            p = [np.array([int(a) % P, 0], I8)]
            for v in at:
                lo, hi = [kmul(y, m[..., v, :]) for y in p] + [0], [0] + [y * w[..., v, None] % P for y in p]
                p = [(y + z) % P for y, z in zip(lo, hi)]
            for e, y in enumerate(p):
                g[..., DEG - len(at) + e, :] += y
        out += kmul(g % P, x)
    return out % P


def kpow(d, e): return functools.reduce(kmul, [d] * e, np.array([1, 0], I8))
def at_point(U, d): return sum(kmul(y, kpow(d, e)) for e, y in enumerate(U)) % P


def point(rel, chi, k, d):
    one = lambda a, at: functools.reduce(kmul, [k[v] for v in at], kpow(d, DEG - len(at)) * (int(a) % P) % P)
    return sum(kmul(sum(one(a, at) for a, at in f) % P, x) for f, x in zip(rel, chi)) % P


def veil(u, m):
    """The coefficients of A*, from E positions for each packed mask."""
    out = np.zeros((len(u) // E + 1, 2), I8)
    out[:-1] += pack(m.reshape(-1, E, 2))
    out[1:] += u.reshape(-1, E)
    return out % P


def tree(leaves):
    level, out = list(leaves) + [ZERO] * (4 - len(leaves)), []
    while len(level) > 1:
        out.append(level)
        level = [H("node", a, b) for a, b in zip(level[::2], level[1::2])]
    return level[0], out


def path(levels, at): return [x[(at >> n) ^ 1] for n, x in enumerate(levels)]


def climb(leaf, way, at):
    for n, x in enumerate(way):
        leaf = H("node", x, leaf) if at >> n & 1 else H("node", leaf, x)
    return leaf


class Signer(Stores):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.coins, s.approved, s.host, s.disk = {}, set(), s.net.rng.bytes(32), {}

    def must(s, *tests):
        """Tests with no play: those of a base file and of the legend, and the ranges of the own witness."""
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def keep(s, key): s.key, s.disk = key, dict(key=key, tag=H(s.host, repr(plain(key))))

    def reload(s, saved=None):
        good = not s.keeps("store tag") or s.disk["tag"] == H(s.host, repr(plain(s.disk["key"])))
        s.key, s.approved, s.coins = s.disk["key"] if good else None, set(), {}
        s.chains, s.shared, s.pools = ({}, {}, {}) if s.keeps("restart") else saved

    def tag(s, p, at, a, b, *x): return s.net.F(s.key["pairs"][b if a == s.name else a], "tag", p.pid, at, a, b, x)

    def ring(s, p, i, way):
        n = len(p.S)
        return [p.order[(p.order.index(i) + way * t) % n] for t in range(1, p.f + 1)]

    def pool(s, pid, now, then):
        p = s.pools.get(pid)
        s.must(p, p and p.at)
        s.need(pool_once=p.at == now)
        p.at, p.then = then if s.corrupt else None, then      # a failed test ends the pool
        return p

    # Positions. A name is (sid, number, place, count), or (name of the shared batch, place, count).
    def grab(s, step, n, rule):
        at = step.next
        step.next += n if s.forms(rule) else 0
        return at

    def take(s, j, need, store=None, kind="batch"):
        c = s.chains.get(j)
        s.must(c)
        for a, st in c.mine.items():
            steps, out = [(n, x) for n, x in st.steps.items() if x.kind == kind and x.u is not None and (x.ended or not s.keeps("ended at prover"))], []
            free = {n: x.next for n, x in steps}
            for count in need:
                n = next((n for n, x in steps if free[n] + count <= len(x.u)), None)
                if n is not None:
                    out.append((n, count))
                    free[n] += count
            if len(out) == len(need) and store in (None, a):
                got = [(n, s.grab(st.steps[n], count, "positions once"), count) for n, count in out]
                return a, [(c.sid, *g) for g in got], [(st.steps[n].u[x:x + y], st.steps[n].m[x:x + y]) for n, x, y in got]
        raise Refused("not held")

    def take_shared(s, to, need):
        for name, x in s.shared.items():
            for j in to if not s.keeps("each opened") else ():      # MACs from trees that were not checked
                y = x.toward.get(j)
                if y and y.m is None and j in s.chains:
                    y.m = fold(polys(name, x.seed), s.cutoff(s.chains[j].jobs["chooser", y.number].v))
            live = all(j in x.toward and j in s.chains and x.toward[j].sid == s.chains[j].sid and x.toward[j].m is not None for j in to)
            if not live or x.dropped or not (x.closed or not s.keeps("closed")) or not (all(x.toward[j].opened for j in to) or not s.keeps("each opened")):
                continue
            count = x if s.forms("one counter") else vars(x).setdefault("by", {}).setdefault(tuple(to), NS(next=0))
            if count.next + sum(need) <= len(x.u):
                got = [(name, s.grab(count, n, "positions once"), n) for n in need]
                return got, {j: (x.toward[j].store, [(x.u[a:a + n], x.toward[j].m[a:a + n]) for _, a, n in got]) for j in to}
        raise Refused("not held")

    def find(s, i, name, count, kind, late=False):
        """The store and step of a name, and its places. late: the name comes at the call."""
        c = s.chains.get(i)
        if kind == "shared":
            number, a = c.names.get(name[0], (None, None)) if c else (None, None)
        else:
            s.need(name_sid=c and name[0] == c.sid)
            number = name[1]
            a = next((a for a, st in c.theirs.items() if number in st.steps), None) if c else None
        if a is None:
            if s.keeps("ended by now") or late:
                raise Refused("ended by now")
            return None
        x, at = c.theirs[a].steps[number], range(name[-2], name[-2] + name[-1])
        s.need(ended_by_now=x.ended or late, masks_ended=x.ended or not late, kind=x.kind == kind, count=name[-1] == count, inside=0 <= at.start and (x.k is None or at.stop <= len(x.k)), no_tree=not x.tree & set(at))
        x.named.update(at)
        return NS(store=c.theirs[a], step=x, at=at)

    def keys(s, i, name, found, kind):
        if found is None or not s.keeps("kept store"):
            found = s.find(i, name, name[-1], kind, True)
        if found.step.k is None:
            raise Refused("not held")
        return np.array([found.step.k[a] if 0 <= a < len(found.step.k) else (0, 0) for a in found.at], I8).reshape(-1, 2), found.store.delta

    # The pool.
    @step("pid", "S", "B", "level?", "f?", "order?")
    def list1(s, pid, S, B, **copy):
        coin, key = s.coins.pop(pid, None), s.key
        s.must(key, coin, coin and (coin.S, len(coin.E)) == (S, B * KB), S in key["entries"])
        row, i, r = key["row"], s.name, np.random.default_rng(list(s.fresh()))
        pick = lambda rule, x, own: own if s.forms(rule) else copy.get(x, own)
        p = NS(pid=pid, S=S, B=B, at="list2", level=pick("row", "level", row["level"]), ring=row["ring"] and len(S) > row["T"], order=pick("ring order", "order", S), entry=key["entries"][S], blocks={}, shared=key["form"] == "shared")
        p.f = pick("verifiers", "f", row["T"] - 1 if p.ring else len(S) - 1)
        p.to, p.frm = s.ring(p, i, 1), s.ring(p, i, -1)
        p.w = s.bend("leaves", np.concatenate([r.integers(-1, 2, (B * KB, 4)), coin.E[:, None], coin.mu], 1) % P, p)
        p.kappa, p.secret = s.bend("kappa", np.array(p.entry["kappa"], I8) % P), [r.bytes(32), r.bytes(32)]
        p.pair = tuple(H("secret", n, pid, i, x) for n, x in enumerate(p.secret))
        if p.shared:
            names, p.mine = s.take_shared(p.to, [NK] + [NL + NC] * B)
            names = dict.fromkeys(p.to, names)
        else:
            got = {j: s.take(j, [NK] + [NL + NC + NM] * B) for j in p.to}
            names, p.mine = {j: g[1] for j, g in got.items()}, {j: (g[0], g[2]) for j, g in got.items()}
        names, p.salt, p.trees, out = s.bend("names", names, p), {}, {}, {}
        p.sids = {s.chains[j].sid for j in p.to + p.frm if j in s.chains}
        for j in p.to:
            u, who = p.mine[j][1], 0 if p.shared else j
            for b in range(B):
                ks = s.bend("places", range(b * KB, (b + 1) * KB), b)
                at = range(b * KB, (b + 1) * KB)
                [p.salt.setdefault((who, x), r.bytes(32)) for x in at]
                p.trees[j, b] = tree([H("leaf", pid, i, who, b, k, p.salt[who, x], ((p.w[x] - u[1 + b][0][:NL]) % P)[:s.bend("bound", NL)]) for k, x in zip(ks, at)])
            msg = dict(names=names[j], dk=(p.kappa - u[0][0]) % P, roots=[p.trees[j, b][0] for b in range(B)])
            out[j] = dict(msg, tag=s.tag(p, "list", i, j, msg))
        s.pools[pid] = p
        return dict(pair=p.pair, to=out)

    def hear(s, p, i, x):
        kind, size = ("shared", NL + NC) if p.shared else ("batch", NL + NC + NM)
        s.need(list_tag=x["tag"] == s.tag(p, "list", i, s.name, {a: x[a] for a in ("names", "dk", "roots")}))
        s.must(residues(x["dk"], (NK,)), len(x["roots"]) == p.B == len(x["names"]) - 1)
        found = [s.find(i, y, n, kind) for y, n in zip(x["names"], [NK] + [size] * p.B)]
        s.need(pool_store=len({id(y.store) for y in found if y}) <= 1)
        return NS(found=found, **x)

    @step("pid", "pairs", "msgs", "other?")
    def list2(s, pid, pairs, msgs, other=None):
        p = s.pool(pid, "list2", "tossed")
        s.need(all_pairs=tuple(pairs) == p.S, own_pair=pairs.get(s.name) == p.pair, all_lists=set(msgs) == set(p.frm))
        p.pairs, p.heard = pairs, {i: s.hear(p, i, x) for i, x in msgs.items()}
        p.sids |= {s.chains[i].sid for i in msgs if i in s.chains}
        p.other = {} if s.keeps("one kind") else {i: s.hear(p, i, x) for i, x in (other or {}).items()}      # a second kind of proof
        p.at = p.then
        return p.secret[0]

    @step("pid", "secrets")
    def tossed(s, pid, secrets):
        p = s.pool(pid, "tossed", "links")
        s.need(all_secrets=tuple(secrets) == tuple(p.pairs), secret_opens=all(H("secret", 0, pid, j, x) == p.pairs[j][0] for j, x in secrets.items()))
        p.toss = seed(s.key["pk"], pid, p.pairs, secrets)
        p.lam = lam(p.toss)
        p.share = (p.w[:, -LINK:] + p.w[:, -LINK - 1, None] * p.lam) % P
        p.at = p.then
        return p.share

    @step("pid", "links")
    def links(s, pid, links):
        p = s.pool(pid, "links", "checked")
        s.must(residues(links, (p.B * KB, LINK)))
        p.links, p.at = links, p.then
        s.corrupt or s.net.views.setdefault(pid, {}).update({s.name: (p.toss, links)})
        return p.secret[1]

    @step("pid", "secrets")
    def checked(s, pid, secrets):
        """Steps V3a to V3d, with an ideal verdict: all honest members hold this view, and its links are true."""
        p = s.pool(pid, "checked", "ready")
        s.must(tuple(secrets) == tuple(p.pairs), *((H("secret", 1, pid, j, x),) == p.pairs.get(j, ())[1:] for j, x in secrets.items()))
        s.must(s.net.verdict(p))
        p.at = p.then
        return True


def seed(pk, pid, pairs, secrets): return H("toss", pk, pid, [(j, x[0]) for j, x in pairs.items()], list(secrets.values()))


class Blocks(Signer):
    def block(s, pid, b, now, then, rule=None):
        p = s.pools.get(pid)
        s.must(p, p and 0 <= b < p.B)
        s.need(ready=p.at == "ready")
        x = p.blocks.setdefault(b, NS(at="fresh"))
        s.need(**{rule: x.at == now}) if rule else s.must(x.at == now)
        if x.at != now and rule and not hasattr(x, dict(committed="cm", bound="content", scored="o", proved="k").get(now, "at")):
            raise Refused("not held")
        x.at = then or x.at
        return p, x, range(b * KB, (b + 1) * KB)

    @step("pid", "b")
    def commit(s, pid, b):
        p, x, ks = s.block(pid, b, "fresh", "committed", "fresh block")
        r = np.random.default_rng(list(s.fresh()))
        x.seed, key = r.bytes(32), r.bytes(32)
        (s.corrupt or not s.forms("unseen bytes")) and s.net.tell(key)
        x.cm, x.y = H("pad", pid, s.name, b, x.seed), dict(zip(ks, s.net.stream(key, KB, "nonce")))
        return x.cm, {k: (r.integers(0, 1024, CELLS) + pad(pid, s.name, b, x.seed, k)) % 1024 for k in ks}

    @step("pid", "b", "msg", "cms", "root")
    def reveal(s, pid, b, msg, cms, root):
        p = s.pools.get(pid)
        s.need(approved=p and (p.S, msg) in s.approved)
        p, x, ks = s.block(pid, b, "committed", None, "bind once")
        s.need(all_pads=tuple(cms) == p.S, own_pad=cms.get(s.name) == x.cm)
        x.mu = H("mu", s.key["pk"], msg)
        vars(x).update(at="bound", msg=msg, cms=cms, root=root, content=H("content", pid, p.toss, b, p.S, x.mu, cms, root))
        return x.seed

    @step("pid", "b", "picks", "c?")
    def score(s, pid, b, picks, c=None):
        p, x, ks = s.block(pid, b, "bound", None, "score once")
        s.must(list(picks) == list(ks), *(y is None or len(y) == 32 for y in picks.values()))
        cs = {k: expand(y) if s.keeps("expand") or k not in (c or {}) else c[k] for k, y in picks.items() if y is not None}
        s.need(admissible=all(map(admissible, cs.values())))
        size = lambda a: int(sum(((y + 2) % P - 2) ** 2 for y in a))
        if any(size(p.kappa) * size(y[1]) > B2 for y in cs.values()) and not s.corrupt:
            raise Refused("the pad does not fit")
        r, x.ct, x.c, x.slack, x.o = np.random.default_rng(list(s.fresh())), picks, cs, {}, dict.fromkeys(ks, 0)
        for k, y in cs.items():
            x.slack[k] = r.integers(-1, 2, NC)
            t = int(theta(s.net.signed(np.concatenate([p.kappa, p.w[k]])), y, turn(p.toss, s.name, k)) + x.slack[k] @ [1, 3, 9])
            x.o[k] = (int(p.w[k, EX - NK]) + t) % P
            s.corrupt or s.net.scores.update({(pid, k, s.name): t})
        x.at = "scored"
        return s.bend("scores", x.o, p, x)

    def mix(s, p, x, k, i, j, o, share, d, count):
        parts = (("chi toss", p.toss), ("chi content", x.content), ("chi score", (o, share)), ("chi early", d[:2]), ("chi late", d[2]))
        name = (p.pid, k, x.ct.get(k), i, j, [y for rule, y in parts if s.forms(rule)])
        out = below(2 * count, "chi", name)[0].reshape(-1, 2)
        return name, out if s.forms("own weights") else np.repeat(out[:1], count, 0)

    def message(s, p, x, b, k, j, w, o, share, at=None, c=None, O=None, more=None, use=None):
        """The message to j on the witness w. Cheaters name another place, challenge, rotation or set of positions, and may add coefficients."""
        store, got = p.mine[j]
        (uk, mk), (u, m) = use or (got[0], got[1 + b])
        at, names = k if at is None else at, {}
        if p.shared:
            kept = vars(p).setdefault("masks", {})
            kept[j] = s.take(j, [NM], store) if s.forms("masks once") or j not in kept else kept[j]
            _, (name,), ((um, mm),) = kept[j]
            names = dict(masks=name)
        else:
            um, mm = u[NL + NC:], m[NL + NC:]
        d = ((w[:NK] - uk) % P, *np.split((w[NK:] - u[:NL + NC]) % P, [s.bend("bound", NL)]))
        rel = relation(c or x.c[k], turn(p.toss, s.name, k) if O is None else O, p.lam, o, share)
        name, chi = s.mix(p, x, k, s.name, j, o, share, d, len(rel))
        g = lines(rel, chi, np.concatenate([mk, m[:NL + NC]]), w % P)
        U = (g[:DEG] + (veil(um, mm) if s.forms("masks") else 0)) % P
        msg = dict(salt=p.salt[0 if p.shared else j, at], d0=d[1], path=path(p.trees[j, b][1], at % KB), d1=d[2], share=share, U=U, **names)
        msg = more(msg, g) if more else msg
        return dict(msg, tag=s.tag(p, "prove", s.name, j, msg, name))

    @step("pid", "b", "k", "total", "way", "seeds", "scores", "at?")
    def prove(s, pid, b, k, total, way, seeds, scores, at=None):
        p, x, ks = s.block(pid, b, "scored", "used", "prove once")
        i = s.name
        s.need(kept_pick=k in ks and k in x.c)
        if k not in x.o:
            raise Refused("not held")
        s.need(all_seeds=tuple(seeds) == tuple(x.cms), seed_opens=all(H("pad", pid, j, b, y) == x.cms.get(j) for j, y in seeds.items()))
        s.must(total.shape == (CELLS,), ((0 <= total) & (total < 1024)).all())
        place = k % KB if s.keeps("sum place") or at is None else at
        s.need(sum_opens=len(way) == 2 and climb(H("sum", pid, b, k, total), way, place) == x.root)
        s.need(steer=steer(x.mu, (total - sum(pad(pid, j, b, y, k) for j, y in seeds.items())) % 1024) == x.ct[k])
        s.need(score_count=set(scores) | {i} == set(p.S), range=all(0 <= y < P for y in scores.values()), own_score=scores.get(i, x.o[k]) == x.o[k])
        x.list = {i: x.o[k]} | scores
        s.need(window=inside(p.level, sum(x.list.values())))
        if k not in x.c:
            raise Refused("not held")
        w = np.concatenate([p.kappa, p.w[k], x.slack[k]])
        s.must(*(value(f, w % P) == 0 for f in RANGES))
        x.at, x.k = "proved", k
        return {j: s.message(p, x, b, k, j, w, x.o[k], p.share[k]) for j in p.to}

    def verify(s, p, x, b, i, h, y, o, copy):
        k, j, kind = x.k, s.name, "shared" if p.shared else "batch"
        pick = lambda rule, name, own: own if s.keeps(rule) else copy.get(name, {}).get(i, own)
        s.must(residues(y["share"], (LINK,)), all(residues(u, (2,)) for u in y["U"]))
        s.need(differences=residues(y["d0"], (NL,)) and residues(y["d1"], (NC,)), coefficients=len(y["U"]) == DEG)
        names, dk, root = pick("kept names", "names", None), pick("kept kappa", "dk", h.dk), pick("kept roots", "roots", h.roots)[b]
        found = [h.found[0], h.found[1 + b]] if names is None else [s.find(i, names[0], NK, kind), s.find(i, names[1 + b], len(h.found[1 + b].at), kind)]
        (kk, _), (kb, delta) = (s.keys(i, z, f, kind) for z, f in zip((h.names[0], h.names[1 + b]), found))
        o, c = pick("listed score", "o", o), pick("own challenge", "c", x.c[k])
        rel = relation(c, turn(p.toss, pick("numbers", "number", i), k), p.lam, o, y["share"])
        name, chi = s.mix(p, x, k, i, j, o, y["share"], (dk, y["d0"], y["d1"]), len(rel))
        s.need(prove_tag=y["tag"] == s.tag(p, "prove", i, j, {a: z for a, z in y.items() if a != "tag"}, name))
        if p.shared:
            f = s.find(i, y["masks"], NM, "batch", True)
            s.need(mask_store=f.store.delta is delta)
            km = s.keys(i, y["masks"], f, "batch")[0]
        else:
            km = kb[NL + NC:]
        s.need(leaf_opens=len(y["path"]) == 2 and climb(H("leaf", p.pid, i, 0 if p.shared else j, b, k, y["salt"], y["d0"]), y["path"], pick("places", "at", k % KB)) == root)
        keys = (np.concatenate([kk, kb[:NL + NC]]) + scal(np.concatenate([dk, y["d0"], y["d1"]]), delta)) % P
        km, U = pack(km.reshape(-1, E, 2)), y["U"]
        if s.keeps("sums end"):
            km, U = km[:DEG - 1], U[:DEG]
        s.need(equation=lambda: ((point(rel, chi, keys, delta) + (at_point(km, delta) if s.forms("masks") else 0) - at_point(U, delta)) % P == 0).all())

    @step("pid", "b", "msgs", "pairs?", "names?", "dk?", "roots?", "o?", "c?", "number?", "at?", "late?", "own?", "kind?")
    def respond(s, pid, b, msgs, pairs=None, late=None, own=None, kind=(), **copy):
        p, x, ks = s.block(pid, b, "proved", "used", "answer once")
        i, k = s.name, x.k
        s.need(all_messages=set(msgs) == set(p.frm))
        if p.ring:
            s.must(pairs, all(residues(y[1], (LINK,)) and 0 <= y[0] < P for y in (pairs or {}).values()))
            s.need(pair_count=tuple(pairs) == p.S, own_listed=i in pairs and pairs[i][0] == x.o[k] and (pairs[i][1] == p.share[k]).all(), second_window=inside(p.level, sum(y[0] for y in pairs.values())))
            s.need(listed_share=all(j in pairs and (pairs[j][1] == y["share"]).all() for j, y in msgs.items()))
            shares, scores = [y[1] for y in pairs.values()], {j: y[0] for j, y in pairs.items()} if s.keeps("list of answer") else x.list
        else:
            shares, scores = [y["share"] for y in msgs.values()] + [p.share[k] if s.keeps("own share") or own is None else own], x.list
        for j, y in msgs.items():
            h = p.other[j] if j in kind and j in p.other else p.heard.get(j) or (late and not s.keeps("all lists") and s.hear(p, j, late[j]))
            if not h or j not in scores:
                raise Refused("not held")
            s.verify(p, x, b, j, h, y, scores[j], copy)
        s.need(link_sum=((sum(shares) - p.links[k]) % P == 0).all())
        parts = [("label content", x.content), ("label attempt", k)] + [("label pool", (p.toss, p.links)), ("label list", pairs)] * p.ring
        label = H("label", [y for rule, y in parts if s.forms(rule)])
        z = x.y[k] + x.c[k][0] * p.entry["share"]
        s.corrupt or s.net.answers.append(NS(i=i, pk=s.key["pk"], p=p, k=k, z=z, c=x.c[k], msg=x.msg, ct=x.ct[k], content=x.content))
        return z + sum((1 if i < j else -1) * s.net.stream(s.key["pairs"][j], 1, "mask", label)[0] for j in p.S if j != i)
