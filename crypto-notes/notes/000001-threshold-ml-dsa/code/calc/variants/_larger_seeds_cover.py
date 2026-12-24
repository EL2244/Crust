"""Coverings with checked rows, and masks from sub-coverings: makers, testers and verifiers that take messages, and the plays.

The family lists sets of holders, the complements of the members U. W goes as its values at d fixed points, beside the value at 0 that each receiver forms.
The set-up, rows, tests, counts and certificates run as steps. Hashes, signatures, ML-KEM and finality are ideal, and values are linear forms over one prime field.
The name comes from the blocks of the set-up, with no block of nonces. Votes carry no signature, and cheaters vote only in their own names. Rows and tests lie in memory.
N = 7, f = 2, d = 3 and s = 1, unless a play says otherwise.
"""
from _hash_seeds_dealt import *
import _hash_seeds_dealt

AUX, SALT = range(101, 140), bytes(32)
pairs = lambda N, f: itertools.combinations(range(N), f)
def separates(fam, N, f): return all(set().union(*missing(fam, C)) == set(range(N)) - set(C) for C in pairs(N, f))
@functools.cache
def sub_cover(fam, N, f, i, cut=0):
    """The keys of party i that give its masks. Two faulty rules: cut = 1 leaves one more key out, and cut = 2 picks among all keys."""
    own = [A for A in fam if i in A or cut == 2]
    for A in list(own):
        if all(len(missing(own, C)) > 1 for C in pairs(N, f) if not set(A) & set(C)): own.remove(A)
    return tuple(own[cut == 1:])
def covers(M, N, f, i): return all(missing(M, C) for C in pairs(N, f) if i not in C)


class CoverNet(SeedNet):
    """With numbers set, streams give numbers in place of forms, so that a cheater can search."""
    numbers = False
    def stream(n, key, count, *label): return np.array([Lin(num(key, label, t)) for t in range(count)], object) if n.numbers else super().stream(key, count, *label)


class Cover(Dealt):
    def profile(s, d):
        N, f, e, fam = len(d["pts"]), d["f"], d["d"], d["fam"]
        s.base(N == 3 * f + 1 and len(set(fam)) == len(fam))
        s.need(size_of_members=all(len(A) == N - e for A in fam), good_family=lambda: good(fam, d["pts"], 2 * f, f) or separates(fam, N, f) and (2 * e <= N or not s.keeps("separation only up to N/2")))
        if d["form"] == "sub": s.need(masks_are_own_keys=all(i in A for i in range(N) for A in sub_cover(fam, N, f, i, d["cut"])), masks_cover=all(covers(sub_cover(fam, N, f, i, d["cut"]), N, f, i) for i in range(N)))
        s.valid, s.tested, s.proof = {}, set(), {}
        return dict(D=2 * f if s.rule("degree of a key") else e + f, T=2 * f + 1, count=e + f + 1 if s.rule("d + f + 1 acknowledgements") else 2 * f + 1, cap=2 * f - e, again=2 * f - e + s.rule("second dealers"))

    at = "all keys at rows and votes"
    def keeps(s, rule): return super().keeps(s.at if rule == "all keys held" else rule)
    def fields(s, d): return [d[k] for k in ("tag", "epoch", "run", "f", "L", "vks", "T", "pts", "d", "cut")] + ([d["form"], d["fam"]] if s.rule("form and family in cid") else [])
    sub_form = property(lambda s: s.desc["form"] == "sub")
    def masks(s, i): return sub_cover(s.desc["fam"], len(s.desc["pts"]), s.desc["f"], i, s.desc["cut"]) if s.sub_form else s.desc["fam"]
    def extra(s, A, rid):
        if not s.sub_form or not s.rule("a value for each key"): return Lin()
        if not s.rule("a word for the value"): return s.mask(A, rid[1], rid, views(s.desc, rid[2])[-1])
        return s.net.stream(s.sub[A][1], 1, "extra", rid[1] if s.rule("maker in the value") else 0, rid[2], rid[3] if s.rule("version in the value") else 0)[0]
    def weight(s, gamma, p): return pow(gamma, p + (not s.sub_form or s.rule("weights from 1")), P)
    def gamma(s, R): return num("gamma", R["rid"], R["digests"], R["checks"], R["c0"] if not s.sub_form or s.rule("the sum under gamma") else 0)
    def value(s, A, rid, M, rho, gamma):
        """D_U for the rows with this label."""
        return s.extra(A, rid) + sum((((s.mask(A, rid[1], rid, x) if A in M else Lin()) + s.part(A, x, rid[1]) * rho) * s.weight(gamma, p) for p, x in enumerate(views(s.desc, rid[2]))), Lin())
    def zero(s, R, gamma): return R["c0"] + sum((c * s.weight(gamma, p) for p, c in enumerate(R["checks"])), Lin())
    def poly(s, rid, M, rho, gamma, a): return sum((s.value(A, rid, M, rho, gamma) * van(A, s.desc["pts"], a) for A in s.sub if rid[1] in A), Lin())
    def salt(s, rid, x): return s.net.F(s.nu(), "salt", rid, x)
    def seal(s, R): return dict(rows=R, sig=s.net.sign(s.sk, "rows", H("rows", R)))
    def endorse(s, R): return dict(v=s.i, sig=s.net.sign(s.sk, "endorse", s.title, H("rows", R)))

    @step("w")
    def make(s, w):
        s.ready(); rid, M = (s.title, s.i, w, s.fresh(24)), s.masks(s.i); X = views(s.desc, w)
        t, b = [s.token(x) for x in X], [sum((s.mask(A, s.i, rid, x) for A in s.sub if A in M), Lin()) for x in X]
        R = dict(rid=rid, digests=[s.net.digest(rid, x, t[p], b[p], s.salt(rid, x)) for p, x in enumerate(X)]); rho = num("rho", rid, R["digests"])
        R |= dict(checks=[b[p] + t[p] * rho for p in range(len(X))], c0=sum((s.extra(A, rid) for A in s.sub), Lin()))
        R["W"] = [s.poly(rid, M, rho, s.gamma(R), a) for a in AUX[:s.desc["d"]]]
        return s.seal(R) | dict(own=s.endorse(R))
    @step("rows", "sig", "M?")
    def test(s, rows, sig, M=None):
        s.at = "all keys at a test"
        try: s.ready()
        finally: del s.at
        R, (title, i, w, _) = rows, rows["rid"]
        s.base(title == s.title and i != s.i and 0 <= i < len(s.desc["vks"]) and len(R["digests"]) == len(R["checks"]) == s.desc["L"] and (s.sub_form or R["c0"] == Lin()))
        s.need(degree_of_W=len(R["W"]) == s.desc["d"])
        s.base(s.net.valid(s.desc["vks"][i], sig, "rows", H("rows", R)) and (i, w) not in s.tested); s.tested.add((i, w))
        if M is None or s.keeps("masks from the description"): M = s.masks(i)
        rho, gamma, a = num("rho", R["rid"], R["digests"]), s.gamma(R), s.desc["pts"][s.i]
        s.base(through([(0, s.zero(R, gamma)), *zip(AUX, R["W"])], a) == s.poly(R["rid"], M, rho, gamma, a))
        return s.endorse(R)
    @step("rows", "words")
    def hold(s, rows, words):
        title = (s.cid, H("blocks", s.cid, s.blocks)); s.base(s.closed(s.blocks) and rows["rid"][0] == title and rising([k["v"] for k in words]))
        s.base(all(0 <= k["v"] < len(s.desc["vks"]) and s.net.valid(s.desc["vks"][k["v"]], k["sig"], "endorse", title, H("rows", rows)) for k in words))
        s.base(len(words) >= s.desc["T"]); s.need(count_for_rows=len(words) >= s.desc["d"] + s.desc["f"] + 1)
        s.valid.setdefault(rows["rid"][1:3], []).append(rows); s.proof[H(rows)] = words[:s.desc["d"] + s.desc["f"] + 1 if s.keeps("the stored proof") else s.desc["T"]]; return True
    @step("i", "w")
    def serve(s, i, w): return [dict(rows=R, words=s.proof[H(R)]) for R in s.valid.get((i, w), ())]
    @step("x")
    def vote(s, x):
        s.ready(); R = s.valid.get((s.i, x // s.desc["L"])); s.base(R)
        return dict(i=s.i, t=s.token(x), salt=s.salt(R[0]["rid"], x))
    @step("x", "votes")
    def accept(s, x, votes):
        w, p = divmod(x, s.desc["L"]); s.base(len(votes) == s.desc["T"] and rising([v["i"] for v in votes]) and all(0 <= v["i"] < len(s.desc["pts"]) for v in votes))
        s.base(all(any(opens(R, p, x, v["t"], v["salt"]) for R in s.valid.get((v["i"], w), ())) for v in votes))
        return through([(s.desc["pts"][v["i"]], v["t"]) for v in votes])


class Covered(World):
    def __init__(w, n, N=7, d=3, bad=None, form="cover", L=2, seed=0, fam=None, cut=0, lasting=None):
        f, pts = (N - 1) // 3, tuple(range(1, N + 1)); fam = fam or family(pts, 2 * f, f, N - d, seed)
        if bad is None: r = max(r for r, A in enumerate(fam) if A[r % len(A)] == 0); bad = (0, *[j for j in fam[r] if j][:f - 1])
        super().__init__(n, Cover, dict(form=form, tag=b"chain", epoch=1, run=0, T=2 * f + 1, f=f, d=d, L=L, pts=pts, fam=fam, cut=cut), bad, lasting); w.false = []
    def spread(w, m, silent=(), **more):
        """Rows go to all, the cheaters sign whatever comes, and rows with enough signatures are handed on."""
        if not m: return False
        [p.ready() for p in w.P if p.corrupt]
        R, i = w.n.show(m)["rows"], m["rows"]["rid"][1]
        words = [k for p in w.P if p.i not in silent for k in [p.endorse(R) if p.corrupt else m.get("own") if p.i == i else p.test(rows=R, sig=m["sig"], **more)] if k]
        return all([p.hold(rows=R, words=words) for p in (w.voter, *w.P)][:1])
    def rows(w, win=0, silent=(), who=None):
        return [w.spread(p.make(w=win), silent) for p in w.P if p.i not in silent and (who is None or p.i in who)]
    def votes(w, x, who=None): return [v for p in w.P if who is None or p.i in who for v in [w.n.show(p.vote(x=x)) if (p.i, x // w.desc["L"]) in p.valid else None] if v]
    def seeds(w, x, V): return {s for S in itertools.combinations(V, w.desc["T"]) if rising([v["i"] for v in S]) for s in [w.voter.accept(x=x, votes=list(S))] if s is not None}
    def two(w, x=0, late=True, skip=()):
        if late: w.late()
        w.rows(who=[p.i for p in w.P if p.i not in skip]); return w.up and len(w.seeds(x, sorted(w.votes(x) + w.false, key=lambda v: v["i"]))) > 1
    def seed(w, x): return through([(w.desc["pts"][p.i], p.token(x)) for p in w.P][:w.desc["T"]])
    def early(w, again=False):
        """All views but the last are open, and f honest votes of the last are out."""
        L, H = w.desc["L"], [p.i for p in w.honest]; w.rows(who=H)
        if again: [w.restart(i, lose=True) for i in H]; w.late(); [w.n.show(p.make(w=0)) for p in w.honest]
        [w.n.show(p.token(x)) for p in w.honest for x in range(L - 1)]
        return any(w.n.learns(w.seed(L - 1), [w.P[i].token(L - 1) for i in S]) for S in itertools.combinations(H, w.desc["f"]))
    def bent(w, finish):
        """The cheater pins its token plus 1 in view 0. finish completes the rows after rho."""
        p = w.P[w.bad[0]]; p.ready(); rid, M = (p.title, p.i, 0, p.fresh(24)), p.masks(p.i); X = views(p.desc, 0)
        t, b = [p.token(x) + (x == 0) for x in X], [sum((p.mask(A, p.i, rid, x) for A in p.sub if A in M), Lin()) for x in X]
        R = dict(rid=rid, digests=[H("digest", rid, x, t[x], b[x], SALT) for x in X]); rho = num("rho", rid, R["digests"])
        R |= dict(checks=[b[x] + t[x] * rho for x in X], c0=sum((p.extra(A, rid) for A in p.sub), Lin())); more = finish(p, R, M, rho) or {}
        w.false = [dict(i=p.i, t=t[0], salt=SALT)]; w.spread(p.seal(R), **more); return w.two(skip=(p.i,))


def true_W(p, R, M, rho): R["W"] = [p.poly(R["rid"], M, rho, p.gamma(R), a) for a in AUX[:p.desc["d"]]]
def long_W(p, R, M, rho): g = p.gamma(R); at = [(0, p.zero(R, g))] + [(a, p.poly(R["rid"], M, rho, g, a)) for a in p.desc["pts"]]; R["W"] = [through(at, a) for a in AUX[:len(at) - 1]]
def fitted_W(w):
    """W has degree d, fits the false sum at 0 and is true at d honest points."""
    def finish(p, R, M, rho):
        g, d = p.gamma(R), p.desc["d"]; at = [(0, p.zero(R, g))] + [(a, p.poly(R["rid"], M, rho, g, a)) for a in [p.desc["pts"][i] for i in range(w.N) if i not in w.bad][:d]]
        R["W"] = [through(at, a) for a in AUX[:d]]
    return w.bent(finish)
def late_sum(p, R, M, rho): g = p.gamma(R); R["c0"] = R["c0"] + p.poly(R["rid"], M, rho, g, 0) - p.zero(R, g); true_W(p, R, M, rho)
def same_weight(p, R, M, rho): R["c0"] = R["c0"] - rho; true_W(p, R, M, rho)
def run(play, **a):
    def go(n): w = Covered(n, **a); return w.setup() and play(w)
    return go
def false_key(w):
    p = w.P[w.bad[0]]; p.ready(); A = next(A for A in p.sub if set(w.bad) <= set(A)); k = {A: p.subkeys(p.title, A, p.fresh())}; ready = p.ready
    p.ready = lambda: (ready(), p.sub.update(k)); return w.two()
def picked_masks(n):
    """On numbers. The cheater picks its masks after rho, so that their sum fits a false token in view 0."""
    n.numbers = True; w = Covered(n, form="sub"); w.setup(); p = w.P[w.bad[0]]; p.ready(); own = sorted(p.sub)
    for _ in range(60):
        rid = (p.title, p.i, 0, p.fresh(24)); D = [H("digest", rid, 0, p.token(0) + 1, Lin(5), SALT), p.fresh()]; rho = num("rho", rid, D); u = [p.mask(A, p.i, rid, 0).c.get(0, 0) for A in own]
        M = next((tuple(A for k, A in enumerate(own) if m >> k & 1) for m in range(1 << len(own)) if sum(x for k, x in enumerate(u) if m >> k & 1) % P == (5 + rho) % P), None)
        if M: break
    R = dict(rid=rid, digests=D, checks=[sum((p.mask(A, p.i, rid, x) for A in M or ()), Lin()) + p.token(x) * rho for x in (0, 1)], c0=sum((p.extra(A, rid) for A in own), Lin())); true_W(p, R, M or (), rho)
    w.false = [dict(i=p.i, t=p.token(0) + 1, salt=SALT)]; w.spread(p.seal(R), M=M or ()); return w.two(skip=(p.i,))
def lacking(n):
    w = Covered(n); d = w.bad[0]; p = w.P[d]; A = p.sets(0, d)[-1]; h = [i for i in A if i not in w.bad][0]
    w.attempt(0, tap=lambda g: g if (g["d"], g["v"]) != (d, h) else None); w.close(w.entries(0)); ready, mine = p.ready, [B for B in p.sets(0, d) if h in B]
    p.ready = lambda: (ready(), [p.sub.pop(B) for B in mine]); return w.two(late=False)
def one_holder(w):
    """One cheater, the last party. It spends the test of party 0 on other rows, and shows its own signature to party 1 alone.
    The others count all honest signatures, which are repeated, beside those of the proof that party 1 serves. True if party 1 alone accepts a certificate."""
    w.rows(who=range(6)); c = w.P[6]; other, m = c.make(w=0), c.make(w=0); w.P[0].test(rows=other["rows"], sig=other["sig"])
    seen = [k for p in w.honest for k in [p.test(rows=m["rows"], sig=m["sig"])] if k]; [p.hold(rows=m["rows"], words=seen + [m["own"]]) for p in (w.P[1], c)]
    for p in w.honest:
        for a in w.P[1].serve(i=6, w=0): p.hold(rows=a["rows"], words=sorted({k["v"]: k for k in seen + a["words"]}.values(), key=lambda k: k["v"]))
    V = w.votes(0, who=(1, 2, 3, 4, 6))
    return [p.i for p in w.honest if p.accept(x=0, votes=V) is not None] == [1]
def no_vote(w): w.rows(who=[p.i for p in w.honest]); return any(w.n.learns(p.token(x)) for p in w.honest for x in (0, 1))
def one_silent(n):
    w = Covered(n); A = w.desc["fam"][0]; w = Covered(n, bad=A[1:2]); w.attempt(0); w.close([e for e in w.entries(0) if e["d"] != A[0]]); w.attempt(1, w.bad); return not w.close(w.entries(1))
def side_by_side(n):
    """Two descriptions of one run differ in the family. Parties keep their records, and one cheater carries acknowledgements from the first to the second."""
    w = Covered(n, bad=(0,)); w.attempt(0); v = Covered(n, lasting=w.lasting, seed=3, bad=w.bad)
    for p, q in zip(v.P, w.P): p.disk = q.disk; p.join(desc=v.desc)
    v.close([e for e in w.entries(0) if e["d"] in v.voter.dealing(0)]); return v.lost()
def one_served(n):
    """One cheater deals to the parties outside a set and to one holder, which gives T acknowledgements, and falls silent."""
    w = Covered(n, bad=(0,)); p = w.P[0]; A = p.sets(0, 0)[-1]; w.attempt(0, tap=lambda g: g if g["d"] != 0 or g["v"] not in A[2:] else None)
    w.close(sorted([e for e in w.entries(0) if e["d"]] + [w.entry(0, 0, p.digest(0, 0, p.lists[0, 0]["C"]), w.N)], key=lambda e: e["d"])); return w.lost()
def silent(k):
    """After the set-up k parties fall silent. True if no rows become valid and nobody can vote."""
    def go(n): w = Covered(n, bad=tuple(range(k))); return w.setup() and not any(w.rows(silent=w.bad)) and not w.votes(0)
    return go
def other_size(n):
    fam = family(tuple(range(1, 8)), 4, 2, 4); w = Covered(n, bad=(), fam=fam + ((0, 1, 2),)); return w.setup() and not all(w.rows())
@functools.cache
def separating():
    """A family of sets of three among seven that separates and is not good."""
    r, sets = random.Random(5), list(itertools.combinations(range(7), 3))
    return next(fam for _ in range(10 ** 4) for fam in [tuple(sorted(r.sample(sets, 17)))] if separates(fam, 7, 2) and not good(fam, tuple(range(1, 8)), 4, 2) and len({A[k % 3] for k, A in enumerate(fam)}) == 7)
def each_pair(play, **a):
    """The play for each set of two cheaters, until it works."""
    def go(n):
        for C in pairs(7, 2):
            m = CoverNet(1, n.drop); w = Covered(m, bad=C, **{k: v() if callable(v) else v for k, v in a.items()}); out = w.setup() and play(w); n.met |= m.met; n.refused += m.refused
            if out: return True
        return False
    return go
def honest(N, d, form, silent):
    def go(n):
        w = Covered(n, N, d, bad=silent, form=form); ok = w.setup(silent=silent); w.restart(w.honest[0].i); w.late(silent); valid = w.rows(silent=silent); S = w.seeds(0, w.votes(0)); w.late(); [p.ready() for p in w.P]
        H, f = w.honest, w.desc["f"]; k = w.desc["T"] - len(silent); shut, opened = (w.n.learns(w.seed(1), [p.token(1) for p in H[:j]]) for j in (k - 1, k))
        print("coverings, N = %d, d = %d, masks from %s, %d silent: %d sets, %d blocks, %d of %d row sets valid, %d seed; hidden one vote short: %s; open at that vote: %s" % (N, d, "sub-coverings" if form == "sub" else "all keys", len(silent), len(w.desc["fam"]), len(w.chain.blocks), sum(valid), len(valid), len(S), not shut, opened))
        return ok and all(valid) and len(S) == 1 and not shut and opened
    return go


rows, idle = _hash_seeds_dealt.plays(lambda n, bad=None: Covered(n, bad=bad)); by = {r: p for r, _, p in rows}
one = {r: p for r, _, p in _hash_seeds_dealt.plays(lambda n, bad=None: Covered(n, bad=bad or (0,)))[0]}
weak = lambda: tuple(A for A in family(tuple(range(1, 8)), 4, 2, 4) if 0 in A or 1 in A or 6 not in A)
HONEST = [honest(7, 3, "cover", (2,)), honest(7, 3, "sub", (2,)), honest(7, 4, "cover", ()), honest(10, 4, "cover", (1, 5)), honest(10, 4, "sub", (1, 5))]
TABLE = [("size of members", "members of d parties (honest rows fail)", [other_size]), ("good family", "a good family (opens early)", [each_pair(Covered.early, fam=weak)]),
         ("separation only up to N/2", "separation serves only up to N/2 (opens early)", [each_pair(Covered.early, fam=separating, d=4)]),
         ("form and family in cid", "form and family in cid (a key is lost, beside a second description for one run)", [side_by_side]), ("degree of a key", "a polynomial of degree s from a key (two seeds, with no cheater)", [run(Covered.two, bad=())]),
         ("d + f + 1 acknowledgements", "d + f + 1 acknowledgements in place of T (a key is lost, beside f > s cheaters)", by["count of acknowledgements"]), ("second dealers", "s + 1 second dealers (stall)", [one_silent])]
TABLE += [(r, "as the base: " + t, one[r] if "lost)" in t else p) for r, t, p in rows if r != "second dealers"]
TABLE += [("all keys at a test", "as the base: a test only with all keys (two seeds)", [lacking]), ("all keys at rows and votes", "as the base: rows and votes only with all keys (two seeds)", [lacking]),
          ("the stored proof", "d + f + 1 signers in a stored proof (one honest party alone accepts a certificate)", [run(one_holder, bad=(6,))]), ("a word for the value", "a word of its own for the value of a key (opens early)", [each_pair(Covered.early, form="sub")]), ("degree of W", "the degree of W (two seeds)", [run(lambda w: w.bent(long_W))]),
          ("count for rows", "d + f + 1 signatures on rows in place of T (two seeds)", [run(false_key), run(fitted_W)]),
          ("masks cover", "the masks of a party cover (an honest token shows with no vote)", [each_pair(no_vote, form="sub", cut=1)]), ("masks are own keys", "the masks of a party come from its own keys (an honest token shows with no vote)", [each_pair(no_vote, form="sub", cut=2)]),
          ("masks from the description", "masks from the description (two seeds, on numbers)", [picked_masks]),
          ("a value for each key", "one more value for each key (opens early)", [each_pair(Covered.early, form="sub")]), ("maker in the value, version in the value", "the label in this value (opens early)", [each_pair(Covered.early, form="sub")]),
          ("version in the value", "the version in this value (opens early, on second rows)", [each_pair(lambda w: w.early(True), form="sub")]),
          ("the sum under gamma", "the sum of these values under gamma (two seeds)", [run(lambda w: w.bent(late_sum), form="sub")]), ("weights from 1", "weights of views from the first power (two seeds)", [run(lambda w: w.bent(same_weight), form="sub")])]
IDLE = [(r, "" + t, p) for r, t, p in idle] + [("maker in the value", "the maker in this value, beside the fresh version", [each_pair(Covered.early, form="sub")]),
                                                  ("d + f + 1 acknowledgements", "d + f + 1 acknowledgements in place of T, beside s cheaters", [one_served])]
LIMITS = [("s + 1 silent parties, no more than f, stop the rows and the votes", silent(2), silent(1))]
