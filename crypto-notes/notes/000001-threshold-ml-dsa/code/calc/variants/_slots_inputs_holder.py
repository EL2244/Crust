"""A holder of proofs/exact-on-slots.md: Tables A and B. No row drops a test by must(). Most of them belong to the base files, and those named patterns and sharings to rows A3, A5, A11 and C1."""
from _slots_inputs_engine import *

def must(ok, why):
    if not ok: raise Refused(why)
def even(n, k): return tuple(n * i // k for i in range(k))
def profile(N, f, kappa, M=None, T=None, **more):
    """A profile, as the caller hands it over. A pattern lists the first place of each slot."""
    M = M or N; T = T or M; every = tuple(range(1, N + 1)); full = T == M
    return dict(N=N, f=f, M=M, T=T, kappa=kappa, nS=f + 1, flag=full, flat=T > 3 * f, approve=full, packs=("top", "fetch") * full, multi=False, cut=None, tests="spread" if full else "home", wide=False, tight=False,
                unpacked=False, again=True, slots={fam: tuple(spot(N, fam, s) for s in range(kappa)) for fam in (0, 2, 3)}, anchors=anchors(every, kappa, M - f),
                w1=even(1536, kappa), x=even(1536, kappa), m=even(1536, kappa), y=even(1280, kappa)) | more
def terms(p, sets): return (p.N, p.f, p.M, p.kappa, p.slots, sets)
def key_slots(p):
    """A6: the slots of each polynomial of the key modulo q."""
    if "low" not in p.packs: return {i: (0,) for i in range(11)}
    at = np.concatenate([ranged(p.y, 1280), ranged(p.x, 1536)]).reshape(11, 256)
    return {i: tuple(sorted({0} | set(map(int, at[i])))) for i in range(11)}
def facts(kid, su, prep, O): return (kid, su, tuple(sorted(prep)), O and tuple(sorted(O)))
ROOT = 1862315      # a cube to this power is its root in the group of cubes
UNITS = np.array(sorted((pow(10, i * (Q - 1) // 3, Q) for i in range(3)), key=lambda x: ((x - x * x) * pow(1898495, -1, Q) + 1) % Q))      # a over this root, for the trits -1, 0 and 1
def tests_of(p, J, sb, index): return (np.arange(J) + index) % p.kappa if p.tests == "spread" else np.full(J, sb)


class Holder(kit.Party):
    def __init__(s, net, j, ideal, corrupt=False):
        super().__init__(net, j, corrupt); s.j, s.ideal, s.store, s.approved = j, ideal, Box(setups=Held(), keys=Held()), set(); s.keys = Held(); s.forget()
    def forget(s): s.mem, s.salts, s.work, s.kept, s.past = Held(), None, Held(), None, {}
    def uses(s, rule):
        """For rules on how a value is formed. A cheater forms values as the honest parties do."""
        s.net.met.add(rule); return rule not in s.net.drop

    # Table A
    @kit.step("profile")
    def take(s, profile):
        p = Box(**profile); N, f, M, T, k = p.N, p.f, p.M, p.T, p.kappa; every = tuple(range(1, N + 1)); fixed = T == M or p.flag; low = "low" in p.packs
        must(2 * f < T <= M <= N and f < p.nS <= T and (fixed or 2 * T - M > f) and (fixed or not p.approve) and (T > 3 * f or not p.flat), "sizes")
        must(p.cut is None or all(len(set(p.cut[W])) == len(p.cut[W]) >= n and all(0 <= c < WIDTH[W] for c in p.cut[W]) for W, n in (("K", 160), ("P", 16), ("F", 7))), "coordinates")
        apart = lambda fam: len(p.slots[fam]) == k and p.slots[fam][0] == 0 and len(set(p.slots[fam]) | set(every)) == k + N
        s.need(kappa_under_the_degree=k <= M - 2 * f, kappa_under_a_half=k <= f + 1, slots_apart_in_bits=apart(0), slots_apart_modulo_q=apart(2), slots_apart_modulo_p=apart(3),
               anchors=all(len(set(a)) == k and set(a) <= set(every) for a in p.anchors) and all(any(set(a) <= set(h) for a in p.anchors) for h in combinations(every, M - f)),
               packed_only_among_all=T == M or not p.packs, Shift_not_packed="shift" not in p.packs, Band_not_packed="band" not in p.packs, approval_for_Top=p.approve or "top" not in p.packs,
               one_pattern=not low or p.x == p.m)
        must(set(p.packs) <= {"top", "fetch", "low", "shift", "band"} and all(len(x) == k and x[0] == 0 and list(x) == sorted(x) for x in (p.w1, p.x, p.m, p.y)), "patterns")
        p.fixed, p.late = fixed, p.flag and p.flat; s.prof, s.points = p, Points(p, s.j, *s.ideal.lasting(s.j))
        return True
    @kit.step("salts", "form", "anchors?")
    def set_up(s, salts, form, anchors=None):
        p = s.prof; must(form == "packed" or p.unpacked, "form")
        s.need(anchors_from_the_profile=anchors in (None, p.anchors)); sets = () if form != "packed" else anchors or p.anchors; su = digest("set-up", terms(p, sets), salts)
        s.store.setups[su] = Box(anchors=sets, covers={b: s.ideal.cover_key(su, b) for b in family(sets, s.points.all) if s.j in b})
        return su
    def packs(s, su, rule):
        """Whether this set-up serves packed places."""
        x = s.store.setups[su]
        s.need(**{rule + "_anchors": len(x.anchors) > 0, rule + "_keys": all(b in x.covers for b in family(x.anchors, s.points.all) if s.j in b)})
        return x.covers
    @kit.step("su", "salts", "number")
    def generate(s, su, salts, number):
        p, x = s.prof, s.store.setups[su]; pack = (p.N == p.M or not s.uses("packed key among all")) and (len(x.anchors) > 0 or not s.uses("key generation anchors")); covers = x.covers if pack else {}
        s.need(key_generation_keys=not pack or all(b in x.covers for b in family(x.anchors, s.points.all) if s.j in b))
        rid = digest("key", su, terms(p, None), salts, number)
        return s.begin(rid, Steps(s, p, s.points.all, rid, covers), lambda t: s.make_key(t, su, number, pack))
    def make_key(s, t, su, number, pack):
        must((yield from t.macs("join", t.prep)) or s.corrupt, "Join")
        p, got = s.prof, s.ideal.key(t.g0, s.j); t.rid, t.lab = t.g0, "key"; home, by = ranged(even(2816, p.kappa), 2816), None if pack else t.prep; qs, every = key_slots(p), range(p.kappa)
        a, two = got.a, lanes(np.tile(home, 2), 5632); t.log["x", ("square", 0)] = a      # trits as in section 6 of specs/seed-engine.md: keep a^2, then open a^3
        square = t.put("kept", P, ("square", 0), 5632, [piece(u, i, [(a[i], a[i])]) for u, i in two], by, also=() if p.again else every); yield from t.round()
        cube = t.put("open", P, ("cube", 0), 5632, [piece(u, i, [(a[i], square.v[i])]) for u, i in two], by); yield from t.round()
        must((P.power(cube.e, (Q - 1) // 3) == 1).all(), "cube"); inv = P.power(cube.e, (Q - 1) // 3 - ROOT)
        def coefficients(x, x2): trit = (x * inv - x2 * inv % Q * inv) % Q * pow(1898495, -1, Q) % Q; return (3 * trit[:2816] + trit[2816:]) % Q
        if p.again:
            at = None if s.uses("own mask of a coefficient") else np.arange(2816) % 256
            q_, p_ = (t.put("kept", r, ("again", r.name), 2816, linear(home, x), by, also=every, at=at) for r, x in ((P, coefficients(a, square.v)), (N_, got.p))); yield from t.round()
        ok = yield from t.checked(t.rows, p.N > 3 * p.f); must(ok, "Verdict")
        wq, wp = (q_.w, p_.w) if p.again else ([coefficients(x, x2) for x, x2 in zip(got.each, square.w)], got.ps); kid = digest("kid", t.g)
        s.store.keys[kid] = Box(su=su, number=number, pub=got.pub, q=[(i, u, wq[u].reshape(11, 256)[i]) for i in range(11) for u in qs[i]], p=[(i, u, wp[u].reshape(11, 256)[i]) for i in range(11) for u in every])
        s.load(kid)
        return kid
    def load(s, kid, order=None):
        x, qs = s.store.keys[kid], key_slots(s.prof); at = lambda u: u if order is None else order[u]
        key = Box(su=x.su, pub=x.pub, q=Held({(i, u): v for i, u, v in x.q}), p=Held({(i, at(u)): v for i, u, v in x.p}))
        must(all((i, u) in key.q for i in qs for u in qs[i]) and len(key.p) == 11 * s.prof.kappa, "sharings"); s.keys[kid] = key
    @kit.step("order?")
    def restart(s, order=None):
        s.need(slot_in_the_store=order is None); s.forget(); s.keys = Held()
        for kid in s.store.keys: s.load(kid, order)
        return True
    def approve(s, kid, M): s.approved.add((kid, M))      # a word of the application

    def begin(s, name, t, prog): t.flow = prog(t); s.work[name] = t; return s.advance(t, None)
    def advance(s, t, reply):
        try: return t.flow.send(reply)
        except StopIteration as end: s.work.pop(t.g0, None); s.past[t.g0] = t; return dict(end=end.value)
        except Refused: s.work.pop(t.g0, None); s.past[t.g0] = t; raise
    @kit.step("id", "values?", "sums?", "mac?")
    def take_reply(s, id, **reply): return s.advance(s.work[id], reply)
    def reply(s, **msg):      # a refused reply ends the work that it names
        out = s.take_reply(**msg)
        if out is None: s.close(id=msg.get("id"))
        return out
    def close(s, id):
        if id in s.work: t = s.past[id] = s.work.pop(id); t.flow.close()

    # Table B
    # A tag names a sharing of the nonce of K: 0 is y, and 1 is the spread y of lever (b). With B14 dropped, a step acts on the sharing that the batch of the attempt has named.
    def state(s, k, tag): return k.state[tag if not s.uses("marks on all sharings") else 0]
    def mark(s, k, tag, state, att=None): k.state[tag if not s.uses("marks on all sharings") else 0] = (state, att)
    def erase(s, name, tag, close=False):
        """At a close, B14 and C14 each ask that all sharings go."""
        k, whole = vars(s.mem[name]), s.uses("erasure of all sharings") | (close and s.uses("a close erases all sharings"))
        if not whole: k.pop(("y", "y2")[tag], None)
        if whole or not k.keys() & {"y", "y2"}: del s.mem[name]
    def shut(s, a):
        """To close an attempt: erase it with its F, free its K if this is still bound to it, and erase K if it is spent."""
        A = s.mem.get(a) if s.corrupt else s.mem.pop(a, None); k = A and s.mem.get(A.K)
        if k and s.state(k, A.tag) == ("bound", a): s.mark(k, A.tag, "free")
        if k and not s.corrupt and s.state(k, A.tag)[0] == "spent": s.erase(A.K, A.tag, close=True)
    @kit.step("kid")
    def salt(s, kid): s.keys[kid]; s.salts = (kid, s.fresh(64)); return s.salts[1]
    @kit.step("kid", "su", "prep", "salts", "O", "form", "count", "gates", "carry", "slots", "carried?")
    def join(s, **req):
        q, p, mem = Box(**req), s.prof, s.mem; key = s.keys[q.kid]; new = q.count - len(q.carry); parts = [(mem[n], tag) for n, tag in q.carry]
        must(q.su == key.su and s.salts and s.salts[0] == q.kid and q.salts.get(s.j) == s.salts[1] and set(q.salts) == set(q.prep) and s.j in q.prep and len(set(q.prep)) == len(q.prep), "salt")
        must(0 <= new and [len(q.slots[x]) for x in ("K", "F", "attempt", "gate")] == [new, q.count, q.count, q.gates] and (q.O is None) == (p.T == p.M or not p.flag), "counts")
        must(q.form == "packed" or p.unpacked, "form"); must(all(n[1] == "K" for n, _ in q.carry) and all(tag in k.state for k, tag in parts), "kinds"); must(all(hasattr(k, "y") for k, _ in parts), "holds")
        must(s.corrupt or all(s.state(k, tag)[0] in ("free", "bound") and k.facts == facts(q.kid, q.su, q.prep, q.O) for k, tag in parts), "free"); must(len(set(q.carry)) == len(q.carry), "once")
        named = [x for pair in q.slots["K"] for x in pair] + list(q.slots["F"]) + list(q.slots["attempt"]) + list(q.slots["gate"]); must(all(x in range(256) for x in named), "byte")
        if "carried" in req and s.keeps("slot of a carried part"): raise Refused("slot of a carried part")
        sr = [req.get("carried", {}).get(n, int(k.y.s)) for (n, _), (k, _) in zip(q.carry, parts)] + [b for _, b in q.slots["K"]]
        s.need(M_preparers=len(q.prep) == p.M, name_covers_all_sharings=not any(tag for _, tag in q.carry), slot_range=all(x < p.kappa for x in named), one_slot_of_residues=sr == list(q.slots["F"]))
        covers = s.packs(q.su, "batch") if q.form == "packed" else {}
        rid = digest("name", req); s.salts = None
        for k, tag in parts:
            old = s.state(k, tag); s.mark(k, tag, "locked", rid)
            if old[0] == "bound": s.shut(old[1])
        [s.points.more(x) for x in named]; s.ideal.joined(rid, s.j, q)
        return s.begin(rid, Steps(s, p, q.prep, rid, covers), lambda t: s.batch(t, q, key, parts, sr))
    def batch(s, t, q, key, parts, sr):
        p, rid, by, at = s.prof, t.g0, None if q.form == "packed" else t.prep, s.points.more; t.rid, t.lab, t.cut = rid, "batch", p.cut; low, ties, passed = "low" in p.packs, {F: [], W_: []}, False
        try:
            must((yield from t.macs("join", t.prep)) or s.corrupt, "Join")
            got = s.ideal.sources(rid, s.j); yK = [k.y.v for k, _ in parts] + [x.y.v for x in got.K]; D, xi = [], []
            for i in range(q.count):
                x = ((Q - 1) // 2 - 16 * intt(mat(key.pub.A, ntt(np.concatenate([yK[i], got.F[i].y.v]))))).ravel() % Q; xi.append(lambda u, i=i: t.draw(P, "src", ("xi", i), 1536, slot=u))
                D.append(t.put("open", P, ("D", i), 1536, linear(at(sr[i]), (x - xi[i](at(sr[i]))) % Q), by))
            home = [ranged(p.m, 1536) if low else np.full(1536, at(u)) for u in q.slots["gate"]]; S, lead = [Box() for _ in home], q.prep[:p.f + 1]
            mu = [t.draw(P, "src", ("mu", i), 1536, slot=u) for i, u in enumerate(home)]
            for i, u in enumerate(home):
                term = lambda i=i, u=u: (got.own[i] - t.keys.lagrange(2, s.j, lead)[u if s.uses("weight of mu at its slot") else 0] * mu[i]) % Q
                t.place("sum", P, ("gate", i), 1536, lead, term, lambda e, i=i: setattr(S[i], "e", e))
            yield from t.round()
            more = s.ideal.rounded(rid, s.j, [d.e for d in D]); W1 = []
            for i, A in enumerate(more):
                sb, sp = at(q.slots["attempt"][i]), tests_of(p, 26, at(q.slots["attempt"][i]), i)
                W1.append(t.put("kept", B, ("digit", i), 6144, linear(sb, A.w1.v), by, also=[np.tile(ranged(p.w1, 1536), 4)] * ("top" in p.packs)))
                t.log["x", ("square", i)] = A.V.v; t.put("kept", N_, ("square", i), 26, [piece(u, k, [(A.V.v[k], A.V.v[k])]) for u, k in lanes(sp, 26)], by)      # stands for the powers of the digits
                have = np.tile(A.have, 6) if s.uses("zero forms") else 1
                t.put("open", B, ("theta", i), 156, linear(sb, (A.place.v ^ A.bits.v) * have), by)
            yield from t.round()
            ties[F] = [(("y", "K", i), x.y) for i, x in enumerate(got.K)] + [(("y", "F", i), x.y) for i, x in enumerate(got.F)] + [(("gate", i), Box(v=(mu[i] + S[i].e) % Q, s=u)) for i, u in enumerate(home)]
            ties[W_] = [(("zeta", "K", i), x.Kzeta) for i, x in enumerate(got.K)] + [(("zeta", "F", i), x.Fzeta) for i, x in enumerate(got.F)] + [(("zeta", "w", i), x.wzeta) for i, x in enumerate(more)]
            gaps = {}
            for W, rows in ties.items():      # the link is ideal: it gives the weighted sum of the numbers on bits, in slot 1
                gap, asked, count = {}, [], Counter()
                for name, x in rows:
                    kind = name[:-1], int(np.ravel(x.s)[0]); count[kind] += 1      # with the rule dropped, ties are numbered inside each slot
                    lam = values(W, x.v.size, None, "tie", t.key, name if s.uses("weights of a tie") else (kind[0], count[kind]))
                    for u, k in lanes(x.s, x.v.size):
                        if u == 0 or s.uses("parts of ties modulo " + "pq"[W is F]): gap[u] = W.sub(gap.get(u, W.zero(1)), W.total(W.sc(x.v.ravel()[k], lam[k])))
                        if u == 0 or s.uses("link over all ties modulo " + "pq"[W is F]): asked.append((name, k, lam[k]))
                gap[0] = W.add(gap.get(0, W.zero(1)), s.ideal.link(rid, s.j, W.name, asked)); gaps[W] = gap
            ok = yield from t.checked(t.rows, p.M > 3 * p.f, gaps); must(ok, "Verdict"); passed, made, record = True, [], facts(q.kid, q.su, q.prep, q.O)
            def hold(kind, i, x, state): x.name, x.facts, x.state = (t.g, kind, i), record, state; s.mem[x.name] = x; made.append(x.name); return x
            names = list(q.carry) + [(hold("K", i, x, {0: ("locked", rid)} | ({1: ("free", None)} if low else {})).name, 0) for i, x in enumerate(got.K)]
            for i, u in enumerate(home): hold("gate", i, Box(m=Box(v=(mu[i] + S[i].e + got.set[i]) % Q, s=u)), "free")
            for i, A in enumerate(more):
                x = Box(**{k: v for k, v in (vars(A) | vars(got.F[i])).items() if k not in ("V", "bits", "place", "have")}); x.K, x.tag = names[i]
                x.w1 = Box(v=W1[i].v, s=at(q.slots["attempt"][i]))
                if "top" in p.packs: x.top = Box(v=W1[i].w[0], s=np.tile(ranged(p.w1, 1536), 4))
                if low: x.x = Box(v=(D[i].e + xi[i](ranged(p.x, 1536))) % Q, s=ranged(p.x, 1536))
                k = s.mem.get(x.K)
                if k and A.have.all(): hold("attempt", i, x, "ready"); s.mark(k, x.tag, "bound", x.name)
                elif k: s.mark(k, x.tag, "free")
            return made
        finally:
            for (n, tag), (k, _) in zip(q.carry, parts):
                if not passed and s.state(k, tag) == ("locked", rid) and n in s.mem: s.erase(n, tag)
