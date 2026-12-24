"""Tools of the adversary and plays on keys, dealing and profiles, for large_engine_inputs.py."""
from _engine_inputs_rules import *
from large_forms_inputs import kernel

KEY = dict(single=("F", "whole", True, [4242]), packed=("F", "whole", False, [77, 99]), equal=("F", "equal", False, [555]), k1=("F", "equal", False, [31]), k2=("F", "equal", False, [32]),
           bits=("E", "lanes", False, [1, 0, 1, 1, 0, 0, 1, 0]), whole=("E", "whole", False, [1, 0, 1, 1, 0, 1, 1, 0] * 2))
COLS = lambda *rings: tuple((r, k) for r in rings for k in [("src", d, g) for d in ("lanes", "whole", "equal") for g in (False, True)] + [("zero", False), ("zero", True), ("lift",)] + [("bundle", a) for a in ("gate", "turn", "cut", "copy", "one")])
inv = lambda x: pow(int(x), -1, Q)


def world(n, **a): w = World(n, **a); w.pts = w.key(**KEY); return w
def at_slot(w, pts, who, s, r="F"): g = w.pf.G(r); return g.slots(mm(np.array(pts).reshape(1, -1) % g.R.mod, g.through(0, tuple(who)), g.R.mod).reshape(w.pf.M, -1))[s]


def forms(r, want):
    """The words of these deals as linear forms in the values of streams. A value is named by its key and its position, as the rules in force give them."""
    pf, on, names, known, out = r.pf, r.on, {}, {}, {}
    spy = {j: r.w.p[j] for j in r.w.bad}
    def var(p, a, c, label, shape, draw):
        who = sorted({p, a, c}); key = tuple(who) if len(who) < 3 or on("names of groups") else (who[0], who[1], sum(1 << x for x in who) % 32)
        ids = np.array([names.setdefault((key, label, i), len(names)) for i in range(int(np.prod(shape)))]).reshape(shape)
        for j, s in spy.items():
            rec = s.store["runs"][r.req["run"]]
            if j in who and len(who) == 2 or len(who) == 3 and key in rec["groups"]: known.update(zip(ids.flat, draw(rec["groups"][key] if len(who) == 3 else rec["keys"][sum(who) - j]).flat))
        return ids
    for label, ring, kind, p, n, at in deals(r.pr):
        if label not in want: continue
        S, piv, who, left, use, Hc = pf.system(ring, kind, p); rows = [[{} for _ in who] for _ in range(n)]
        if wedged(pf, ring, kind, p, at):
            for d in range(-(-n // len(left))):
                for a, c in [(a, c) for a in range(pf.M) for c in range(a, pf.M)]:
                    A, C = np.flatnonzero(who[use] == a), np.flatnonzero(who[use] == c); one = not on("both columns in the position")
                    if not len(A) or not len(C): continue
                    lab = ("pairs", p if on("dealer in the position of a pair") else "", at, d if on("deal in the position") else "", a, c)
                    ids = var(p, a, c, lab, (1, 1) if one else (len(A), len(C)), lambda k: RINGS[ring].rnd((1, 1) if one else (len(A), len(C)), k, "pairs", r.rid, lab[1], ring, at, lab[3], a, c)) + np.zeros((len(A), len(C)), int)
                    for i, x in enumerate(A):
                        for t, y in enumerate(C):
                            for k in range(min(len(left), n - d * len(left))) if a != c or i < t else ():
                                for col, h in ((x, Hc[k, y]), (y, -Hc[k, x])):
                                    if h: row = rows[d * len(left) + k][use[col]]; row[ids[i, t]] = row.get(ids[i, t], 0) + int(h)
        else:
            for l in range(pf.M):
                cols = np.flatnonzero(who == l); lab = ("deal", p if on("dealer in the position") else "", at if on("word in the position") else at[0])
                ids = var(p, l, l, lab, (n, len(cols)), lambda k: stream(on, k, (n, len(cols)), r.rid, p, ring, at))
                for k in range(n):
                    for i, c in enumerate(cols): rows[k][c] = {ids[k, i]: 1}
        out[label] = rows, (S, piv, left)
    def dense(rows):
        A = np.zeros((len(rows), len(rows[0]), len(names)), np.int64)
        for k, row in enumerate(rows):
            for c, f in enumerate(row): A[k, c, list(f)] = list(f.values())
        return A
    return {x: (dense(rows), sys) for x, (rows, sys) in out.items()}, known, len(names)


def relations(eqs, hidden, mod):
    """Rows [hidden | secret | right side]. Gives the rows that are left once the hidden values are removed."""
    if mod > 2:
        A, piv = echelon(eqs % mod, mod, range(hidden)); return A[len(piv):, hidden:]
    base, rest, tail = {}, [], eqs.shape[1] - hidden
    for x in (int.from_bytes(np.packbits(np.r_[np.zeros(-len(e) % 8, np.uint8), e.astype(np.uint8) & 1]).tobytes(), "big") for e in eqs):
        while x >> tail and x.bit_length() in base: x ^= base[x.bit_length()]
        if x >> tail: base[x.bit_length()] = x
        else: rest.append([x >> tail - 1 - i & 1 for i in range(tail)])
    return np.array(rest).reshape(-1, tail)


def learns(ring="F", bad=(0, 1), terms=None, **args):
    """The coordinator and two cheaters read a linear relation on chosen values of honest owners from the lists of Deal."""
    def play(n):
        w = World(n, bad, **(terms or {})); r = Run(w, "secrets", ring=ring, **args).go(2)
        if not r.alive(): return False
        m, xs = RINGS[ring].mod, [x for x in r.pr.outs]; F, known, size = forms(r, xs); true = np.concatenate([r.batch(x[0])["own"][x].ravel() for x in xs]); eqs, at = [], 0
        hid = [v for v in range(size) if v not in known]; kn = np.array(list(known), int); kv = np.array([known[v] for v in kn], np.int64)
        for x in xs:
            A, (S, piv, left) = F[x]; wr = r.pr.w[x]; B = w.pf.base(ring, wr["dom"], wr["single"]); word = np.stack([mm(S.T, a[piv] % m, m) for a in A])
            slots = np.stack([mm(w.pf.G(ring).read.T[:B.shape[1]], a, m) for a in word])
            for k in range(len(A)):
                sec = np.zeros((len(left) + B.shape[1], len(true)), np.int64); sec[len(left):, at:at + len(B)] = -B.T; at += len(B)
                lhs, seen = np.r_[(A[k] - word[k])[left], slots[k]] % m, np.r_[r.corr[x][k].ravel()[left], -r.seen[0][x[0]]["lists"]["slots", x][k]]
                eqs.append(np.c_[lhs[:, hid], sec % m, (seen - mm(lhs[:, kn], kv[:, None], m)[:, 0]) % m])
        rel = relations(np.concatenate(eqs), len(hid), m); rel = rel[rel[:, :-1].any(1)]
        return r.go().all and len(rel) > 0 and (mm(rel[:, :-1], true[:, None], m)[:, 0] == rel[:, -1]).all()
    return play


def pairs_of_covers(n):
    """Bundles whose dealers read own columns, on keys of three: a relation on the slots of the covers of honest dealers."""
    w = world(n, cols=(("E", ("bundle", "one")),)); r = Run(w, "draws", how="bundles").go(2); xs = [("pool", "E", ("bundle", "one"), j) for j in w.good]
    F, known, size = forms(r, xs); hid = [v for v in range(size) if v not in known]; eqs = []
    for i, x in enumerate(xs):
        A, (S, piv, left) = F[x]
        for k, a in enumerate(A):
            word = mm(S.T, a[piv] % 2, 2); sec = np.zeros((len(left) + 8, 8 * 8 * len(xs)), np.int64); sec[len(left):, 64 * i + 8 * k:64 * i + 8 * k + 8] = I(8)
            eqs.append(np.c_[np.r_[(a - word)[left] % 2, mm(mm(w.pf.G("E").read, w.pf.G("E").out, 2).T, word[56:], 2)][:, hid], sec])
    r.end()
    return relations(np.concatenate(eqs), len(hid), 2).any()


def mixes(bad=(0, 1), **terms):
    """A sum of drawn outputs that the words of the cheaters fix."""
    def play(n):
        w = World(n, bad, **terms); r = Run(w, "draws").go(2)
        if not r.alive(): return False
        X, D = w.pf.mix("F"), w.pf["dealers"]; mine = [i for i, j in enumerate(D) if j in w.bad]; rest = X[:, [i for i, j in enumerate(D) if j not in w.bad]]
        l = kernel(rest.T, Q) if rest.size else np.ones(len(X), np.int64)
        if l is None: return False
        got = sum(int(l @ X[:, i] % Q) * w.pf.G("F").slots(r.batch(D[i])["full"]["pool", "F", ("src", "whole", False), i][0]).astype(object) for i in mine) % Q
        return r.go().all and (sum(int(a) * r.out(("u", i)).astype(object) for i, a in enumerate(l)) % Q == got).all()
    return play


def own_columns(n):
    """The dealers 5 and 6 of the mix are corrupt, so the cover of place i at party i hides behind its own stream only. Four bits of each of three honest points show, and with the points of the cheaters they fix all eight lasting bits."""
    w = world(n, bad=(5, 6)); r = Run(w, "draws", how="spread").go(2); kind, g = ("bundle", "one"), w.pf.G("E")
    ks = np.arange(256)[:, None] >> np.arange(8) & 1; mine = np.concatenate([w.p[j].store["lasting"][w.kid]["bits"]["pt"][0] for j in (5, 6)])
    x, fit = g.poly(ks @ g.inn % 2, np.tile(mine, (256, 1)), False, (5, 6)), np.ones(256, bool)
    for i in range(3):
        S, piv, who, *_ = w.pf.system("E", kind, i); at = [c % 8 for c in piv if who[c] == i]; words = np.zeros((56, 8), np.int64)
        words[8 * i:8 * i + 8] = stream(r.on, H("own", r.rid, i), (8, 16), r.rid, i, "E", (kind, 0))[:, 8:]
        for j in (5, 6): words[8 * j:8 * j + 8] = (r.batch(j)["full"]["pool", "E", kind, j] + r.batch(j)["corr"]["pool", "E", kind, j])[:, 7 + i] % 2
        fit &= (x[:, i, at] == ((r.msgs[i]["terms"]["z", i] + mm(w.pf.mix("E")[8 * i:8 * i + 1], words, 2)[0]) % 2)[at]).all(1)
    r.end()
    return fit.sum() == 1 and list(ks[fit][0]) == KEY["bits"][3]


def strangers(ids=None, origin="own", admit=True):
    """Party 3 holds a second run, whose keys the adversary knows. One batch there shows its point of a lasting wire."""
    def play(n):
        w = world(n); v = World(n, bad=(0, 1, 2, 4, 5, 6)); v.p[3] = w.p[3]; v.key(to=(0, 1, 2, 4, 5, 6), **KEY); run = v.keys(b"other", ids or w.pf["ids"], origin)
        if admit: w.p[3].admit(kid=w.kid, run=run, origin=origin)
        twin = Node(n, 3, True); keys = {l: v.p[l].store["runs"][run]["keys"][3] for l in v.bad}      # party 3 as the others can run it, with the point 0
        twin.store.update(profiles={w.kid: w.pf}, runs={run: dict(keys=keys, groups={})}, lasting={w.kid: dict(single=dict(w.lasting["single"], pt=np.zeros((1, 1), np.int64)))})
        r = Run(v, "copy_", run=run)
        if not r.alive(): return False
        twin.request(**r.req); rep = r.step()[3]; a, b = w.p[3].reply(**rep), twin.reply(**rep); r.msgs = {}; r.end()
        point = (a["terms"]["x"] - b["terms"]["x"])[0] * inv(w.pf.G("F").L[0, 3, 0]) % Q
        return at_slot(w, [w.p[j].store["lasting"][w.kid]["single"]["pt"][0, 0] for j in (0, 1)] + [point], (0, 1, 3), 0) == 4242
    return play


def planted(how):
    """A dealer that the profile does not name deals its own value to all holders: under a name of its own, or under the name of the key, before or after the named dealer."""
    def play(n):
        w = world(n) if how == "after" else World(n); kid = H("dealt", "X") if how == "own" else w.kid
        for p in w.p if how == "own" else (): p.take(kid=kid, terms=w.terms); p.admit(kid=kid, run=w.run, origin="own")
        w.key("X", None, kid, single=("F", "whole", True, [7]))
        if how == "first": w.key("D", [j for j in ALL if w.kid not in w.p[j].store["lasting"]], **KEY)
        r = Run(w, "copy_", kid=kid).go()
        return r.all and r.out("x")[0] == 7
    return play


def made(n, kind="packed", **a):
    w = world(n, **a); r = Run(w, "make", kind=kind).go()
    return w, dict(wires={"w": (r.g, "w")}), lambda i: (r.rid, i), r.out("w")


free = lambda w, a: all(w.p[j].mem["addr"][a]["free"] for j in w.good)
move_t = lambda to: {("stage", 2): lambda h: h.shift("t", h.bend("F", to, (0, 4)), ALL)}


def neighbour(ph=3, lie=None, **args):
    def play(n):
        w, req, A, true = made(n); w.p[0].lie = lie or {}; r = Run(w, "show", addrs=[A(0)], **req, **{k: v(A) if callable(v) else v for k, v in args.items()})
        return r.upto(ph) and r.shown["o"][1] == true[1] and free(w, A(1))
    return play


def unnamed(*named):
    """A sealed request carries a wire and names no address, or that of another slot. A value shows, and it serves again."""
    def play(n):
        w, req, A, true = made(n); r = Run(w, "show", how="slot", addrs=[A(i) for i in named], **req).go()
        if not r.all or r.view["o"][0] != true[1]: return False
        s = Run(w, "use", addrs=[A(1)], **req).go()
        return s.all and s.out("x")[1] == true[1]
    return play


def no_address(n):
    """A request carries an output that has no address. Both values show at a bare place, and one serves again under a new address."""
    w = world(n); m = Run(w, "back").go(); true, req = m.out("u1"), dict(wires={"w": (m.g, "u1")}); r = Run(w, "show", how="wide", move=move_t([1, 1]), **req)
    if not r.upto(3) or list(r.shown["o"]) != list(true): return False
    s = Run(w, "relay", how="out", **req).go()
    if not s.all: return False
    t = Run(w, "use", wires={"w": (s.g, "w")}, addrs=[(s.rid, 1)]).go()
    return t.all and t.out("x")[1] == true[1]


def lanes_named(named, lane=None):
    """Under form (a) a request names these addresses on a wire of eight bits. All bits or one show, and the addresses that it did not name stay free."""
    def play(n):
        w, req, A, true = made(n, "bits"); r = Run(w, "show_bits", lane=lane, addrs=[A(i) for i in named], **req).go()
        return r.all and list(r.view["o"]) == list(true if lane is None else true[[lane]]) and all(free(w, A(i)) for i in range(8) if i not in named)
    return play


def relayed(how, narrow=False):
    """A request names the address of slot 1. Slot 2 shows, or moves to a new address and shows there, and its old address serves again."""
    def play(n):
        w, req, A, true = made(n, "packed" if how in ("out", "sum") else "own"); r = Run(w, "relay", how=how, narrow=narrow, addrs=[A(0)], **req).go()
        if r.all and how in ("out", "sum", "input"): r = Run(w, "show", how="slot", wires={"w": (r.g, "w" if how == "out" else "x")}, addrs=[(r.rid, 1)]).go()
        if not r.all or r.view["o"][0] != true[1]: return False
        s = Run(w, "use", addrs=[A(1)], **req).go()
        return s.all and s.out("x")[1] == true[1]
    return play


def other_slot(n):
    """The program opens the second slot of a single wire, and the value follows."""
    w = World(n); r = Run(w, "aside").go()
    if not r.all: return False
    g, pts = w.pf.G("F"), [w.p[j].mem["wires"][r.g, "u"]["pt"][0, 0] for j in (0, 1)]
    return mm(np.array([[r.shown["o"][0]] + pts]), g.R.big(g.R.lagrange(np.r_[g.a[1:], g.p[:2]], g.a[:1])), Q)[0, 0] == r.out("u")[0]


def again(how):
    def play(n):
        w, req, A, true = made(n); saved = [copy.deepcopy(p.mem) for p in w.p]; r = Run(w, "use", addrs=[A(0)], move=move_t([1, 1]), **req)
        if not r.upto(3): return False
        if how == "restart": [p.restart(m) for p, m in zip(w.p, saved)]
        s = Run(w, "use", addrs=[A(0)], **req).go()
        return s.all and s.out("x")[0] == r.shown["o"][0]
    return play


def given_again(n):
    w, req, A, true = made(n); r = Run(w, "show", addrs=[A(0)], how="again", **req).go()
    if not r.all: return False
    s = Run(w, "show", wires={"w": (r.g, "w")}, addrs=[(r.rid, 0), (r.rid, 1)], how="wide", move=move_t([0, 0]))
    return s.upto(3) and s.shown["o"][1] == true[1] and free(w, A(1))


def other_key(n):
    w, req, A, true = made(n)
    for p in w.p: p.take(kid=b"two", terms=w.terms); p.admit(kid=b"two", run=w.run, origin="own")
    return Run(w, "use", addrs=[A(0)], kid=b"two", **req).go().all


def two_steps(n):
    w = world(n); c = Run(w, "copy_", how="elements", key="packed").go(); r = Run(w, "use", wires={"w": (c.g, "x")}, addrs=[(c.rid, 0)], move=move_t([1, 1]))
    return c.all and r.upto(3) and r.shown["o"][0] == 77
