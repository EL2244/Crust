"""Plays on Tables A and C for engine_slots_wires.py. A play gives True if the move worked."""
from _engine_slots_wires_world import *


def want(run, t):
    """The top that the program should give, from the owner's value and the drawn ones."""
    w, P = run.w, run.P
    owner = w.p[P[run.req["turn"]]].last
    a, b, b2 = [OUT[v] for v in owner["vals"]["a", t][0]], *([OUT[v] for v in run.true((x, t))] for x in ("b", "b2"))
    J = [v & 7 for v in flow(w.prof["k"], "J", run.rid)]
    return [J[u] & a[u] & b2[u] ^ a[u] & b[u] ^ b2[u] for u in range(w.prof["k"])]


def false(run): return bool(run.passed) and any(run.true(("W", t)) != [IN[v] for v in want(run, t)] for t in range(run.req["attempts"]))
def flip(r, *at): return lambda rr, j, pub, priv, run: (pub | dict(el=[[v ^ xs(x for n2, u2, x in at if (n2, u2) == (n, u)) for u, v in enumerate(e)] for n, e in enumerate(pub["el"])]) if rr == r else pub, priv)
def both(*hooks): return lambda r, j, pub, priv, run: functools.reduce(lambda a, h: h(r, j, *a, run), hooks, (pub, priv))
def plain_(size="seven", **kw): return profile(size, **dict(exit="unpack", tags=False, T=5) | kw)


def moved(run, slots):
    """Points of the polynomial of degree f' that has these slots and is zero at the cheaters."""
    L, C = run.L, sorted(run.w.C & set(run.P))
    return {j: read(L.x[j], L.a + tuple(L.x[c] for c in C), list(slots) + [0] * len(C)) for j in run.good}


def guesses(run, by="elements", n=12):
    """True if the messages of honest parties rule out most false guesses of the hidden factors, and not the true ones."""
    w, L, H_, k, r = run.w, run.L, run.good, run.w.prof["k"], 2 if by == "elements" else 3
    if r not in run.sent or None in run.sent[r].values():
        return False
    p, b = w.p, {j: w.p[j].last for j in H_}
    pt = lambda x, j: b[j]["w"][x, 0] if (x, 0) in b[j]["w"] else b[j]["pt"][x, 0][0]
    val = lambda x: [OUT[v] for v in run.true((x, 0))]
    pack = lambda rows: sum(v << 5 * i for i, v in enumerate(rows))
    if by == "elements":
        known = lambda j, n_: p[j].cover(b[j], [B for B in b[j]["cov"] if set(B) & w.C], 2, run.rid, n_)
        seen = [run.sent[2][j]["el"][n_] ^ known(j, n_) for n_ in (0, 1) for j in H_]
        hid = {B for j in H_ for B in b[j]["cov"] if not set(B) & w.C}
        ways = ((1, 0), (0, 1)) if p[H_[0]].keeps("C13 position") else ((1, 1),)
        span = [pack([x.get(j, 0) * on for on in way for j in H_]) for B in hid for x in p[H_[0]].basis(b[H_[0]], B) for way in ways]
    else:
        win, J = run.req["win"], [v & 7 for v in flow(k, "J", run.rid)]
        H_ = [j for j in H_ if j in win]
        pads = p[H_[0]].keeps("C12 pads")
        seen = [run.sent[3][j]["val"][u] ^ (xs(p[j].num(c, "pad", 3, b[j]["g2"], ("val",), u) for c in w.C if c in win) & 7 if pads else 0) for u in range(k) for j in H_]
        span = [(1 << i << 5 * (u * len(H_))) | (1 << i << 5 * (u * len(H_) + m)) for u in range(k) for i in range(3) for m in range(1, len(H_))] if pads else []
    out = []
    for g in range(n + 1):
        da, db, dc = ([int(w.net.rng.integers(8)) * (g > 0) for _ in range(k)] for _ in range(3))
        A, B_, C_ = (moved(run, [IN[v] for v in d]) for d in (da, db, dc))
        if by == "elements":
            M1, M2 = (moved(run, [IN[(a ^ x) & (y ^ z) ^ a & y] for a, x, y, z in zip(val("a"), da, val(s_), d)]) for s_, d in (("b", db), ("b2", dc)))
            alt = [EM[pt("a", j) ^ A[j]][pt(y, j) ^ Y[j]] ^ pt(m, j) ^ M[j] for y, Y, m, M in (("b", B_, "m1", M1), ("b2", C_, "m2", M2)) for j in H_]
        else:
            M = moved(run, [IN[((a ^ x) & (y ^ z) ^ a & y) & q] for a, x, y, z, q in zip(val("a"), da, val("c2"), dc, J)])
            alt = [OUT[EM[L.over(win, j, u)][EM[pt("a", j) ^ A[j]][pt("c2", j) ^ C_[j]]]] & J[u] ^ OUT[EM[L.over(win, j, u)][pt("c1", j) ^ pt("b2", j) ^ pt("m3", j) ^ M[j]]] for u in range(k) for j in H_]
        out.append(solve(span, pack([x ^ y for x, y in zip(seen, alt)])) is None)
    assert not out[0]
    return sum(out) > n // 2


def leak(C, size="seven", su=None, by="elements", other=None, bare=False, prof={}, **req):
    def play(net):
        w = World(net, plain_(size, **prof), C)
        if w.ok and (other or bare):
            w.su = w.setup(terms(w.prof | (other or {}), bare))
        return bool(w.ok and w.su) and guesses(w.batch(until=4, **req | (dict(su=su) if su else {})), by)
    return play


def foreign(C, turn, made, size="seven"):
    """The set-up was made under another profile that passes all tests. The request names it for the key."""
    def play(net):
        w = World(net, plain_(size, **made), C)
        w.prof = plain_(size)
        return bool(w.ok and w.su) and all([p.profile(prof=w.prof) for p in w.p.values()]) and guesses(w.batch(until=4, turn=turn))
    return play


def lie(hook, size="seven", C=(5, 6), prof={}, cheat={}, **req):
    def play(net):
        w = World(net, plain_(size, **prof), C)
        for c in list(C)[:1]:
            w.p[c].lie = cheat
        return w.ok and false(w.batch(hook, **req))
    return play


def on_slot(net):
    w = World(net, plain_(points=(2, 3, 4, 5, 6, 7, 1)), (5, 6))
    run = w.ok and w.batch(until=2, attempts=4)
    return bool(run) and all(w.p[6].last["pt"]["a", t][0] == w.p[0].last["vals"]["a", t][0][1] for t in range(4))


def reslice(r, j, pub, priv, run):
    """The merged values of an honest owner's wire move by a polynomial that fits, is zero at the owner and stays in the domain."""
    L = run.L
    return (pub | {("a", 0): [pub["a", 0][0] ^ read(L.x[j], L.a + (L.x[0],), [IN[7]] * L.k + [0])]} if r == 1 and j else pub), priv


def late(r, j, pub, priv, run):
    """After the points for the test of form have left, new slices raise the degree of a single mask."""
    if r == 4:
        sl = run.slices(j)
        sl["u", 0, 1] = [sl["u", 0, 1][0] ^ eprod(run.L.x[j] ^ x for x in (run.L.a[1], run.L.x[5], run.L.x[6]))]
        run.w.p[j].slices(join=total(run.sent[1][l]["join"][j] for l in run.P if l != j), slices=sl)
    return pub, priv


def window(net):
    """A window of 2f + 1 for a product of packed wires. The batch fails, and its last lists show the error of each value, a form in hidden points."""
    w = World(net, plain_(), (5, 6))
    run = w.batch(win=(0, 1, 2, 5, 6), attempts=2)
    if 9 not in run.pub:
        return False
    got = run.gap([(5 * t + 2, u) for t in (0, 1) for u in (0, 1)])
    return 0 != got == sum((OUT[v] ^ x) << 6 * t + 3 * u for t in (0, 1) for u, (v, x) in enumerate(zip(run.true(("W", t)), want(run, t))))


def repeats(net):
    """A window names each honest party twice, so the pads between honest parties cancel."""
    w, win = World(net, plain_(), (5, 6)), (0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4)
    run = w.batch(until=4, win=win)
    if 3 not in run.sent or None in run.sent[3].values():
        return False
    L, J = run.L, [v & 7 for v in flow(2, "J", run.rid)]
    term = lambda j, u, b: OUT[EM[L.over(win, j, u)][EM[b["pt"]["a", 0][0]][b["w"]["c2", 0]]]] & J[u] ^ OUT[EM[L.over(win, j, u)][b["w"]["c1", 0] ^ b["pt"]["b2", 0][0] ^ b["pt"]["m3", 0][0]]]
    return all(run.sent[3][j]["val"][u] ^ xs(w.p[c].num(j, "pad", 3, b["g2"], ("val",), u) for c in w.C) & 7 == term(j, u, b) for j in run.good for b in [w.p[j].last] for u in (0, 1))


def crowded(net):
    """Five attempts leave no room for x_0 and y_0 among the entries, and the first list has no mask on the slots."""
    w = World(net, plain_(), (5, 6))
    run = w.batch(attempts=5)
    if 9 not in run.pub:
        return False
    L, H_ = run.L, run.good
    on = lambda v: [lread(a, [L.x[j] for j in H_], [v(j) for j in H_]) for a in L.a]
    return on(lambda j: run.pub[9]["pts"][j][0]) == on(lambda j: w.p[j].last["bare"][0]) != [ZERO, ZERO]


def bend(which, how):
    """After a false reply the last lists are bent so that the sum of traces holds."""
    def hook(r, j, pub, priv, run):
        if r != 9 or j in run.w.C:
            return pub, priv
        w, L, P, pts = run.w, run.L, run.P, dict(pub["pts"])
        f, k, c0 = w.prof["f"], w.prof["k"], min(w.C)
        n = {0: min(f + 2 * k - 1, len(P)), 1: f + k, 2: f + 1}
        at_ = lambda i, a: (kread if i == 2 else lread)(a, L.xs[:n[i]], [pts[l][i] for l in P][:n[i]])
        err = xs(trace(lmul(at_(0, a), at_(1, a))) for a in L.a) ^ at_(2, L.a[0])
        zeros = {"others": [l for l in run.good if l != j], "own": [j], "honest": run.good}.get(how)
        e = {l: eprod(L.x[l] ^ L.x[z] for z in zeros) if zeros else int(l == c0) for l in P}
        slot = [read(a, L.xs[:n[which]], [e[l] for l in P][:n[which]]) for a in L.a]
        if which == 2:
            move = lambda l: ke(EM[e[l]][EI[slot[0]]], err)
        else:
            u = lsum(le(slot[t], at_(1 - which, a)) for t, a in enumerate(L.a))
            i = next(i for i in range(1, 32) if trace(le(i, u)))
            move = lambda l: ltensor(km(err, ki(trace(le(i, u)))), EM[i][e[l]])
        new = {l: tuple((v ^ move(l) if which == 2 else ladd(v, move(l))) if i_ == which else v for i_, v in enumerate(pts[l])) for l in P}
        mac = lambda l: w.p[l].F(j, 32, "list", 2, w.p[l].last["g"], l, j, new[l]) if l in w.C else run.sent[9][l]["mac"][j]
        return dict(pts=new), total(mac(l) for l in P if l != j)
    return hook


def refit(r, j, pub, priv, run):
    """The cheaters move their points of the first list onto the polynomial through the honest ones."""
    if r != 9 or j in run.w.C:
        return pub, priv
    w, L, pts = run.w, run.L, pub["pts"]
    new = pts | {c: (lread(L.x[c], [L.x[l] for l in run.good], [pts[l][0] for l in run.good]), *pts[c][1:]) for c in w.C}
    mac = lambda l: w.p[l].F(j, 32, "list", 2, w.p[l].last["g"], l, j, new[l]) if l in w.C else run.sent[9][l]["mac"][j]
    return dict(pts=new), total(mac(l) for l in run.P if l != j)


def unpacked(run, t): return [read(a, [run.L.x[j] for j in run.good[:run.w.prof["f"] + 1]], [run.w.p[j].last["w"]["out", t][u] for j in run.good[:run.w.prof["f"] + 1]]) for u, a in enumerate(run.L.a)]
def false_out(run): return bool(run.passed) and any(unpacked(run, t) != run.true(("W", t)) for t in range(run.req["attempts"]))


def kernel(net):
    """The coordinator forms the weights of the rows before it returns the last replies, and flips bits that cancel."""
    def hook(r, j, pub, priv, run):
        if r != 5:
            return pub, priv
        if j == run.P[0]:
            p = run.w.p[8]
            om = weights(p, dict(g=H("chain", 5, p.b["g"], pub if p.keeps("C14 chain") else dict(kept=pub["kept"]))))
            at_ = [(n, u, i) for n in range(3) for u in range(3) for i in range(3)]
            pick = solve([om(5 * n + 4, u, i) for n, u, i in at_[1:]], om(4, 0, 0)) << 1 | 1
            run.at = [(n, u, 1 << i) for m, (n, u, i) in enumerate(at_) if pick >> m & 1]
        return flip(5, *run.at)(r, j, pub, priv, run)
    return false_out(World(net, plain_("nine"), (7, 8)).batch(hook, attempts=3))


def off_image(net):
    """A cheater's dealing of the factor b leaves the image in slot 2. All pass, and the honest signers take a top that no b in the domain gives."""
    w = World(net, plain_(), (5, 6))
    w.p[5].lie = dict(at=(("b", 0), 1), off=2)
    run = w.batch()
    top = run.passed == run.good and run.open(0)
    a, rest = OUT[w.p[0].last["vals"]["a", 0][0][1]], top and top[1] ^ want(run, 0)[1]      # another b moves the top only in the lanes where a is 1
    return bool(top) and rest & ~a != 0 and run.close(0, top) == [2, 3, 4]


def unpack_lie(net): return false_out(World(net, plain_(), (5, 6)).batch(flip(5, (0, 1, 2))))


def same_mask(net):
    w = World(net, plain_("nine"), (7, 8))
    run = w.batch(until=3, attempts=2)
    if 2 not in run.pub:
        return False
    val, e = lambda x, t: [OUT[v] for v in run.true((x, t))], run.pub[2]["el"]
    return all(e[2 * t][u] ^ e[2 * t + 1][u] == val("a", t)[u] & (val("b", t)[u] ^ val("b2", t)[u]) for t in (0, 1) for u in range(3))


def high(net, again=False):
    """A cheater deals the single masks of the unpacking at the degree f'. Sets of f + 1 then read other values."""
    w = World(net, plain_(), (5, 6))
    w.p[5].lie = {} if again else dict(high=("u",))
    run = w.batch(late) if again else w.batch()
    read_ = lambda who: [read(a, [run.L.x[j] for j in who], [w.p[j].last["w"]["out", 0][u] for j in who]) for u, a in enumerate(run.L.a)]
    return bool(run.passed) and len({tuple(read_(c)) for c in combinations(run.good, 3)}) > 1


def unfit(net):
    """One false point of y_0 at party 2. The last lists then give one equation over K, which the true factors meet and false guesses do not."""
    w = World(net, plain_(), (5, 6))
    run = w.batch(lambda r, j, a, b, run: (a | {("y0",): [a["y0",][0] ^ 1] + a["y0",][1:]} if (r, j) == (1, 2) else a, b))
    if 9 not in run.pub:
        return False
    L, H_, pts, adv = run.L, run.good, run.pub[9]["pts"], w.p[5].last
    xs_ = lambda who: [L.x[j] for j in who]
    x = [lread(a, xs_(H_), [pts[j][0] for j in H_]) for a in L.a]
    seen = xs(trace(lmul(x[u], lread(a, xs_((0, 1, 3, 4)), [pts[j][1] for j in (0, 1, 3, 4)]))) for u, a in enumerate(L.a)) ^ kread(0, xs_(H_[:3]), [pts[j][2] for j in H_[:3]])
    val, J = lambda n: [OUT[v] for v in run.true((n, 0))], [v & 7 for v in flow(2, "J", run.rid)]
    last = lambda v: fold(fold(v, adv["l4"][0], 4), adv["l4"][1], 1)[0]

    def meets(da):
        d1, d2 = ([p & q for p, q in zip(da, val(n))] for n in ("b", "b2"))
        a, c2 = val("a"), val("c2")
        dW = [J[u] & ((a[u] ^ da[u]) & (c2[u] ^ d2[u]) ^ a[u] & c2[u]) ^ d1[u] for u in (0, 1)]
        A, C1, C2, DW = (moved(run, [IN[v] for v in d]) for d in (da, d1, d2, dW))
        hat = {}
        for j in H_:
            p, b = w.p[j], w.p[j].last
            U = [read(L.x[j], (L.a[u], L.x[5], L.x[6]), [IN[dW[u]], 0, 0]) for u in (0, 1)]
            pt = b["pt"] | {(n, 0): [b["pt"][n, 0][0] ^ d[j]] for n, d in (("a", A), ("m1", C1), ("m2", C2), ("m3", DW))} | {("u", 0, u): [b["pt"]["u", 0, u][0] ^ U[u]] for u in (0, 1)} | {("x0",): [0] * 20}
            p.b = b | dict(pt=pt, g=b["g5"], w=b["w"] | {(n, 0): b["w"][n, 0] ^ d[j] for n, d in (("c1", C1), ("c2", C2), ("W", DW))} | {("out", 0): [v ^ y for v, y in zip(b["w"]["out", 0], U)]})
            p.rows(J)
            hat[j], bar = last(p.b["Xh"]), last(p.b["Xb"]) if j == 2 else bar if j > 2 else None
        mask = [ladd(x[u], lread(a, xs_(H_), [hat[j] for j in H_])) for u, a in enumerate(L.a)] + [ladd(w.p[c].last["Xh"][0], w.p[c].last["bare"][0]) for c in (5, 6)]
        return trace(lk(km(adv["l4"][0][1], adv["l4"][1][1]), ladd(bar, le(xs(L.L[2]), lread(L.x[2], L.a + (L.x[5], L.x[6]), mask))))) == seen
    return meets([0, 0]) and not any(meets([u, v]) for u, v in ((1, 0), (0, 5), (7, 3), (2, 6)))


def tied(net):
    """A map that kills the degree f' reads, on the first list, a form in hidden wires with no mask."""
    w = World(net, plain_(), (5, 6))
    run = w.batch()
    who = run.P[:5]
    top = lambda v: lsum(le(EI[eprod(run.L.x[j] ^ run.L.x[l] for l in who if l != j)], v[j]) for j in who)
    return top({j: run.sent[9][j]["pts"][0] for j in who}) == top({j: w.p[j].last["bare"][0] for j in who}) != ZERO
