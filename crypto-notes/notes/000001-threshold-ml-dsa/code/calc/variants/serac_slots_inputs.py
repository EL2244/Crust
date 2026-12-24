"""Serac on slots and with panels, and signers in turns (Tables F and G of proofs/serac.md): parties that take messages, at full size, and plays for the rows.

Run:  python3 serac_slots_inputs.py   (two to four minutes)

The parties are in _serac_slots_parties.py. Runs, set-ups, deals, salts, states, deposits, Check, both forms of Release and approvals are real. Batches with their tags and key generation
are one ideal part, which deals each output in its slot. The honest coordinator reads the states of items at one signer. Honest runs sign for OpenSSL's verifier. In a play the coordinator lies beside f corrupt holders. A play reads the ideal part only to judge,
or to pick an attempt and a kit on which a rare event holds. A flag on Table G also drops the like test in rows D3, D9 and D12 of proofs/cores-joined.md. Opens is a response on a false D or on a refusal of the test.
"""
import sys
from fractions import Fraction

from _serac_slots_parties import *

SEVEN = dict(N=7, f=2, M=7, T=3, slots=(0, 31, 30), bad=(3, 7))
TURNS = dict(Tp=4, S=(1, 3), appr=(2, 4))
ONE, OTHER = dict(M=3, slots=(0,)), dict(M=5, T=4, kind=2)      # one slot with more holders than preparers; the second kind with T above 2f + 1
FIVE = dict(f=2, M=5, T=4, slots=(0,), bad=(2, 3))
RATES = []      # shares of the places at which a nonce shows


class Lie:
    """What the adversary forms from the points of the cheaters and from the code of the honest parties."""
    def __init__(L, w, al, kit, panel=None, slot=None):
        B = w.att[al]; L.w, L.al, L.B, L.p, L.C, L.kit = w, al, B, B["p"], tuple(sorted(w.net.bad)), kit; r = w.info[kit[0]]; S, p = B["S"], B["p"]; own = p.panel(S, r["prep"]); L.s = p.slot(kit[1])
        L.O = panel if panel and "panel at Open from the record" in w.net.drop else own; at = slot if slot is not None and "slot from the record" in w.net.drop else L.s
        L.w_ = {j: plan(w.net, p, j, L.O if j in S else own, S, r["prep"], at if j in S else L.s, j not in S) for j in L.O if j not in L.C}; L.mem = lambda c, n: w.J[c].mem[n]
        L.N = {c: p.number(B["c"], L.mem(c, B["nonce"])["u"], point(w, c, "Gam"), L.mem(c, kit)["r"]) for c in L.C}
    def line(L, X, j, at=0): return weights(X, (at, *L.C), j)
    def rest(L, X, j, pts, at=0): return plus(X, [times(X, l, pts[c]) for l, c in zip(L.line(X, j, at)[1:], L.C)])      # the point at j of a wire with the value 0
    def full(L, X, j, v, pts, at=0): return plus(X, [times(X, L.line(X, j, at)[0], v), L.rest(X, j, pts, at)])
    def root(L, D):
        """The told number at which the blind drops out."""
        a = {j: int(mp(x["P"], L.line("P", j)[0])[0]) for j, x in L.w_.items()}; n = sum(a.values()) % P
        return n and int(mp(sum(int(mp(a[j], L.full("P", j, np.array([D]), L.N))[0]) for j in a) % P, pow(n, -1, P))[0])
    def terms(L, D, b):
        """For each honest party the factors of its points of the second blind, by slot, if the verdict on D is b."""
        m, k = L.p.arc(D); pts = {c: np.array(xsum(L.mem(c, L.kit)["cell"][m])) for c in L.C}; out = []
        for j, x in L.w_.items(): out += [(j, x["sc"], MUL[x["c"], L.full("2", j, np.array(b ^ k), pts, L.p.slots[L.s])]), (j, 0, x["one"]), (j, x["sb"], k * x["b"])]
        return out
    def left(L, D, b): return int(xsum(np.array([MUL[t, L.line("2", j, L.p.slots[s])[0]] for j, s, t in L.terms(D, b)])))
    def run(L, D, b, **ask):
        """It tells D, takes the verdict to be b, and returns what comes out from under the locks."""
        w, B, al, (g, i), S = L.w, L.B, L.al, L.kit, L.B["S"]; w.reply(al, 1, D=D); w.use = [h for h in L.O if h not in S]
        for h in [h for h in w.use if h in L.C]:
            for batch in (None, B["nonce"][0]): w.add(g, batch, {h: w.J[h].deposits(L.p, L.mem(h, (g, "pool")), batch and L.mem(h, (batch, "batch")), L.O)})
        e = w.opened(al, **ask); pool = lambda c: L.mem(c, (g, "pool")); of = lambda x: {c: L.mem(c, L.kit)[x] for c in L.C}
        eP = e[0] - sum(mp(mp(x["P"], (L.full("P", j, np.array([B["D"]]), L.N) - D) % P), L.rest("P", j, {c: pool(c)["lam"] for c in L.C})) for j, x in L.w_.items())
        e2 = e[1] ^ xsum(np.array([MUL[L.rest("2", j, {c: pool(c)["lam2"][s] for c in L.C}, L.p.slots[s]), t] for j, s, t in L.terms(D, b)])); told, off = [], []
        for X, a, key in (("P", -eP % P, "fP"), ("2", e2, "f2")):
            pts = {j: times(X, x[key], L.full(X, j, a, of("a" + X))) for j, x in L.w_.items()}; told.append(neg(X, plus(X, [times(X, L.line(X, j)[0], v) for j, v in pts.items()])) % MOD.get(X, 32))
            off.append(plus(X, [prod(X, L.rest(X, j, of("f" + X)), v) for j, v in pts.items()]))
        got = [must(w.J[j].answer(al=al, e=told)) for j in S]; fa, vw = w.sums(g, None, "kit", i), got[0]["vw"]; own = lambda t, j, n, v: w.J[j].kept["keys"][n] if j in L.C else v[t]
        kP = (plus("P", [fa["fa"]] + [m["P"] for m in got]) - off[0]) % P; k2 = plus("2", [fa["fa2"], off[1]] + [m["K"] ^ wrap("answer wrap", vw, j, len(S), own(t, j, 0, kP)) for t, (j, m) in enumerate(zip(S, got))])
        return w.response(al, (sum(m["z"] for m in got) - sum(lock("answer lock", vw, j, own(t, j, 0, kP), own(t, j, 1, k2)) for t, j in enumerate(S))) % Q)
def opens(net, par={}, odd=False, **ask):
    """It waits for an attempt and a kit on which both blinds drop out of a false D or of a refusal. If none comes it tells a false D on a kit that passes there, or takes a refusal for a pass."""
    w = Field(net, kits=64, blank=True, **par)
    for last in (0, 0, 0, 0, 0, 0, 0, 1):
        pool = w.batch("kit", 64)[0][0]; w.stock[w.kid, "kit", pool] = kits = [(pool, i) for i in range(1, 65) if not odd or w.p.slot(i)]; x = w.batch("non", 1, pool=pool)[0]
        for n, (al,) in enumerate(tries(w, nonce=x, count=400)):
            T = T_of(w, al); moves = Lie(w, al, kits[0], **ask).root(T) != T
            for k in [k for k in kits if moves or not passes(w, al, k)]:
                L = Lie(w, al, k, **ask); E = L.root((T + item(w, k)["r"]) % P); b = int(w.p.cells(E)[item(w, k)["cell"]])
                if L.left(E, b) == 0: upto_mask(w, al, k); D = w.att[al]["D"]; return L.run(L.root(D), b, **ask) is not None and (L.root(D) != D or not passes(w, al, k))
            if n == 9 and not last: w.end(al); break
            if n == 9: k = next(k for k in kits if not passes(w, al, k) or passes(w, al, k, 1)); upto_mask(w, al, k); b = passes(w, al, k); return Lie(w, al, k, **ask).run((w.att[al]["D"] + b) % P, int(b), **ask) is not None
def drops(net, par={}, odd=False, n=8, **ask):
    """On how many kits of n pools the blind in K drops out, and how many kits a play of opens may pick there."""
    w = Field(net, blank=True, **par); al, = first(w, want=None); kits = [k for _ in range(n) for k in w.batch("kit", 64) if not odd or w.p.slot(k[1])]; T = T_of(w, al); moves = Lie(w, al, kits[0], **ask).root(T) != T; out = []
    for k in [k for k in kits if moves or not passes(w, al, k)]: L = Lie(w, al, k, **ask); E = L.root((T + item(w, k)["r"]) % P); out.append(L.left(E, int(w.p.cells(E)[item(w, k)["cell"]])) == 0)
    return np.array([sum(out), len(out)])
def constant(net, opens=opens):
    """Places and a slot at which the mixed weights on the constant cancel."""
    for at in range(31, 6, -1):
        for h, c, u in [(h, c, u) for h in range(1, 6) for c in range(1, 6) for u in range(1, 3) if len({h, c, u}) == 3]:
            O = tuple(sorted((h, c, u))); t = lambda s: MUL[wt("2", O, h, s), weights("2", (s, c), h)[0]]
            if t(at) ^ t(0) == 1: return opens(net, dict(five=True, slots=(0, at), bad=(c,), S=tuple(sorted((h, c))), prep=tuple(sorted({h, c, u} | {max(j for j in range(1, 6) if j not in O)}))), odd=True)
def bare_z(w):
    """An honest release, with the locks off and no test on the sum."""
    al, = first(w); w.low(al, wanted(w, True)); return al, w.answered(al, w.opened(al))
def modulo(c, v, n):      # s with c s = v modulo a small prime n, or None
    m = np.array([np.concatenate([-c[256 - x:], c[:256 - x]]) for x in range(256)]).T; m = np.concatenate([m, v.reshape(-1, 256).T], 1) % n
    for i in range(256):
        k = np.nonzero(m[i:, i])[0]
        if not len(k): return None
        m[[i, i + k[0]]] = m[[i + k[0], i]]; m[i] = m[i] * pow(int(m[i, i]), -1, n) % n; t = m[:, i].copy(); t[i] = 0; m = (m - t[:, None] * m[i]) % n
    return m[:, 256:].T
def two_sets(net, par):
    """Responses of two signer sets show c s1 modulo 5 and modulo 3."""
    w = Field(net, N=6, **par); got = []
    for h in (6, 4):
        w.S, w.prep = (2, h), (1, 2, h) if w.p.M == 3 else None; al, z = bare_z(w); c = w.att[al]["c"]; r = Fraction(1, 1 - h); O = (1, 2, h); L = weights("q", (0, 2), h)
        v = centre(r.denominator * (z - cmul(c, (wt("q", O, 2) + wt("q", O, h) * L[1]) % Q * point(w, 2) % Q)) % Q); s = modulo(centre(c), v * pow(r.numerator, -1, r.denominator), r.denominator)
        if s is None: return False
        got.append(s)
    return same((got[0] * 6 + got[1] * 10 + 7) % 15 - 7, w.key.s1)
def entry(net):
    """Cells, low part and response of two signer sets show c s2 modulo 5 and modulo 3."""
    w = Field(net, N=6, M=6); got = []
    for h in (6, 4):
        w.S = (2, h); al, z = bare_z(w); B = w.att[al]; O = (1, 2, h); L = weights("q", (0, 2), h); xi = np.concatenate([w.J[2].mem[n]["xi"] for n in B["blocks"]])
        v = (intt(mat(matrix(w.key.rho), ntt(z.reshape(5, 256)))) - mul(B["c"], w.key.t)).ravel()
        x = 16 * (w.p.om * (B["J"] - 2 ** (w.p.r - 5)) - v) + wt("q", O, h) * L[0] % Q * B["sums"] + (wt("q", O, 2) + wt("q", O, h) * L[1]) % Q * xi
        s = modulo(centre(B["c"]), centre((h - 1) * (x % Q) % Q) * pow(16 * h, -1, h - 1), h - 1)
        if s is None: return False
        got.append(s)
    return same((got[0] * 6 + got[1] * 10 + 7) % 15 - 7, w.key.s2)
def nonce_shows(net, where):
    """One release shows the nonce, if the share of the honest signer scales it. The adversary picks its place and the slot ahead."""
    def scale(h, c, u, at): A, s = ((tuple(sorted((h, c, u))), at) if where == "panel" else (tuple(sorted((h, c))), 0)); l = gr_weights(A, s); f = gr_weights((at, c), h); return A, s, int(gr(l[A.index(h)], f[0])[0]), (gr(l[A.index(h)], f[1]) + l[A.index(c)]) % R
    gap = lambda m: min(min(480 * m * t % R, -480 * m * t % R) for t in range(1, 13))
    h, c, u, at = max(((h, c, max({5, 6, 7} - {h, c}), at) for h in range(1, 8) for c in range(1, 8) for at in range(8, 32) if h != c), key=lambda x: gap(scale(*x)[2]))
    w = Field(net, N=7, M=7, rule="last", bad=(c,), S=tuple(sorted((h, c))), slots=(0, at)); net.quiet = True; w.approve(b"x"); n = w.get("non", fit=lambda n: w.p.slot(n[1])); al, = first(w, nonce=n); w.low(al, wanted(w, True)); xp = w.J[c].mem[n]["xp"]
    z = w.answered(al, w.opened(al)); best = max(read(w, n, z, xp, m, k, w.p.V1) for m, k in (scale(h, c, u, at)[2:], (1, 0 * lift(1))))      # it also tries the true grid
    RATES.append(best); return best > 0.95
def read(w, n, z, xp, m, k, V):
    """The share of places at which the likeliest value is the nonce, if the shares add up to m times the nonce and k times the point xp, under noise of variance V."""
    grid = np.arange(-31, 32); off = centre((z[:, None] - np.rint(Q * ((480 * (gr(xp, k)[:, :1] + m * grid)) % R) / R).astype(np.int64)) % Q)
    return (grid[np.argmin(off ** 2 / (2 * V) + grid ** 2 / 18, 1)] == item(w, n)["x"]).mean()
def short_set(net):
    """Row B11 on the variants, second kind. A nonce that was made for S = (1, 3, 4) serves (1, 2, 3), where cheater 2 enters on no share."""
    S = (1, 3, 4); w = Field(net, N=4, M=4, T=3, kind=2, slots=(0,), S=S); net.quiet = True; n = w.batch("non", 1)[0]; me = w.J[2].mem[n]; me["a"] = np.zeros(1280, np.int64)
    m, k = [sum(gr(gr_weights(S, 0)[S.index(j)], gr_weights((0, 2), j)[t]) for j in (1, 3)) % R for t in (0, 1)]
    w.S = (1, 2, 3); al, = first(w, nonce=n); w.low(al, lambda a: w.get("kit", fit=lambda x: passes(w, a, x))); return read(w, n, must(w.release(al)), me["xp"], int(m[0]), k, 2 * w.p.V1)
def last_blind(net):
    """Second kind. It waits for a refused kit outside slot 1 on which the last wire is zero at slot 1, and tells no lie."""
    w = Field(net, kits=64, **OTHER); l = weights("2", (w.p.slots[1], 2), 0)[1]
    for _ in range(8):
        kits, x = w.batch("kit", 64), w.batch("non", 1)[0]
        for n, (al,) in enumerate(tries(w, nonce=x, count=400)):
            for k in [k for k in kits if w.p.slot(k[1]) and not passes(w, al, k)]:
                if MUL[xsum(w.J[2].mem[k]["cell"][w.p.cells((T_of(w, al) + item(w, k)["r"]) % P)]), l] == 1: w.low(al, k); return w.release(al) is not None
            if n == 9: w.end(al); break
def false_top(net, places, par={}):
    w = Field(net, **par); w.flip = np.isin(np.arange(1536), places).astype(np.int64); al, = first(w); w.low(al, wanted(w, True)); return w.release(al) is not None
def shut(net, par={}):
    """An honest run on a kit outside slot 1 that passes."""
    w = Field(net, bad=(), **par); al, = first(w); w.low(al, lambda al: w.kit_for(al, lambda n: w.p.slot(n[1]) and passes(w, al, n)))
    try: return w.release(al) is None
    except Stop: return not net.refused      # a deposit is missing
def told_top(net):
    """Two honest signers are told one slot for all places of Top. The move works if they respond on the false top that follows."""
    w = Field(net, S=(1, 3)); w.told = dict(slot=0)
    for al, in tries(w, want=None):
        false = bool((w.att[al]["w1"] != item(w, (al[0], al[1:]))["w1"]).any())
        try: w.low(al, wanted(w, True)); return false and w.release(al) is not None
        except Stop:
            if net.refused[-1][2] != "window": raise
def outsider(net): w = Field(net); k = w.get("kit"); rows = w.rows[k[0], None].get(4); return bool(rows) and gamma(w, 4, [(a, i, v) for (a, i), v in rows.items()], k[0])
def many_slots(net): return opens(net, dict(slots=(0, 31, 30)), odd=True)
def few(net, who=(1, 3), par={}, macs=None, told={}, more=(), kid=False, split={}, m=b"x", ctx=b""):
    """A signature on m, where the honest parties in who approved it for this key and set, and those in more approved what more names."""
    w = Field(net, **(TURNS | par)); old = w.kid
    if kid: w.admit(w.su, "own", w.p.hash); w.keygen()
    for j in who: w.J[j].approve(w.kid, w.S, b"", m)
    for j, S, msg in more: w.J[j].approve(old, S or w.S, ctx, msg)
    w.macs, w.told = macs and (lambda al, msg: macs(w, al)), told
    if split: batch = w.batch; w.batch = lambda kind, *a, **k: batch(kind, *a, **(k | (dict(told=split) if kind == "att" else {})))
    sig = w.sign(m); return bool(sig) and w.verifies(sig, m) and len(set(who) - net.bad) < w.p.Tp - w.p.f
def stranger(net):
    """The run for pair keys lists a sixth party, which the adversary holds and which is no holder of the key."""
    w = Field(net, start=False, **(TURNS | dict(appr=(2, 6)))); x = Signer(net, 6, True); five, six = w.J, w.J | {6: x}; p = Slots(holders=tuple(y.key for y in six.values()), **(w.d | dict(Tp=0)))
    for y in six.values(): y.profs[p.hash] = p
    w.J = six; w.run = w.pairs(p); w.J = five; w.su = w.setup(w.p.A); w.keygen(); w.approve(b"x"); k = x.runs[w.run]["keys"]
    w.macs = lambda al, msg: w.vouches(al, msg, who=(2,)) | {6: {l: mac(net.F(k[l], "layer", w.kid, w.su, w.run, sorted((6, l))), *label(net, al[0], w.S, formatted(b"", msg), 6, l)) for l in w.S}}
    sig = w.sign(b"x"); return bool(sig) and w.verifies(sig, b"x")
def restarted(net): w = Field(net, **(TURNS | dict(appr=(2, 5)))); w.approve(b"x"); w.J[5].approve(w.kid, w.S, b"", b"x"); w.J[5].restart(); sig = w.sign(b"x"); return bool(sig) and w.verifies(sig, b"x")
def stored(net, how):
    """The coordinator keeps the MACs of approver 5 from one batch. After a restart or a take-back at this approver it shows them in later batches."""
    w = Field(net, **(TURNS | dict(appr=(2, 5)))); w.approve(b"x"); w.J[5].approve(w.kid, w.S, b"", b"x"); al, = w.attempts([w.get("non")]); old = must(w.vouches(al, b"x", who=(5,))[5] or None); w.end(al)
    w.J[5].restart() if how == "restart" else w.J[5].take_back(w.kid, w.S, b"", b"x")
    w.macs = lambda a, msg: w.vouches(a, msg, who=(2,)) | {5: old}; sig = w.sign(b"x", tries=30); return bool(sig) and w.verifies(sig, b"x") and not w.J[5].approved
def copies(net):      # a true release beside two cheaters, one of them a signer, whose requests name another panel and slot
    w = Field(net, **SEVEN); al, = first(w); w.low(al, lambda al: w.kit_for(al, lambda n: w.p.slot(n[1]) and passes(w, al, n))); return w.release(al, panel=(1, 2, 3, 4, 7), slot=0) is not None
each = play(few, par=dict(appr=(2, 3)), split={3: dict(appr=(1, 2))}, macs=lambda w, al: w.vouches(al, b"x", who=(1, 2, 3)))      # each signer is told that the other one approves
reflect = lambda w, al: {1: {3: w.vouches(al, b"x", who=(3,), S=(1, 2))[3].get(1)}} | w.vouches(al, b"x", who=(4,))
TABLE = [("size of the panel", "F2 and A6: a panel of 2f: opens", [play(opens, dict(rule="short")), play(opens, SEVEN | dict(rule="short"))]),
         ("panel prepares, roles inside", "F2, A6, and the engine's test on a role outside its set: a member that does not prepare: an honest release stays shut", [play(shut, dict(rule="holders"))]),
         ("own element for each slot", "F4: one element of a tag key for all slots: a response on a false top", [play(false_top, (0, 1)), play(false_top, (1, 2), SEVEN)]),
         ("tags read all slots", "F11: tags on slot 1 only: a response on a false top", [play(false_top, (1,))]),
         ("same pieces", "F5: pieces of its own for the blind in each slot: an honest release stays shut", [play(shut)]),
         ("share among S", "F6: the share of a nonce over the panel: the nonce shows at 95% of its places", [play(nonce_shows, "panel")]),
         ("share at its slot", "F6: the share of a nonce at slot 1: the same", [play(nonce_shows, "slot")]),
         ("cells at their slot", "F7: deposits on cells at slot 1: opens", [play(opens, odd=True)]),
         ("one constant", "F12: under layout (5), the constant of b in the slot of the kit at signers: opens", [play(constant)]),
         ("deposits over the panel", "F7: a helper weighs over all preparers: opens", [play(opens)]),
         ("Open over the panel", "F12: products among S: opens", [play(opens), play(opens, SEVEN), play(opens, ONE), play(opens, FIVE)]),
         ("Answer over the panel", "F13: factor times screen among S: an honest release stays shut", [play(shut)]),
         ("slot from the record", "F12: the slot of the kit from the request: opens", [play(opens, dict(S=(1, 3)), odd=True, slot=0)]),
         ("panel at Open from the record", "F12: the panel from the request: opens", [play(opens, SEVEN, panel=(1, 2, 3, 4, 7))]),
         ("response among S", "F13: the response over the panel: s1, from two signer sets", [play(two_sets, dict(M=6)), play(two_sets, ONE)]),
         ("last weight in the slot of the kit", "F15: second kind, the weight of the last wire at slot 1: opens", [play(last_blind)]),
         ("first wire on all slots", "F15: second kind, the first wire on slot 1 only: a response on a false top", [play(false_top, (1,), OTHER)]),
         ("a weight for each slot", "F15: second kind, one weight for all slots: the same", [play(false_top, (0, 1), OTHER)]),
         ("entry among S", "F18: the points of a block over the panel at Enter: s2, from two signer sets", [play(entry)]),
         ("number of approvers", "G2: too few approvers: a signature under the count", [play(few, par=dict(appr=(2,)))]),
         ("distinct approvers, a party once", "G2, and the test of (J3) on a party twice: one approver twice: the same", [play(few, par=dict(appr=(2, 2)))]),
         ("approvers hold, keys inside the setup", "G2, and the rule of the join on keys inside a set-up: an approver from a wider run for pair keys: the same", [play(stranger)]),
         ("approvers outside S", "G2: a signer as approver: the same", [play(few, par=dict(S=(1, 2), appr=(2, 3)))]),
         ("approvals end at a restart", "G3: a MAC after a restart on an approval from before it, and so a signature", [play(restarted)]),
         ("approver approves", "G4: an approver with no approval: the same", [play(few)]),
         ("approver reads kid", "G4: an approval for another key: the same", [play(few, more=[(4, None, b"x")], kid=True)]),
         ("approver reads S", "G4: an approval for another set: the same", [play(few, more=[(4, (1, 2), b"x")])]),
         ("short context at an approver", "G3: a context of 256 bytes: the same", [play(few, macs=lambda w, al: w.vouches(al, b"y", ctx=bytes(256)), more=[(4, None, b"y")], m=bytes(256) + b"y", ctx=bytes(256))]),
         ("S in the MAC", "G5: a MAC for another set: the same", [play(few, (1,), dict(S=(1, 2), appr=(3, 4)), lambda w, al: w.vouches(al, b"x", S=(1, 5)), more=[(3, (1, 5), b"x"), (4, (1, 5), b"x")])]),
         ("message in the MAC", "G5: a MAC for another message: the same", [play(few, macs=lambda w, al: w.vouches(al, b"y"), more=[(4, None, b"y")])]),
         ("S in the MAC, ends in the MAC", "G5: a MAC that is sent back: the same", [play(few, (3, 4), dict(S=(2, 3), appr=(1, 4)), reflect, more=[(3, (1, 2), b"x")])]),
         ("batch in the MAC", "G5: a stored MAC serves later batches, after a restart or a take-back at its approver, and so a signature", [play(stored, "restart"), play(stored, "take back")]),
         ("approvers from the record", "G6: approvers from the request of step 1: the same", [play(few, told=dict(appr=(2,)))]),
         ("approvals", "G6: no test of MACs: the same", [play(few)])]
IDLE = [("number of slots", "F1: the bound on slots, which guards packed places", [play(many_slots)]),
        ("panel holds S", "F2 and A6: the panel holds S", [play(opens, dict(rule="apart"))]),
        ("panel prepares", "F2 and A6: members prepare, alone", [play(shut, dict(rule="holders"))]), ("roles inside", "the engine's test on a role outside its set, alone", [play(shut, dict(rule="holders"))]),
        ("only the panel deposits", "F6: no deposit from outside the panel", [play(outsider)]),
        ("places at their slots", "F9: the slot of a place in Top", [play(told_top)]),
        ("last blind in the slot of the kit", "F15: second kind, the slot of the last blind alone", [play(last_blind), play(shut, OTHER)]),
        ("fit Tp", "G1: the range of T'", [play(few, par=dict(Tp=6, appr=(2, 4, 5, 6)))]),
        ("distinct approvers", "G2: distinct approvers, alone", [play(few, par=dict(appr=(2, 2)))]), ("a party once", "the test on a party twice, alone", [play(few, par=dict(appr=(2, 2)))]),
        ("approvers hold", "G2: approvers hold the key, alone", [play(stranger)]), ("keys inside the setup", "the rule on keys inside a set-up, alone", [play(stranger)]),
        ("approvers in rid", "G2: approvers in the name", [each]),
        ("approver is no signer", "G4: an approver is no signer", [each]),
        ("ends in the MAC", "G5: the ends alone", [play(few, (3, 4), dict(S=(2, 3), appr=(1, 4)), reflect, more=[(3, (1, 2), b"x")])])]
BEHIND = {"panel prepares": "roles inside", "roles inside": "panel prepares", "distinct approvers": "a party once", "a party once": "distinct approvers", "approvers hold": "keys inside the setup", "keys inside the setup": "approvers hold", "places at their slots": "tags", "approvers in rid": "approvers outside S, approver is no signer", "approver is no signer": "approvers outside S, approvers in rid"}      # what stops these idle plays


def signs(count, par={}, dealt=False, restart=False, turns=()):
    def run(net):
        w = Field(net, start=not dealt, **par)
        if dealt: d = Dealer(net, w.p); w.su = w.dealt_setup(d, w.p.A, use=w.p.hash); w.dealt(d, w.su)
        ok = w.publish((d.vk,) * 3 if dealt else OWN)
        for i in range(count):
            if turns: k = i % len(turns); w.S = tuple(sorted((turns + turns)[k:k + w.p.T])); w.appr = tuple(j for j in turns if j not in w.S); [w.J[j].approve(w.kid, w.S, b"", b"m%d" % i) for j in w.appr]
            w.approve(b"m%d" % i); w.sign(b"m%d" % i)
            if restart and i == count // 2: [x.restart() for x in w.J.values()]; w.stock, w.rows = {}, {}
        print("kind %d, %d of %d sign, %d prepare, f = %d, %d corrupt, %d slot(s)%s%s%s%s: %d of %d verify, after %d attempts and %d releases; refusals: %s" % (w.p.kind, w.p.T, w.p.N, w.p.M, w.p.f, len(net.bad), w.p.kap, ", layout (5)" * w.p.five, ", dealt" * dealt, ", a restart" * restart,
              ", in turns among %d with the %s in the panel" % (len(turns), "others" if w.p.rule == "last" else "approvers") * bool(turns), w.count["ok"], w.count["asked"], w.count["att"], w.count["rel"], ", ".join(sorted({r for _, _, r in net.refused})) or "none"), flush=True)
        return ok and w.count["ok"] == w.count["asked"] == count and {r for _, _, r in net.refused} <= {"admitted challenge", "window"}
    return run


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    controls(check, TABLE, IDLE, [signs(10, dict(bad=())), signs(10, dict(five=True), dealt=True, restart=True), signs(8, dict(N=4, T=3)), signs(8, SEVEN | dict(five=True), restart=True), signs(8, SEVEN | dict(M=6, T=4, slots=(0, 31)), dealt=True),
                                  signs(4, ONE), signs(4, FIVE), signs(5, OTHER), signs(5, dict(T=3, kind=2), dealt=True), signs(5, SEVEN | dict(T=6, kind=2), restart=True),
                                  signs(9, dict(Tp=3), turns=(1, 2, 3)), signs(9, dict(Tp=3, rule="last"), turns=(1, 2, 3), restart=True)], make)
    for rule, _, (p,) in [r for r in IDLE if r[0] in BEHIND]:
        by = BEHIND[rule].split(", "); check("the play on %s works once this is dropped too, and not without the first: %s" % (rule, BEHIND[rule]), p(make(0, [rule] + by)) and not p(make(0, by)))
    check("under all rules, a false panel and slot in the request leave a true release open", play(copies)(make(0, ())))
    rate = play(short_set)(make(0, ["nonce S"])); check("B11 (S) on the variants, second kind: one release shows the nonce at %.3f of its places, and the join is refused under the rule" % rate, rate > 0.95 and not play(short_set)(make(0, ())))
    print("share of its places at which a nonce shows: %.3f under the rule and %.3f without it (panel), %.3f and %.3f (slot)" % tuple(RATES))
    far = [drops(make(0, [r]), par, **k) for r, par, k in (("size of the panel", dict(rule="short"), {}), ("deposits over the panel", {}, {}), ("Open over the panel", SEVEN, {}), ("panel at Open from the record", SEVEN, dict(panel=(1, 2, 3, 4, 7))))]
    near = [drops(make(0, [r]), par, True, 100, **k) for r, par, k in (("cells at their slot", {}, {}), ("slot from the record", dict(S=(1, 3)), dict(slot=0)))]
    print("the blind in K drops out on %d of %d kits with a false D, on %d of %d refused kits outside slot 1, on %d of %d such kits under layout (5), and under all rules on %d of %d refused kits"
          % (*sum(far), *sum(near), *constant(make(0, ["one constant"]), lambda *a, **k: drops(*a, n=50, **k)), *drops(make(0, ()), n=25)))
    print("%d plays in %d rows that work, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len(IDLE)))
    print("rows with no play: F1 (but for the bound on slots), F2 (order, turn, index, approver), F3, F4 (fill, slots of elements, a dealer, the ring top), F5 (other sources), F6 (fill), F7 (panel, products, pads, labels), F8, "
          "F9 (blocks in pads), F10, F11 to F13 (helpers; weights of tags, screens and of e times a factor), F14, F15 (ring, pieces, constants, keys), F16, F17, F18 (slots, dithers), G1 (kind, lower end, version), G2 (nonces and kits), G3 (stored key), "
          "G4 (take-back, size of S, formed fields, length of g), G6 (count, MACs ahead), G7")
    sys.exit(0 if all(good) else 1)
