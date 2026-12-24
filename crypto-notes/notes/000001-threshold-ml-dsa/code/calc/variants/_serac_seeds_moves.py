"""Parts of plays for serac_variants_inputs.py. A play reads messages and the state of corrupt parties, and the ideal part only to judge, to wait for a rare event or to make a guess that is right."""
from _serac_seeds_lead import *

MAIN = dict(V="", m0=1, sets=None)
TWO = dict(N=6, f=2, M=5, T=3, bad=(2, 5), sets=((1, 2, 3, 4, 5), (1, 2, 3, 4, 6)))      # two corrupt among six
LOW = dict(f=1, T=2, M=5)      # a second profile on the same list, with a smaller f
def play(move, *a, **k):
    def run(net):
        for _ in range(6):      # a challenge that is not admitted ends the attempt, so the play starts again
            try: return move(net, *a, **k)
            except Stop:
                if not net.refused or net.refused[-1][2] != "admitted challenge": return False
    return run
weigh = lambda kind, pts, at=0: plus(kind, [times(kind, l, v) for l, v in zip(weights(kind, tuple(pts), at), pts.values())])
is_key = lambda w, pts: same(weigh("q", pts), w.key.s1.ravel() % Q)
point = lambda w, j, v="s1": w.J[j].keys[w.kid]["pts"][v]
valid = lambda w, j=1: w.kid in w.J[j].keys
item = lambda w, n: w.net.eng.items[n]
true = lambda w, al: w.att[al]["p"].inside(item(w, (al[0], al[1:]))["x"] - 16 * cmul(w.att[al]["c"], w.key.s2) % Q + Q * (item(w, (al[0], al[1:]))["x"] < 16 * cmul(w.att[al]["c"], w.key.s2) % Q), 16 * BETA)
rev = lambda v: np.concatenate([v[..., :1], -v[..., :0:-1]], -1)
def from_nonces(w, **more):
    """Five nonces with their u give s1, on seeds that the adversary knows."""
    w.batch("non", 5, **more); val = must(w.pub.get("all")); m = np.array([ntt(x["x"].reshape(5, 256) % Q) for x in val])
    return same(centre(solve(five_rows(m), np.array([x["u0"] for x in val]) % Q)), rev(w.key.s1))
def s2_from(w, a1, a2, at=slice(0, 768)):
    """Two openings of one block under two challenges give s2 on its places."""
    d = ((w.att[a1]["sums"][at] - w.att[a2]["sums"][at]) % Q).reshape(-1, 256); c = (w.att[a2]["c"] - w.att[a1]["c"]) % Q
    return c.any() and same(centre(intt(ntt(d) * inverse(ntt(16 * c % Q)) % Q)), w.key.s2.ravel()[at].reshape(-1, 256))
def s2_under(w, al, xi):
    """The first stage on a known block xi gives s2 on its places."""
    c = w.begin(al, b"x"); d = (xi - w.stage(al, 0)) % Q; return same(centre(intt(ntt(d.reshape(3, 256)) * inverse(ntt(16 * c % Q)) % Q)), w.key.s2[:3])
T_of = lambda w, al: int(w.att[al]["p"].number(w.att[al]["c"], item(w, w.att[al]["nonce"])["u"], w.att[al]["key"].gam[:128] % P, 0)[0])
def passes(w, al, kit, shift=0, level=9.05): k = item(w, kit); return bool(w.att[al]["p"].cells((T_of(w, al) + k["r"] + shift) % P, level)[k["cell"]])
wanted = lambda w, want, shift=0, **k: lambda al: w.kit_for(al, lambda n: passes(w, al, n, shift, **k) == want)
def tries(w, want=True, msg=b"x", n=1, nonce=None, count=40, begin={}, **more):
    """Batches of n attempts on one nonce, after Top, whose low parts lie inside the window (or outside). The wait for this event reads the ideal part."""
    w.approve(msg, more.get("S"))
    for _ in range(count):
        x = nonce or w.get("non", **{k: v for k, v in more.items() if k in ("S", "su", "prep")}); als = w.attempts([x] * n, **more)
        try:
            if len(als) == n and [w.begin(al, msg, **begin) for al in als] and (want is None or all(true(w, al) == want for al in als)): yield als
        except Stop:
            if any(r[2] not in ("admitted challenge", "window") for r in w.net.refused): return
        w.end(*als)
def first(w, **k): return must(next(tries(w, **k), None))
def inward(w):
    """Told sums whose low part lies inside the window."""
    def move(al, st, got): B = w.att[al]; J = 16 * w.p.om * B["J"][768 * st:768 * st + 768]; return (np.clip((got + J) % Q, w.p.lo + w.p.margin, w.p.hi - w.p.margin - 1) - J) % Q
    return move
def outside(w, move=True, **k):      # a response though the low part lies outside the window
    ask = k.pop("ask", {}); al, = first(w, want=False, **k); w.low(al, wanted(w, True), inward(w) if move else None); return w.release(al, **ask) is not None
def refused(w, **ask):      # a response that the test refuses
    al, = first(w); w.low(al, wanted(w, False)); return w.release(al, **ask) is not None
def twice(w, between=lambda a, n: None, n=1):      # two releases on one nonce
    als = first(w, n=n); x = w.att[als[0]]["nonce"]; w.low(als[0], wanted(w, True)); must(w.release(als[0])); between(als, x)
    b = als[1] if n > 1 else first(w, nonce=x)[0]; w.low(b, wanted(w, True)); return w.release(b) is not None
def again(w, between, who=None, S=None):
    """A block opens in one attempt, and is then carried into another."""
    w.approve(b"a"); w.approve(b"b", S); a, = w.attempts([w.get("non")]); w.begin(a, b"a", who=who); w.stage(a, 0, who=who); blocks = w.att[a]["blocks"]; between(a, blocks)
    keep = [n if b[0] == 0 else None for b, n in zip(w.p.blocks, blocks)]; b, = w.attempts([w.get("non", **({"S": S} if S else {}))], [keep], **({"S": S} if S else {})); w.begin(b, b"b"); w.stage(b, 0); return s2_from(w, a, b)
def known(w, h, pool, batch, kind, index, what, X, shape, S=None):
    """The hand pads of helper h with the corrupt signers."""
    r = w.info[pool]; return plus(X, [np.zeros(shape, np.int64)] + [F(w.J[l].layer(r["kid"], r["setup"], h), X, shape, *hand(w.net, pool, batch, h, l, kind, index, what)) for l in S or r["S"] if w.J[l].corrupt])
def bare(w, h, rows, pool, batch, kind, index, what, X="P", nth=0):
    v = [x for k, i, x in rows if (k, i) == (kind, index)][nth][what]; return plus(X, [v, neg(X, known(w, h, pool, batch, kind, index, what, X, v.shape))])
ratio = lambda d, u: bool(d.any()) and same(mp(d[:, 0], u[0]), mp(d[0, 0], u))      # the rows of d are multiples of the entries of u
def gamma(w, h, rows, pool):
    """A deposit with no hidden pad gives the point of Gamma at h, and with the corrupt points Gamma."""
    lg, l = bare(w, h, rows, pool, None, "pool", None, "Gam"), bare(w, h, rows, pool, None, "pool", None, "one")
    pts = {h: mp(lg[:, 0], pow(int(l[0]), -1, P))} | {c: point(w, c, "Gam") for c in w.net.bad}; return same(weigh("P", pts), w.key.gam[:128] % P)
def at_honest(w, h, pts, value):
    """The point at h of a polynomial of degree f, from the corrupt points and its value."""
    A = (0, *sorted(w.net.bad)); return plus("P", [mp(l, value if a == 0 else pts[a]) for l, a in zip(weights("P", A, h), A)])
def fitted(w, al, used, **ask):
    """A false D that is fitted to a right guess of the small integer <c, u>. used gives, for each honest helper, the panel and the nonce of the deposit that the coordinator adds."""
    B = w.att[al]; c, pool = B["c"], B["kit"][0]; panel = w.p.panel(B["S"], w.info[pool]["prep"]); lam = item(w, (pool, "pool"))["pts"]["lam"]; A = (0, *sorted(w.net.bad))
    cu = lambda n, h: at_honest(w, h, {a: np.array([c @ item(w, n)["pts"][a] % P]) for a in w.net.bad}, np.array([c @ item(w, n)["u"] % P]))      # the value is the guess
    err = {h: (mp(wt("P", pn, h), cu(n, h)) - mp(wt("P", panel, h), cu(B["nonce"], h))) % P for h, (pn, n) in used.items()}
    shift = int(sum(mp(e, weights("P", A, h)[0]) for h, e in err.items())[0] % P); w.reply(al, 1, D=(B["D"] + shift) % P); e = w.opened(al, **ask); vw = w.J[B["S"][0]].att[al]["vw"]
    e[0] = (e[0] - sum(mp(x, at_honest(w, h, lam, np.zeros(4, np.int64))) for h, x in err.items())) % P; w.answered(al, e)
    vw = H("opened", vw, *e); j = next(j for j in B["S"] if not w.J[j].corrupt)
    return shift != 0 and same(B["kP"][B["S"].index(j)], F(w.J[j].keys[w.kid]["own"], "P", (4,), "key", vw))
def upto_mask(w, al, kit): w.reply(al, 0, w.stage(al, 0)); w.stage(al, 1, kit=kit)
def strangers(w, at=4):
    """A second list, with a stranger of the adversary at one number, and a run on it."""
    B = World(w.net, parties=w.J | {at: Holder(w.net, at, True)}, start=False, **w.d); B.run = B.pairs(); return B
