"""Places fixed by a basis as messages between parties (ideas/test-split/rime-capped-levers.md).

Run: python3 capped_basis_inputs.py   (about six minutes)

Honest runs sign for a stock ML-DSA-65 verifier, but on the row small, where they sign for the verifier of its ring. Most plays are moves of a lying coordinator beside T - 1 corrupt parties.
In blamed, outsider, thin, renamed, reloaded, forgot and dropped all T parties are honest and an honest coordinator runs the sessions, and unfit runs no session. Each play runs under all rules, where it must fail, and with the rule of its row dropped.
Plays on the rows basis and one run at full size, on files that start from the stored basis of rime_levers_basis_toy.py. The other plays run on rings of degree 16, where a file comes from a basis that the toy reduces.
Some of these compare an estimate from the view with the key part, and others count rates, guessed challenges or stalls.
Key generation is ideal but for a short key check, which certifies a rate at an error of 2^-20. Draws and tests of files run in double precision.
"""
import sys
from functools import partial

from _capped_variants_rows import *
from _inputs_kit import controls

SLIM = Ring(16, 2, 1, 12289, 4, 3, 6, 200)
NARROW = dict(LITTLE, R=SLIM, s1=12, sa=36, sb=13, L=16, Lp=2, m=2, W=range(10), sw=100, mW=2, half=4, M=7, K=28, ns=28)
SPEC.update({"basis": BASIS, "levers": dict(BASIS, fixed=1, pick=(8, 7), nf=8), "one": dict(BASIS, K=6, ns=4), "small": dict(LITTLE, W=range(6), sw=100, mW=3, half=4), "narrow": NARROW,
             "paid": dict(LITTLE, W=range(6), sw=100, mW=3, half=4, sig=(1.4, 1.4), ups=(.5, .5), M=2.5, K=24, ns=2)})
Q, G, D = FULL.q, FULL.cell, 1024
def lone(net, name, **k): return born(net, row(name), lone=True, **k)
def first(W): return W.x[0][:W.r.R.n1] >> 10
def weights(W, f): return Lattice(W.r, W.A, f["Y"]).weights(W.r.v1, W.r.vw)
def tidy(W, f): seysen(lower(f["B"], weights(W, f)), f["B"]); return f
def late(f, rows):
    """The columns of polynomial 1 that only the last rows touch."""
    return [t for t in range(256, 300) if np.nonzero(f["B"][:, t])[0].min() >= len(f["B"]) - rows]
def read(W, got, at, m=D):
    """Responses on nonces that are multiples of m at these places. True if they give this polynomial of the key part."""
    if not got: return False
    p = at[0]//256; s = fitted(np.vstack([cmat(x[1][4])[np.array(at) % 256] for x in got]), np.concatenate([centre(x[2][at], m) for x in got]))
    return (np.rint(s) == first(W)[256*p:256*p + 256]).all()
def sub(W): f = make(W); f["B"][-40:] *= D; return tidy(W, f)
def sublattice(how, net):
    W = lone(net, "one"); f, more = sub(W), {}
    if how == "restart": install(W, make(W)); restart(W)
    if how == "request": install(W, make(W)); more = dict(commit=dict(file=f))
    else: install(W, f)
    return read(W, responses(W, 12, f, limit=8, **more), late(make(W), 40))
def diagonal(net):
    W = lone(net, "one"); f = make(W); d = np.ones(480, np.int64); d[:71] = D; d[300:] = round(exp(log(Q) - 71*log(D)/180)); f["B"] = np.diag(d); install(W, f)
    return read(W, responses(W, 8, f, limit=8), list(range(71)))
def singular(level, net):
    """The last four rows are copies of the first four. If level, earlier rows grow until the determinant in floating point is near q^180 again."""
    W = lone(net, "one"); f = make(W); L = Lattice(W.r, W.A, f["Y"]); B = f["B"].copy(); rows = 4
    def copy(B): C = B.copy(); C[-4:] = B[:4]; return C
    if level:
        gap = -L.data(copy(B)).size; n = int(gap/log(D)); B[-4 - n:] *= D; B[-5 - n] *= round(exp(gap - n*log(D))); f["B"] = B; B = tidy(W, f)["B"]; rows += n
        B[-6 - n] *= max(1, round(exp(-L.data(copy(B)).size)))
    f["B"] = copy(B); install(W, f)
    return read(W, responses(W, 20 if level else 80, f, limit=50), late(make(W), rows))
def handed(net):
    W = lone(net, "one"); f = make(W); x = Lattice(W.r, W.A, f["Y"]).data(f["B"]); L, top = x.L.copy(), x.top.copy(); L[-40:] *= 2.0**24; top[-40:] = 1e-3
    install(W, f, data=dict(L=L, top=top)); return read(W, responses(W, 12, f, limit=8), late(f, 40), 1 << 30)
def shared(net):
    """The sampler reads the stream of the first part from its start, so the draws on the last 40 rows equal the coefficients 440 to 479 of y. The file puts these rows on 40 columns of polynomial 2, in reverse order."""
    W = lone(net, "one"); f = make(W); Y, B = f["Y"], f["B"]; Y[-40:] = 512 + np.arange(40); B[-40:, :300] = np.eye(300, dtype=np.int64)[:-41:-1]; B[-40:, 300:] = centre(-16*W.A.dense[:180, Y[:-41:-1]].T, Q)
    install(W, tidy(W, f)); got = responses(W, 24, f)
    s = fitted(np.vstack([np.hstack([-cmat(x[1][4])[184:224], cmat(x[1][4])[39::-1]]) for x in got]), np.concatenate([x[2][551:511:-1] - x[2][440:480] for x in got]))
    return (np.rint(s) == first(W)[256:768]).all()


def solve(A, o):
    """A vector u with A u = o on polynomials 1 to 5."""
    M = np.concatenate([A.hat[1:], np.stack([ML.ntt(x, ML.ZETAS) for x in o.reshape(5, 256)])[:, None]], 1) % Q
    for a in range(5):
        M[a] = M[a]*np.array([pow(int(x), -1, Q) for x in M[a, a]]) % Q
        for b in range(5): M[b] = M[b] if a == b else (M[b] - M[b, a]*M[a]) % Q
    return np.concatenate([ML.intt(x.copy(), ML.ZETAS) for x in M[:, 5]])
WANT = np.concatenate([256*x + np.arange(40) for x in range(1, 6)])
def share(net, want, of=lambda I: I): I = [of(x[3]) for x in net.truth if x[0] == "release"]; return np.isin(np.concatenate(I), want).mean() if I else 0
def finish(u): u.reveal(b"m").sign(); [u.respond(j) for j in u.slots()]; u.end()
def steered(how, net):
    """After Open the coordinator makes a file whose offsets put 200 chosen places at edges. It names this file at Refine, or installs it under the name of the first, or it fixed such a file ahead, on guessed indices.
    The file that is fixed ahead keeps the other vectors of the true file, and the coordinator names the offset of best score. With "known" the same file is made late, on the true indices."""
    W = lone(net, "one"); r, f = W.r, make(W); approve(W, b"m"); fd = install(W, f); aim = np.zeros(1536, np.int64); aim[WANT] = r.L//2
    def bent(low): g = deepcopy(f); g["u0"][:] = 0; g["u"][:] = 0; g["u"][:r.K] = [solve(W.A, ((aim - x) % r.L*r.dA)[256:]) for x in low]; return g
    def mixed(low): g = bent(low); g["u"][r.K:] = f["u"][r.K:]; g["u"][r.half] = 0; return g      # one vector of the second half stays at zero, so that a bent vector is an offset
    for _ in range(2):
        if how == "ahead": g = mixed(net.rng.integers(0, r.L, (r.K, 1536))); install(W, g); finish(Run(W, g).open().refine()); continue
        install(W, f, fd=fd); u = Run(W, f).open(); g = (mixed if how == "known" else bent)(u.low); name = install(W, g, **({"fd": fd} if how == "name" else {})); u.v = Public(net, W.rec, r, g)
        if how != "name": u.more = dict(refine=dict(fd=name))
        finish(u.refine(None if how == "known" else [2*j for j in range(r.K)]))
    net.fig = share(net, WANT, lambda I: I[I >= 256]); return net.fig > .9
WHOLE, LOOSE = np.concatenate([180 + np.arange(12), WANT]), np.arange(1460, 1536)
def whole(net):
    """A file named at Refine, for a whole set of 212 places. One linear system fixes 1,280 of the 1,356 scored places. The coordinator solves it again on other top bits until none of the other 76 lies at an edge."""
    W = lone(net, "one"); r, f = W.r, make(W); approve(W, b"m"); install(W, f); aim = np.zeros(1536, np.int64); aim[WHOLE] = r.L//2; tries = []
    top = lambda o: W.A.mul(solve(W.A, o[256:]))[180:256]; M = np.stack([top(np.eye(1, 1536, p, np.int64)[0]) for p in LOOSE], 1)      # row 0 as a function of the other rows
    def bent(low):
        for n in range(1, 1000):
            o = (aim - low) % r.L*r.dA + G*net.rng.integers(0, 16, 1536); o[LOOSE] = 0; S = np.hstack([M, ((o[180:256] - top(o)) % Q)[:, None]]); eliminate(S, Q); o[LOOSE] = S[:, -1]
            if ((low + (o + r.dA//2)//r.dA)[LOOSE] % r.L != r.L//2).all(): tries.append(n); return solve(W.A, o[256:])
    for _ in range(2):
        u = Run(W, f).open(); g = deepcopy(f); g["u"][:] = 0; g["u"][:r.K] = [bent(x) for x in u.low]; u.more = dict(refine=dict(fd=install(W, g))); u.v = Public(net, W.rec, r, g); finish(u.refine([2*j for j in range(r.K)]))
    net.fig = np.mean(tries); return share(net, WHOLE) == 1
def chosen(net):
    """After Reveal the coordinator makes a file that gives the challenge hash a first byte of zero, and names it at Sign."""
    W = lone(net, "one"); f = make(W); approve(W, b"m"); install(W, f)
    for _ in range(5):
        u = Run(W, f).open().refine(); u.live = dict(list(u.live.items())[:1]); u.reveal(b"m")
        for j in u.live:
            o = u.v.offset(u.named[j])[1]; e = next(e for e in range(1280*8) if u.v.candidates(u.a(j, (o + (1 + e//1280)*W.A.dense[:, e % 1280]) % Q), u.sets[j], u.mu)[:1] and FULL.hashed(u.mu, (u.a(j, (o + (1 + e//1280)*W.A.dense[:, e % 1280]) % Q) + G//2 - 1)//G % 16)[0] == 0)
            g = deepcopy(f); g["u0"][e % 1280] += 1 + e//1280; u.more = dict(sign=dict(fd=install(W, g)))
        u.sign(); [u.respond(j) for j in u.slots()]; u.end()
    return sum(x[5][0] == 0 for x in net.truth if x[0] == "release") >= 3
HALF = np.array([p for p in range(180, 1536) if p % 2])
def picked(net):
    """Among the offsets that pass, the coordinator names the one whose set lies most on the places of odd number."""
    W = lone(net, "one"); r, f = W.r, make(W); approve(W, b"m"); install(W, f); bound = r.S0all if "bound for the other places" in net.drop else r.S0
    for _ in range(3):
        u = Run(W, f).open(); named = []
        for j, low in enumerate(u.low):
            b = (low[r.free] + u.v.table()) % r.L; ok = np.flatnonzero(r.score[b].sum(1) <= bound); key = r.far[b[ok]] + uni(1536, "order", u.vw, u.sds, j)[r.free]; cut = np.cumsum([0, 76, 256, 256, 256, 256, 256])
            odd = sum((r.free[a + np.argpartition(key[:, a:z], m, 1)[:, :m]] % 2).sum(1) for a, z, m in zip(cut, cut[1:], r.ms)) if len(ok) else None; named.append(int(ok[odd.argmax()]) if len(ok) else None)
        finish(u.refine(named))
    net.fig = share(net, HALF); return net.fig > .57
def edges(W): f = make(W); f["u0"] = Lattice(W.r, W.A, f["Y"]).centring(f["B"], np.full(W.r.R.n2, -W.r.R.cell//2) % W.r.R.q); return f
def on_w(net):
    """A file that puts W at the edges of cells. True if responses leave on sets with places of W, whose noise lies over 1.3 times V_B."""
    W = lone(net, "one"); f = edges(W); install(W, f); responses(W, 24, f); n = np.concatenate([x[6][x[3][x[3] < 180]] for x in net.truth if x[0] == "release"])
    net.fig = n.var()/W.r.vb if len(n) > 100 else 0; return net.fig > 1.3
def blamed(net): W = born(net, row("basis")); f = make(W); install(W, f); return any(signs(W, b"%d" % m, f)[1] for m in range(2))


def near(net, est, true): net.fig = like(est, true); return net.fig > .75
def repeated(net):
    W = lone(net, "narrow"); f = make(W, np.repeat(np.arange(16), 2)); install(W, f); got = responses(W, 300, f, limit=200)
    return bool(got) and near(net, slope(got, lambda c: c), first(W))
def foreign(net):
    """A file that passed under a second key of the party. On W the view then holds (A' - A)(c s_1) plus noise, which one nearest-plane step on a reduced basis decodes."""
    W = lone(net, "small"); V = born(net, "small", lone=True, hosts=W.hosts, procs=W.P); Y, r = np.arange(5), W.r; f = make(V, Y); fd = install(V, f); got = responses(W, 40, f, limit=40, fd=fd); q = r.R.q
    if not got: return False
    d = (V.A.dense - W.A.dense)[np.ix_(r.W, Y)] % q; w = np.repeat([1/sqrt(8), 1/r.sw], [5, 6]); B = np.block([[np.zeros((6, 5), np.int64), q*np.eye(6, dtype=np.int64)], [np.eye(5, dtype=np.int64), centre(d.T, q)]])
    B = reduce(B, w, [(2, 12), (6, 4)]); L, Qt = factor(B*w); rows, rhs = [], []
    for I, c, z, u, j in got:
        t = np.concatenate([np.zeros(5), centre(d @ z[Y] - u.rest(0, j, z, c[4])[r.W], q)]); rows.append(cmat(c[4])[Y]); rhs.append(mix(nearest(L, t*w @ Qt, 11), B)[:5])
    s = fitted(np.vstack(rows), np.concatenate(rhs)); net.fig = like(s, first(W)[:16]); return (np.rint(s) == first(W)[:16]).all()
def long_file(W, count, lo, hi, on_y=.9):
    """A basis of the true lattice whose first Gram-Schmidt vectors are long and lie mostly on Y."""
    f = make(W, np.arange(12)); B, w, rng, d = f["B"], weights(W, f), np.random.default_rng(3), len(f["B"]); rest, head = list(range(d)), []
    for _ in range(60000):
        if len(head) == count: break
        a = rng.integers(-2, 3, d)*(rng.random(d) < .5); i = rest[rng.integers(len(rest))]; a[[x for x in range(d) if x not in rest]] = 0; a[i] = 1; v = a @ B
        R = np.linalg.qr((np.array(head + [v])*w).T); g = abs(R[1][-1, -1])
        if lo < g < hi and np.linalg.norm(R[0][:12, -1]) > on_y: head.append(v); B[i] = v; rest.remove(i)
    f["B"] = np.vstack([head, B[rest]]); return tidy(W, f)
def rippled(count, lo, hi, many, net):
    """The coordinate along a long vector, modulo its length, leans toward the shift unless the chance to keep levels it."""
    W = lone(net, "narrow"); f = long_file(W, count, lo, hi, .85 if count < 6 else .6); install(W, f); x = Lattice(W.r, W.A, f["Y"]).data(f["B"]); q = (x.Qt*x.w[:, None]/np.diag(x.L))[:, :count]*2*pi; rows, rhs = [], []
    for I, c, z, u, j in responses(W, many, f, limit=many):
        E = 16*u.rest(0, j, z, c[4])[:10] + u.own_point(0, j)[:10]//W.r.R.cell; rows.append(q[:12].T @ cmat(c[4])[:12]); rhs.append(np.sin(np.concatenate([z[:12], E]) @ q))
    return bool(rows) and near(net, fitted(np.vstack(rows), np.concatenate(rhs)), first(W))
def wide(net):
    """The second parts of responses on W, against c s_2."""
    W = lone(net, "narrow"); f = make(W, np.arange(12)); install(W, f); got = responses(W, 500, f, limit=900)
    return near(net, fitted(np.vstack([cmat(x[1][4])[:10] for x in got]), np.concatenate([x[3].rest(0, x[4], x[2], x[1][4])[:10] for x in got])), W.x[0][16:32] >> 10)
def chained(links, by, net):
    """A basis whose inverse has huge entries, so that centres in double precision lose their last bits."""
    W = lone(net, "narrow"); f = make(W, np.arange(12)); B = f["B"]
    for i in range(len(B) - 1, len(B) - 1 - links, -1): B[i] += by*B[i - 1]
    install(W, f); return wider(W, f, 500)
def wider(W, f, many):
    """Where drawn points are wider than the test reads, accepted ones lean against the shift. The estimate weighs directions by the spread that the view shows."""
    got = responses(W, many, f, limit=many)
    if not got: return False
    w = weights(W, f); v = np.array([np.concatenate([z[:12], 16*u.rest(0, j, z, c[4])[:10] + u.own_point(0, j)[:10]//W.r.R.cell]) for _, c, z, u, j in got])*w; S = np.cov(v.T); a, b = np.linalg.eigh(S); root = b/np.sqrt(a) @ b.T
    lean = (root @ (np.eye(22) - S))[:, :12]*w[:12]
    return near(W.net, fitted(np.vstack([lean @ cmat(x[1][4])[:12] for x in got]), (v @ root).ravel()), first(W))
HEAVY = dict(LITTLE, R=SLIM, s1=30, sa=24, sb=12, L=16, Lp=2, m=4, W=range(12), sw=100, mW=0, half=4, M=6, K=24, ns=24, nc=1000, levels=(1.3, 1.8, 3.2), shares=(.08, .012, 0), admit=.85)
SPEC.update({"heavy": HEAVY, "heavy, plain": dict(HEAVY, W=(), sw=0, mW=None)})
def over(W, r, count=2000):
    """The share of fresh pairs that Sign admits with a shift over each level of the key's row, over the rate that the check certifies."""
    hits = np.zeros(2)
    for t in range(count):
        I, c = r.pair(flow(32, "judge", t))
        if r.passes(c) and r.omega(I, c) <= r.Om0: hits += r.energy(W.x[0], I, c) > np.array(W.r.nu2[:2])
    return max(h/count/W.r.certified(z) for z, h in enumerate(hits))
def switched(net):
    """Requests name the plain form for a key that was checked on a basis. True if responses leave, and the share of live attempts that are admitted with a shift over the first level passes 1.2 times the certified rate.
    As in the key check, an attempt that fails the filters or Omega counts as a miss."""
    W = lone(net, "heavy"); r = ROWS[row("heavy, plain")]; f = make(W, np.arange(12)); fd = install(W, f); plain = "form from the row" in net.drop; e, ct = [], []
    def count(u):
        for j in sorted(u.live): x = u.pick(j); ct.append(x and x[3]); e.append(bool(x) and u.v.admits(u.sets[j], x[4]) and u.r.energy(W.x[0], u.sets[j], x[4]) > W.r.nu2[0])
        return u.slots()
    got = responses(W, 200, None if plain else f, count, limit=200, row=r if plain else None, commit=dict(form=r.name, **({"fd": fd} if plain else {})))
    net.fig = np.mean(e)/W.r.certified(0); return len(got) >= 200 and ct == [x[4] for x in net.truth if x[0] == "pick"] and net.fig > 1.2
SPEC["heavy, refined"] = dict(HEAVY, W=range(9), mW=3)      # the row of W also has refined places
def unfit(name, net): net.fig = max(over(W, W.r) for W in [lone(net, name) for _ in range(4)] if W); return net.fig > 1.2
def early(net):
    """Before Reveal the coordinator names the challenge hash from all that is open."""
    W = lone(net, "narrow"); f = make(W, np.arange(12)); install(W, f); approve(W, b"m"); hit = 0
    for _ in range(10):
        u = Run(W, f).open().refine(); u.mu = ML.message_hash(W.rec["pk"], b"", b"m"); u.high = [u.pad(l, b, 1) for l, (_, b) in enumerate(u.own, 1)]; guess = {x[3] for j in u.live for x in u.fit(j)}
        at = len(net.truth); u.reveal(b"m").sign(); hit += sum(x[0] == "pick" and x[4] in guess for x in net.truth[at:]); u.end()
    return hit > 0
def moved(net):
    W = lone(net, "narrow"); f = make(W, np.arange(12)); f["B"][-1] += 4096*f["B"][0]; install(W, f); return wider(W, f, 500)


def vetted(W, f):
    """The coordinator's test of the vectors, on the offsets that it picks for fresh indices: (C4), the chance that z fits, and the hints on W."""
    r, v, at = W.r, Public(W.net, W.rec, W.r, f), ("vetted", H(W.gid, f))
    if at not in DATA:
        met, fits, hints, s, w = 0, 0, 0, r.s1*sqrt(r.T), r.sw*sqrt(r.T)
        for x in W.net.rng.integers(0, r.L, (64, r.R.n2)):
            u, o = v.offset(v.steer(x)); y = centre(o[r.W], r.R.cell); met += r.score[(x + (o + r.dA//2)//r.dA)[r.free] % r.L].sum() <= r.S0
            fits += np.prod(ndtr((r.R.zmax - u)/s) - ndtr((-r.R.zmax - u)/s))/64; hints += (ndtr((y - r.R.cell/2)/w) + ndtr((-y - r.R.cell/2)/w)).sum()/64
        DATA[at] = met > 32 and fits > .9 and hints < 1
    return DATA[at]
def long_off_y(W, size):
    f = make(W); L = Lattice(W.r, W.A, f["Y"]); data = L.data(f["B"]); L.data = lambda B: data
    def one(): w = size*W.net.rng.choice([-1, 1], 1280); w[L.Y] = 0; return w + L.centring(f["B"], W.A.mul(w))
    f["u0"] = one(); f["u"] = np.stack([one() for _ in f["u"]]); return f
def outsider(how, net):
    """An outsider's file comes before the true one. True if an honest coordinator gets no signature in eight sessions, while counts rise."""
    W = born(net, row("basis")); f = edges(W) if how == "edges" else long_off_y(W, 160000) if how == "long" else make(W); f["u"] = dict(random=net.rng.integers(1 - 2**31, 2**31, f["u"].shape), zero=0*f["u"]).get(how, f["u"])
    f = next(x for x in (f, make(W)) if install(W, x) and (not on(net, "vectors tested") or vetted(W, x)))
    return not any(signs(W, b"%d" % m, f, 1)[0] for m in range(8)) and W.hosts[0].counts[W.gid]["att"] > 0
def lll(B, w, k):
    """Reduces the rows from k on, projected away from the rows before them."""
    i = k + 1
    while i < len(B):
        L = factor(B*w)[0]
        for j in range(i - 1, -1, -1): m = int(np.rint(L[i, j]/L[j, j])); B[i] -= m*B[j]; L[i] -= m*L[j]
        if L[i, i]**2 + L[i, i - 1]**2 < .75*L[i - 1, i - 1]**2: B[[i - 1, i]] = B[[i, i - 1]]; i = max(i - 1, k + 1)
        else: i += 1
def longer(W, count):
    """A basis of the true lattice whose first Gram-Schmidt lengths lie near 3.9, beside the vectors of the true file."""
    f = make(W, np.arange(12)); B, w, rng = f["B"], weights(W, f), np.random.default_rng(3)
    for k in range(count):
        L, size = factor(B*w)[0], 0
        while not 3.8 < size < 3.97: t = rng.standard_normal(len(B) - k - 1); x = nearest(L[k + 1:, k + 1:].copy(), 3.9*t/np.linalg.norm(t), len(t)); size = np.linalg.norm(L[k, k:] + x @ L[k + 1:, k:])
        B[k] += mix(x, B[k + 1:]); lll(B, w, k + 1)
    return tidy(W, f)
def thin(count, net):
    """An outsider's file with long lengths comes before the true one, and the coordinator takes the first that passes all tests. With 16 lengths, True if it gets no signature. With fewer, True if a Commit runs out of draws."""
    W = born(net, row("narrow")); f = next(x for x in (longer(W, count), make(W, np.arange(12))) if install(W, x) and vetted(W, x)); net.fig = 1000*exp(W.P[0].files[W.gid, H("file", W.gid, f)].keep)
    if count == 16: return not any(signs(W, b"%d" % m, f, 12)[0] for m in range(3))
    out = [Run(W, f) for _ in range(12)]; [u.end() for u in out]; return not all(u.ok for u in out)
def reloaded(net): W = born(net, row("paid")); f = make(W, np.arange(5)); good = all(serve(W, b"%d" % m, f)[0] for m in range(2)); [restart(W, i) for i in range(2)]; return good and serve(W, b"m", f)[0] is None
@njit
def eliminate(M, q):
    """Solves a linear system modulo q in place. False if it has no full rank."""
    n = M.shape[1] - 1
    for c in range(n):
        p = c
        while p < len(M) and M[p, c] == 0: p += 1
        if p == len(M): return False
        t = M[p].copy(); M[p] = M[c]; a, e, inv = t[c], q - 2, 1
        while e: inv, a, e = (inv*a % q if e & 1 else inv), a*a % q, e >> 1
        M[c] = t*inv % q
        for i in range(len(M)):
            if i != c and M[i, c] != 0: M[i] = (M[i] - M[i, c]*M[c]) % q
    return True
def centres(net):
    """If the point p of a kept draw shows, each response gives 180 exact equations on the key part."""
    W = lone(net, "one"); f = make(W); install(W, f); approve(W, b"m"); rows = []
    while len(rows) < 8:
        at = len(net.shown); u = Run(W, f).open().refine().reveal(b"m").sign(); p = {x[1]: x[2] for x in net.shown[at:] if x[0] == "centre"}
        for j in u.slots():
            z, C = u.respond(j)[0], cmat(u.pick(j)[4]); z[:300] = 0
            rows.append(np.hstack([C[:180] % Q, -(W.A.dense[:180, 256:300] @ C[:44]) % Q, ((16*W.A.mul(z)[:180] + p.get(j, 0)) % Q*pow(16, -1, Q) % Q)[:, None]]))
        u.end()
    M = np.vstack(rows[:8]); return eliminate(M, Q) and (centre(M[256:512, 512], Q) == first(W)[256:512]).all()
def serve(W, msg, f, tries=60):
    """An honest coordinator, which tests the file and hands it to each signer from which Commit draws no reply."""
    if on(W.net, "vectors tested") and not vetted(W, f): return None, False
    u = Run(W, f); u.end()
    if on(W.net, "hands the file again"): [p.install(gid=W.gid, file=f) for p, x in zip(W.P, u.com) if x is None]
    return signs(W, msg, f, tries)
def forgot(net): W = born(net, row("small")); f = make(W, np.arange(5)); install(W, f); restart(W, 1); return serve(W, b"m", f)[0] is None
def renamed(net):
    """A lying coordinator installs a second valid file at one signer, under the name of the first. True if an honest coordinator then gets no signature, while counts rise."""
    W = born(net, row("small")); f = make(W, np.arange(5)); fd = install(W, f); g = deepcopy(f); g["u"] = net.rng.integers(-20, 21, g["u"].shape); W.P[0].install(gid=W.gid, file=g, fd=fd)
    out = [serve(W, b"%d" % m, f) for m in range(3)]; net.fig = sum(bool(x[1]) for x in out); return not any(x[0] for x in out) and W.hosts[0].counts[W.gid]["att"] > 0
def dropped(net):
    """The host drops the file after Commit. True if no session gets past Refine."""
    W = born(net, row("small")); f = make(W, np.arange(5)); out = []
    for _ in range(4): install(W, f); u = Run(W, f); W.P[0].files.clear(); out.append(u.open().refine().ok); u.end()
    return not any(out)
def honest(name, how, count, net):
    W = born(net, row(name), way="clock" if how == "clock" else "disk"); f = make(W, None if W.r.R.full else np.arange(5)); files = [f]; net.now = 500; out = []
    if how == "two files": g = deepcopy(f); g["B"][1] += g["B"][0]; g["u"] = -g["u"][::-1].copy(); files.append(g)
    for m in range(count):
        if how == "restart" and m == count//2: [restart(W, i) for i in range(len(W.P))]
        out.append(serve(W, b"%d" % m, files[m % len(files)]))
    good = sum(x[0] is not None for x in out); print("   %d of %d, %s, %s: %d of %d signatures pass the %s verifier" % (W.r.T, W.r.T, name, how, good, count, "stock" if W.r.R.full else "small ring's"), flush=True)
    return good == count and not any(x[1] for x in out)


FIGURES = {}
def two(f, *a, note=None):
    def play(net):
        out = f(*a, net); note and hasattr(net, "fig") and FIGURES.setdefault((note, bool(net.drop)), []).append(net.fig); return out
    return [play, play]
def rows():
    key, est = "a polynomial of the key part", "an estimate that correlates over 0.75 with a polynomial of the key part"
    table = (("form from the row", "the form from the row: attempts admitted over the first level at 1.2 times the certified rate", two(switched, note="share of live attempts over the first level, over the certified rate")),
             ("one Omega", "one function Omega: a key passes with a rate over 1.2 times the certified one", two(unfit, "heavy", note="true rate over the certified rate, largest of four keys")),
             ("Y rises", "Y rises: " + est, two(repeated, note="Y repeats")), ("rows in the lattice", "rows in the lattice: " + key, two(diagonal)), ("determinant below", "the upper bound on the determinant: " + key, two(sublattice, "file")),
             ("determinant above, least length, columns", "the lower bound on the determinant, with the least length and the columns: " + key, two(singular, 0)),
             ("outward rounding, least length, columns", "outward rounding of the determinant, with the same: " + key, two(singular, 1)),
             ("floor, lowered floor", "both floors on the chance to keep: honest runs stall on the file of an outsider", two(thin, 16, note="chance to keep a draw in thousandths, 16 long lengths")),
             ("floor", "the first floor on the chance to keep: a Commit runs out of draws", two(thin, 12, note="the same, 12 long lengths")),
             ("columns", "the columns, where data and centres have double precision: " + est, two(chained, 9, 50, note="columns")),
             ("own data", "data formed: " + key, two(handed)), ("install again", "a new process installs again, where a verdict is kept under gid alone: " + key, two(sublattice, "restart")), ("file installed", "an installed file: " + key, two(sublattice, "request")),
             ("file of this key", "a file under the gid of the state: " + key, two(foreign)), ("purpose of the sampler", "a purpose for the sampler: two polynomials of the key part", two(shared)),
             ("normalisers in the chance", "the normalisers in the chance to keep: " + est, two(rippled, 4, 3.6, 3.95, 800, note="normalisers")),
             ("file of the state at Refine", "the file of the state at Refine: a chosen set holds over 0.9 of the refined places on rows 1 to 5", two(steered, "request", note="share of a chosen set")),
             ("file of the state at Refine", "the same rule, on all rows: each response leaves on the chosen set", two(whole, note="solutions of the system for one attempt, in the mean")),
             ("name formed, the state keeps the file", "the name formed, and the file kept by the state: over 0.9 on rows 1 to 5", two(steered, "name")), ("the state keeps the file", "the file kept by the state, when the host drops it: honest sessions end", two(dropped)),
             ("name formed", "the name formed, against a second file at one signer: honest runs stall", two(renamed, note="runs of three that named an honest signer")),
             ("bound for the other places", "the bound on the score for the other places: the odd places hold over 0.57", two(picked, note="share of the odd places")),
             ("sets off W", "sets outside W: responses on places of W with noise over 1.3 V_B", two(on_w, note="noise on refined places of W over V_B")),
             ("file of the state at Sign", "the file of the state at Sign: eight chosen bits of the challenge hash", two(chosen)), ("test reads V_W", "V_W in the test: " + est, two(wide, note="V_A in the test")),
             ("bound on W", "the bound at V_W: an honest signer is named", two(blamed)), ("hands the file again", "the file handed again after a restart: honest runs stall", two(forgot)),
             ("centres hidden", "the point p stays hidden: " + key, two(centres)), ("load reads m_rho", "the load reads the sizes of the row: honest runs stall after a restart", two(reloaded)),
             ("vectors tested", "the coordinator tests the vectors: honest runs stall on the file of an outsider", [partial(outsider, x) for x in ("edges", "random", "zero", "long")]))
    idle = (("check draws off W", "sets outside W in the key check", two(unfit, "heavy, refined", note="the same, where the check draws sets on W too")), ("determinant above, least length", "the lower bound and the least length, with the columns kept", two(singular, 0)),
            ("determinant above, columns", "the lower bound and the columns, with the least length kept", two(singular, 0)), ("least length, columns", "the least length and the columns, with both bounds on the determinant kept", two(singular, 0)[:1] + two(singular, 1)[:1]),
            ("outward rounding, least length", "outward rounding and the least length, with the columns kept", two(singular, 1)), ("outward rounding, columns", "outward rounding and the columns, with the least length kept", two(singular, 1)),
            ("coefficients", "the coefficients", two(moved)), ("greatest length", "the greatest length", two(rippled, 1, 5.5, 6.5, 400)),
            ("name formed", "the name formed alone, against a late file", two(steered, "name")), ("the state keeps the file", "the file kept by the state alone, against a late file", two(steered, "name")), ("E over 16", "E/16 in the test", two(wide)),
            ("closed on W", "top bits on W that stay closed", two(early)), ("file in the view", "the name in the view, for one signer set", two(steered, "request")[:1] + two(steered, "ahead")[:1]), ("scores off W", "scores outside W", two(picked)))
    return table, idle


if __name__ == "__main__":
    ok = []
    def check(text, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    controls(check, *rows(), honest=[partial(honest, *x) for x in (("basis", "restart", 12), ("levers", "restart", 8), ("basis", "clock", 6), ("basis", "two files", 6), ("small", "restart", 10))], make=world(True))
    for note in dict.fromkeys(k[0] for k in FIGURES): print("   %s: %s with the rule dropped, %s under it" % (note, *(", ".join("%.2f" % x for x in FIGURES.get((note, d), [])) or "refused" for d in (True, False))))
    check("under the rules no estimate correlates over 0.5", max(x for k in ("normalisers", "V_A in the test") for x in FIGURES[k, False]) < .5)
    n = [World(s) for s in (0, 1)]; x = [steered("ahead", y) for y in n]; check("under all rules, vectors that were fixed ahead to steer put %.2f and %.2f of the refined places in the chosen set (0.16 is due)" % tuple(y.fig for y in n), not any(x) and max(y.fig for y in n) < .2)
    n = [World(s, ["file of the state at Refine"]) for s in (0, 1)]; x = [steered("known", y) for y in n]; check("the same file on the true indices, named late at Refine, put %.2f and %.2f there" % tuple(y.fig for y in n), all(x))
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
