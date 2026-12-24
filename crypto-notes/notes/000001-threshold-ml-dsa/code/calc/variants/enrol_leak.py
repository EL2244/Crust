#!/usr/bin/env python3
"""Linear-algebra model of resharing with enrolled pads (proofs/lower-bounds/enrolment.md, section 5).  Run: python3 enrol_leak.py
Every value is a linear form over F_p in the secret and uniform coins.  A view fixes the secret
iff the secret's form lies in the span of the view; otherwise it hides it perfectly.
A hashed pad is a fresh coin that joins the view once its seed lies in the span (closure)."""
import itertools, random, sys
P = 10007
class W:                                   # a world: variables, view, seeds
    def __init__(s): s.n = 1; s.view = []; s.links = []
    def var(s): s.n += 1; return {s.n - 1: 1}
    def show(s, *f): s.view += [dict(x) for x in f]
    def hashed(s, seed):                   # a pad expanded from a seed
        v = s.var(); s.links.append((seed, v)); return v
    def basis(s):
        B = {}
        for f in s.view: ins(B, f)
        done = set(); again = True
        while again:
            again = False
            for i, (seed, v) in enumerate(s.links):
                if i not in done and not red(B, seed): done.add(i); ins(B, v); again = True
        return B
    def knows(s, f): return not red(s.basis(), f)
SEC = {0: 1}
def add(*t):                               # add((c, form), ...)
    o = {}
    for c, f in t:
        for k, v in f.items(): o[k] = (o.get(k, 0) + c * v) % P
    return {k: v for k, v in o.items() if v}
def red(B, f):
    f = dict(f)
    while f:
        k = max(f)
        if k not in B: 
            # keep reducing lower terms is not needed: nonzero remainder has a pivot outside B
            return f
        f = add((1, f), (-f[k], B[k]))
    return f
def ins(B, f):
    f = red(B, f)
    if f: k = max(f); B[k] = add((pow(f[k], -1, P), f))
def lag(xs, x):
    o = []
    for a in xs:
        c = 1
        for b in xs:
            if b != a: c = c * (x - b) * pow(a - b, -1, P) % P
        o.append(c)
    return o
def interp(pts, x):                        # pts: {x: form}
    xs = list(pts); return add(*zip(lag(xs, x), [pts[a] for a in xs]))
def first(w, pts, T):                      # first sharing
    base = {0: SEC}
    for x in pts[:T - 1]: base[x] = w.var()
    return {x: interp(base, x) for x in pts}
def deal(w, sj, pads, T2, base=None, zero=()):
    """pads: {point: form}; returns subshares; posts the offsets"""
    pts = list(pads); pd = {x: ({} if x in zero else pads[x]) for x in pts}
    base = base or pts[:T2 - 1]
    poly = {0: sj}; poly.update({b: pd[b] for b in base})
    h = {x: interp(poly, x) for x in pts}
    w.show(*[add((1, h[x]), (-1, pd[x])) for x in pts if x not in base])
    return h
def combine(hs, S):                        # hs: {j: subshares}
    L = dict(zip(S, lag(S, 0))); pts = list(hs[S[0]])
    return {x: add(*[(L[j], hs[j][x]) for j in S]) for x in pts}
def size(N): f = (N - 1) // 3; return f, N - f
def line(name, got, want):
    ok = got == want; print(("pass " if ok else "FAIL ") + name + ": " + str(got)); return ok

def one_run(N, C, C2, opened, dealers=None, N2=None):
    N2 = N2 or N; f, T = size(N); f2, T2 = size(N2); w = W()
    old = list(range(1, N + 1)); new = list(range(1, N2 + 1)); F = first(w, old, T)
    for j in (dealers or old):
        pads = {k: w.var() for k in new}; deal(w, F[j], pads, T2)
        w.show(*[pads[k] for k in new if j in C or k in C2 or (j, k) in opened])
    w.show(*[F[j] for j in C]); return w.knows(SEC)

def m1():
    ok = True
    for N in (4, 7):
        f, T = size(N); R = range(1, N + 1)
        leaks = sum(one_run(N, set(C), set(D), set()) for C in itertools.combinations(R, T - 1) for D in itertools.combinations(R, T - 1))
        ok &= line(f"M1 N={N}: leaks over all sets of T-1 old and T'-1 new", leaks, 0)
        ok &= line(f"M1 control N={N}: T old leak", one_run(N, set(range(1, T + 1)), set(), set()), True)
        ok &= line(f"M1 control N={N}: T' new leak", one_run(N, set(), set(range(1, T + 1)), set()), True)
    return ok
def m2(rng):
    ok = True
    for N, N2 in ((4, 4), (7, 7), (7, 4), (4, 7)):
        f, T = size(N); f2, T2 = size(N2); bad = bad1 = leaks = 0
        for _ in range(1500):
            C = set(rng.sample(range(1, N + 1), rng.randint(0, T - 1))); C2 = set(rng.sample(range(1, N2 + 1), rng.randint(0, T2 - 1)))
            D = rng.sample(range(1, N + 1), rng.randint(1, N)); q = rng.random()
            O = {(j, k) for j in D for k in range(1, N2 + 1) if rng.random() < q}
            got = one_run(N, C, C2, O, D, N2); leaks += got
            cnt = lambda th: len(C | {j for j in D if len({k for k in range(1, N2 + 1) if (j, k) in O} | C2) >= th})
            bad += got != (cnt(T2) >= T); bad1 += got != (cnt(T2 - 1) >= T)
        ok &= line(f"M2 N={N},N'={N2}: rule against rank, mismatches of 1500 ({leaks} leak)", bad, 0)
        ok &= line(f"M2 control: threshold one too low mismatches ({bad1})", bad1 > 0, True)
    return ok
def erosion(N, u, a, both=0):              # least set of machines that sit in both committees; U and A share both slots
    f, T = size(N); U = set(range(1, u + 1)); A = set(range(1, both + 1)) | set(range(N - a + both + 1, N + 1))
    O = {(j, k) for j in U for k in A}
    for m in range(0, N + 1):
        for M in itertools.combinations(range(1, N + 1), m):
            if one_run(N, set(M), set(M), O): return m
def m5():
    ok = True
    for N in (7,):
        f, T = size(N)
        for u in range(0, 4):
            for a in range(0, f + 1):
                ok &= line(f"M3 N={N} u={u} a={a}: least coalition, T-min(u,a)={T-min(u,a)}", erosion(N, u, a), T - min(u, a))
        shared = [(u, a, b) for u in range(1, 4) for a in range(1, f + 1) for b in range(1, min(u, a) + 1)]
        ok &= line(f"M3 N={N}: the cells above take U and A on disjoint slots; of {len(shared)} cells with shared slots, those that miss T-min(u,a)", sum(erosion(N, *x) != T - min(x[:2]) for x in shared), 0)
        miss = sum(erosion(N, u, a) != T - max(u, a) for u in range(4) for a in range(f + 1))
        ok &= line(f"M3 control: T-max(u,a) misses ({miss} of 12 cells)", miss > 0, True)
        ok &= line("M3 control: at u = a = 3 > f on disjoint slots the least coalition is not T-min(u,a) = 2", erosion(N, 3, 3), 3)
        M, left = {1, 2, 3}, {(j, k) for j in (4, 5) for k in (6, 7)}    # they keep the chain keys of slots 4 and 5
        ok &= line("M3 N=7 a=2: three machines that changed slots leak", one_run(N, M, M, left), True)
        ok &= line("M3 control: the same machines in unchanged slots leak", one_run(N, M, M, set()), False)
    return ok

def two_runs(N, poly, same_dealer=False, same_committee=False, swap_honest=False):
    f, T = size(N); w = W(); old = list(range(1, N + 1)); F = first(w, old, T)
    C = old[:T - 1]; j1, j2 = old[T - 1], old[T - 1 if same_dealer else T]
    hon = list(range(1, f + 2)); c1 = list(range(f + 2, N + 1))      # ids = points
    c2 = c1 if (same_committee or swap_honest) else [x + N for x in c1]
    ids = set(hon) | set(c1) | set(c2) | {'z'}
    pads = {}
    for k in ids:
        if poly: b = {x: w.var() for x in old[:T]}; pads[k] = {j: interp(b, j) for j in old}
        else: pads[k] = {j: w.var() for j in old}
        w.show(*[pads[k][j] for j in old if j in C or k in c1 or k in c2])
    w.show(*[F[j] for j in C])
    deal(w, F[j1], {k: pads[k][j1] for k in hon + c1}, T)
    second = {k: pads[k][j2] for k in hon + c2}
    if swap_honest: second[hon[0]] = pads['z'][j2]
    pts = list(second); deal(w, F[j2], second, T, base=pts[-(T - 1):] if same_committee else None)
    return w.knows(SEC)
def m3():
    ok = True
    for N in (4, 7, 10):
        ok &= line(f"M4 N={N}: pads on a polynomial, two committees, two honest dealers leak", two_runs(N, True), True)
        ok &= line(f"M4 N={N}: pairwise pads, the same runs leak", two_runs(N, False), False)
        ok &= line(f"M4 N={N}: pairwise, one dealer uses its pads for two committees leak", two_runs(N, False, True), True)
        ok &= line(f"M4 N={N}: pairwise, one dealer, one committee, two bases leak", two_runs(N, False, True, True), False)
        ok &= line(f"M4 N={N}: polynomial, an honest party swapped at the same point leak", two_runs(N, True, swap_honest=True), False)
    return ok
def chain(rng, N, D, rule_shift=0):
    """D runs in a chain, one or two outputs each, random exposures and open pairs"""
    f, T = size(N); w = W(); R = list(range(1, N + 1)); F = [first(w, R, T)]
    exp = [set(rng.sample(R, rng.randint(max(0, T - 3), T - 1))) for _ in range(D + 1)]
    w.show(*[F[0][j] for j in exp[0]]); info = []
    for e in range(D):
        q = rng.random() * 0.6; deals = []; nxt = []
        for src, Fs in enumerate(F):
            hs = {}; dl = {}
            for j in rng.sample(R, rng.randint(T, N)):
                pads = {k: w.var() for k in R}; hs[j] = deal(w, Fs[j], pads, T, base=rng.sample(R, T - 1))
                O = {k for k in R if rng.random() < q}
                w.show(*[pads[k] for k in R if k in O or k in exp[e + 1] or j in exp[e]]); dl[j] = O
            outs = 2 if (len(hs) > T and len(F) == 1 and rng.random() < .4) else 1; first_out = len(nxt)
            for _ in range(outs): nxt.append(combine(hs, rng.sample(list(hs), T)))
            deals.append((dl, range(first_out, len(nxt))))
        info.append(deals); F = nxt
    lost = [set(exp[D]) for _ in F]
    for e in reversed(range(D)):
        new = []
        for dl, outs in info[e]:
            Y = set().union(*[lost[o] for o in outs])
            new.append(set(exp[e]) | {j for j, O in dl.items() if len(O | Y) >= T + rule_shift})
        lost = new
    return w.knows(SEC), len(lost[0]) >= T
def m4(rng):
    ok = True
    for N, D in ((4, 2), (4, 3), (7, 2), (7, 3)):
        r = [chain(rng, N, D) for _ in range(400)]
        ok &= line(f"M5 N={N}, {D} runs: rule says hidden but leaks (of 400; {sum(not b for a,b in r)} meet the rule, {sum(a for a,b in r)} leak, {sum(b and not a for a,b in r)} hidden though the rule fails)", sum(a and not b for a, b in r), 0)
    r = [chain(rng, 7, 2, 1) for _ in range(400)]
    ok &= line(f"M5 control: rule one too lax misses leaks ({sum(a and not b for a,b in r)})", sum(a and not b for a, b in r) > 0, True)
    return ok
def keep_share(N, same):
    f, T = size(N); w = W(); R = list(range(1, N + 1)); F = first(w, R, T); k = N
    C = R[:T - 1]; C2 = C if same else R[1:T]
    b = {0: SEC, k: F[k]}; b.update({x: w.var() for x in R[:T - 2]}); F2 = {x: interp(b, x) for x in R}
    w.show(*[F[j] for j in C], *[F2[j] for j in C2]); return w.knows(SEC)
def link_sketch(N, d):                     # pad of a late candidate, shared at degree d among the T that heard it
    f, T = size(N); w = W(); R = list(range(1, N + 1)); b = {x: w.var() for x in range(0, d + 1)}
    Z = R[:N - 2 * f]; w.show(*[interp(b, j) for j in Z]); return w.knows(b[0])
def joint_stock(N, sets, old=None):        # one polynomial from a stock summed over a chosen set of old dealers
    f, T = size(N); w = W(); R = list(range(1, N + 1)); C2 = R[:T - 1]
    F = {x: SEC for x in R} if old is None else first(w, R, T)      # F is the constant s, or the old polynomial, read at the points old
    w.show(*[F[j] for j in old or ()])
    g = {}
    for d in (1, 2): b = {0: {}}; b.update({x: w.var() for x in R[:T - 1]}); g[d] = {x: interp(b, x) for x in R}
    for Dn in sets: w.show(*[add((1, F[k]), *[(1, g[d][k]) for d in Dn]) for k in C2])
    return w.knows(SEC)
def relay(N, poly, fork, fewer=0, before=0, twice=False):
    """Channels inside K1 are built by K0.  Late place l of K1 gets keys from candidates of K2 through T relays."""
    f, T = size(N); w = W(); R = list(range(1, N + 1)); F1 = first(w, R, T)
    C0 = R[before:T - 1]; i1, i2 = R[T - 1], R[T]; S = R[:T]
    late = R[T:]; C1 = R[:T - f - fewer]; C2 = R[:T - 1]; J = R[:T]     # N-2f corrupt in K1, T-1 in K0 and K2
    w.show(*[F1[j] for j in C1]); Q = {}
    for l in late:
        for r in J:
            if poly:
                b = {x: w.var() for x in range(0, T)}; piece = {i: interp(b, i) for i in R}; seed = b[0]
                Q[l, r] = lambda seed=seed: w.hashed(seed); mine = [seed]
            else:
                piece = {i: w.var() for i in R}; mine = [piece[i] for i in S]
                Q[l, r] = lambda pc=piece: add(*[(1, w.hashed(pc[i])) for i in S])
            w.show(*[piece[i] for i in C0])
            if r in C1: w.show(*mine)
            elif fork: w.show(piece[i1 if twice else i2])   # the second branch puts a cheater in this slot; with twice, i1 forwards to both branches
    for l in R:
        pads = {}
        for k in R:
            if l in late:
                ks = [w.var() for r in J]; w.show(*[add((1, x), (-1, Q[l, r]())) for x, r in zip(ks, J)])
                w.show(*[x for x, r in zip(ks, J) if r in C1 or k in C2]); pads[k] = w.hashed(add(*[(1, x) for x in ks]))
            else: pads[k] = w.var()
            if l in C1 or k in C2: w.show(pads[k])
        deal(w, F1[l], pads, T)
    return w.knows(SEC)
def m6():
    ok = True
    for N in (4, 7, 10):
        f, T = size(N); three = [(1,), (2,), (1, 2)]
        ok &= line(f"M6 N={N}: a late party keeps its share, other corrupt set, leak", keep_share(N, False), True)
        ok &= line(f"M6 control N={N}: same corrupt set, leak", keep_share(N, True), False)
        ok &= line(f"M7 N={N}: link pad at degree N-2f-1 read by N-2f", link_sketch(N, N - 2 * f - 1), True)
        ok &= line(f"M7 N={N}: at degree N-2f read (so not usable by them either)", link_sketch(N, N - 2 * f), False)
        ok &= line(f"M8 N={N}: jointly dealt zero sharings, three dealer sets leak", joint_stock(N, three), True)
        ok &= line(f"M8 control N={N}: one dealer set leak", joint_stock(N, [(1, 2)]), False)
        ok &= line(f"M8 N={N}: on the old polynomial, old and new corrupt places on T points leak", joint_stock(N, three, range(2, T + 1)), True)
        ok &= line(f"M8 control N={N}: the same on T-1 points leak", joint_stock(N, three, range(1, T)), False)
        ok &= line(f"M8 control N={N}: the same on T points with one dealer set leak", joint_stock(N, [(1, 2)], range(2, T + 1)), False)
        ok &= line(f"M9 N={N}: relay seeds on a polynomial, fork, N-2f corrupt leak", relay(N, True, True), True)
        ok &= line(f"M9 control N={N}: the same with no fork leak", relay(N, True, False), False)
        ok &= line(f"M9 control N={N}: the same fork with N-2f-1 corrupt leak", relay(N, True, True, 1), False)
        ok &= line(f"M9 control N={N}: the same fork with T-2 corrupt in the committee before leak", relay(N, True, True, before=1), False)
        ok &= line(f"M9 N={N}: relay pieces pairwise, fork, leak", relay(N, False, True), False)
        ok &= line(f"M9 control N={N}: the same where a counted honest dealer forwards a slot to both branches leak", relay(N, False, True, twice=True), True)
    return ok
def table():
    print("Theorem 2: least state in shares, (f^D - 1)/(f - 1)")
    for N in (25, 37, 100):
        f, T = size(N); print(N, [(f ** D - 1) // (f - 1) for D in (1, 2, 3, 5, 10)])
if __name__ == "__main__":
    rng = random.Random(1); ok = all([m1(), m2(rng), m5(), m3(), m4(rng), m6()]); table()
    print("all as expected" if ok else "MISMATCH"); sys.exit(0 if ok else 1)
