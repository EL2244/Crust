#!/usr/bin/env python3
"""Rank check of Varve's session (specs/varve.md, with short pads).

Given the coin and the weights of the dealings, each item of the adversary's view is a linear form in
independent uniform variables: pads, masks, streams and blinding values. A value is uniform given the
view exactly if it adds full rank. The first part runs all sets C (exposed, f parties) and S (read or
voted, T - 1 parties). The second part holds the controls and the attacks of Table 3 in proofs/adaptive-seed.md.
An attack stands here as the items that it adds to the view. The moves that yield these items run against the
crates in code/experiments/attacks-varve-freshet (tests/adaptive_session.rs, adaptive_stall.rs, rules_echo.rs).
Dealings are honest, coin and weights are one draw, and the view holds nothing of the phase that makes keys.
The three ranks say what is free in P(0) as a whole, in its head alone and in its tail alone. It takes about two minutes.

Run: python3 adaptive-seed-view.py
"""
import itertools, random
import numpy as np
p = 3329
def inv(a): return pow(a % p, p - 2, p)
def lag(pts, i, y):
    n = d = 1
    for k in pts:
        if k != i: n = n * (y - k) % p; d = d * (i - k) % p
    return n * inv(d) % p
def echelon(M):
    M = M.copy() % p; r = 0; piv = []
    for c in range(M.shape[1]):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        k = nz[0] + r
        if k != r: M[[r, k]] = M[[k, r]]
        M[r] = M[r] * inv(int(M[r, c])) % p
        rows = np.nonzero(M[:, c])[0]; rows = rows[rows != r]
        M[rows] = (M[rows] - np.outer(M[rows, c], M[r])) % p
        piv.append(c); r += 1
        if r == M.shape[0]: break
    return M[:r], piv
class Session:
    def __init__(s, N, members, D, w=2, tail=2, k=2, seed=1):
        rnd = random.Random(seed); s.N = N; s.f = f = (N - 1) // 3; s.T = N - f
        s.w = w; s.m = m = w + tail; L = w + m - 1; U = m + w + L; s.members = members; s.D = D
        s.M = [j for j in range(1, N + 1) if j not in D]; s.B = sorted(D)[:s.T]; n = 0
        def new(c):
            nonlocal n; a = list(range(n, n + c)); n += c; return a
        const = {i: new(U + k) for i in range(1, N + 1)}          # x, r, coin part, blind constants
        stream = {(i, j): new(U + k) for i in members for j in members if i != j}
        hp = {(j, h): new(m + w) for j in s.M for h in members}    # pad and mask under a helper's capsule
        s.n = n
        def e(ix):
            A = np.zeros((len(ix), n), dtype=np.int64); A[np.arange(len(ix)), ix] = 1; return A
        s.const = {i: e(v) for i, v in const.items()}; s.stream = {q: e(v) for q, v in stream.items()}; s.hp = {q: e(v) for q, v in hp.items()}
        s.J = {}
        for i in members:
            o = sorted(members); t = o.index(i); s.J[i] = [o[(t + a) % len(o)] for a in range(1, f + 1)]
        def F(i, y):
            pts = [0] + s.J[i]; A = lag(pts, 0, y) * s.const[i]
            for j in s.J[i]: A = A + lag(pts, j, y) * s.stream[(i, j)]
            return A % p
        s.F = F
        def hank(rows, g, x): return np.array([sum(g[a + b] * x[b] for b in range(len(x))) % p for a in range(rows)])
        s.hank = hank; s.coin = [rnd.randrange(p) for _ in range(L)]; s.coin2 = [rnd.randrange(p) for _ in range(L)]
        X = lambda i, y: F(i, y)[:m]; R = lambda i, y: F(i, y)[m:m + w]; s.X = X; s.R = R
        Phi = lambda j, y: sum(lag(s.B, i, j) * X(i, y) for i in s.B) % p
        Psi = lambda j, y: sum(lag(s.B, i, j) * R(i, y) for i in s.B) % p
        s.Phi = Phi; pub = []
        for i in members:
            g = [rnd.randrange(p) for _ in range(k + U - 1)]
            for j in members:
                if j != i and j not in s.J[i]: pub.append(F(i, j) - s.stream[(i, j)])            # parts
            for y in range(f + 1): pub.append(F(i, y)[U:] + hank(k, g, F(i, y)[:U]))             # response Z
        for y in range(f + 1):
            pub.append(sum(F(i, y)[m + w:U] for i in D))                                          # coin
            for j in D:
                pub.append(R(j, y) + hank(w, s.coin, X(j, y)))                                    # check values
                if j not in s.B: pub.append(Phi(j, y) - X(j, y))                                  # offsets
            for j in s.M: pub.append(Psi(j, y) + hank(w, s.coin, Phi(j, y)))                      # Gamma_j
        for j in s.M:
            for h in members: pub.append(Phi(j, h) - s.hp[(j, h)][:m]); pub.append(Psi(j, h) - s.hp[(j, h)][m:])  # files
        s.pub = pub; s.P0 = Phi(0, 0)
    def history(s, h):   # all that h drew or received in the session
        v = [s.const[h]]
        for (i, j), A in s.stream.items():
            if i == h or j == h: v.append(A)
        v += [A for (j, hh), A in s.hp.items() if hh == h]
        return v + s.disk(h)
    def disk(s, j):      # the lasting secret: own pads, and the capsules sent to j
        return [s.const[j][:s.m + s.w]] + [A for (jj, h), A in s.hp.items() if jj == j]
    def vote(s, j, helpers=None):
        if j in s.D: return [s.const[j][:s.m + s.w]]
        return [s.hp[(j, h)] for h in (helpers or sorted(s.members)[:s.f + 1])]
    def tailpt(s, h): return [s.Phi(0, h)[s.w:]]
    def free(s, extra):
        if not hasattr(s, "E"):                     # reduce once by the public part, and keep the free columns
            s.E, s.piv = echelon(np.vstack(s.pub)); s.keep = [c for c in range(s.n) if c not in set(s.piv)]
        red = lambda A: ((A[:, s.keep] - A[:, s.piv] @ s.E[:, s.keep]) % p)
        E, piv = echelon(red(np.vstack(extra) % p)); T = red(s.P0 % p)
        T = (T - T[:, piv] @ E) % p
        rk = lambda A: len(echelon(A)[1]) if len(A) else 0
        return rk(T), rk(T[:s.w]), rk(T[s.w:])
def shapes(N):
    f = (N - 1) // 3; al = list(range(1, N + 1)); out = [(al, al)]
    out.append((al, al[1:]))                                   # an honest dealer that is not counted
    out.append((al[:N - f], al[:N - f]))                       # f parties never join
    if f >= 2: out.append((al[:-1], al[1:-1]))                 # one of each
    return out
def main():
    ok = True
    for N in [4, 5, 7]:
        f = (N - 1) // 3; T = N - f; al = range(1, N + 1)
        for members, D in shapes(N):
            s = Session(N, members, D); full = (s.m, s.w, s.m - s.w); runs = bad = 0
            for C in itertools.combinations(al, f):
                rest = [j for j in al if j not in C]
                for S in itertools.combinations(rest, T - 1 - f):
                    for mode in ("disk", "vote"):
                        ex = sum((s.history(h) if h in members else s.disk(h) for h in C), [])
                        ex += sum((s.disk(j) if mode == "disk" else s.vote(j) for j in S), [])
                        runs += 1; bad += s.free(ex) != full
            print(f"N={N} members={members} D={D}: {runs} patterns with |C|=f, |S|=T-1, leaks in {bad}"); ok &= bad == 0
    print("claim holds in all patterns" if ok else "CLAIM FAILS")
    print("controls and attacks (free ranks of P(0), seed part, tail; full is (4, 2, 2))")
    for N in [4, 7]:
        f = (N - 1) // 3; T = N - f; al = list(range(1, N + 1)); s = Session(N, al, al)
        C = al[:f]; G = al[f:2 * f]; Hn = al[2 * f:]; j = Hn[0]
        hc = sum((s.history(h) for h in C), [])
        print(f"N={N} f histories only              ", s.free(hc))
        print(f"N={N} f+1 histories                 ", s.free(hc + s.history(j)))
        print(f"N={N} T disks                       ", s.free(sum((s.disk(h) for h in al[:T]), [])))
        print(f"N={N} T-1 disks                     ", s.free(sum((s.disk(h) for h in al[:T - 1]), [])))
        print(f"N={N} f histories, one later disk   ", s.free(hc + s.disk(j)))
        print(f"N={N}   + its late complaints to f stalled dealers", s.free(hc + s.disk(j) + [s.stream[(i, j)] for i in G]))
        s0 = Session(N, al, al, tail=0); h0 = sum((s0.history(h) for h in C), [])
        two = lambda s, c=None: [s.R(i, h) + s.hank(s.w, c or s.coin2, s.X(i, h)) for i in al for h in G]
        s5 = Session(N, al, al, tail=5); h5 = sum((s5.history(h) for h in C), []) + s5.disk(j)
        moved = lambda k: [(x + (a == k)) % p for a, x in enumerate(s5.coin)]
        print(f"N={N}   + a second coin at f stalled members (row with no tail; full is 2)", s0.free(h0 + s0.disk(j))[1], "->", s0.free(h0 + s0.disk(j) + two(s0))[1])
        print(f"N={N}   + the same on a row with a tail of 5 (full is (7, 2, 5)): a uniform coin", s5.free(h5 + two(s5)), "; one place moved, to read the head", s5.free(h5 + two(s5, moved(s5.w - 1))), "or two values of the tail", s5.free(h5 + two(s5, moved(s5.m - 1))))
        print(f"N={N} f histories, tail points of all others", s.free(hc + sum((s.tailpt(h) for h in al), [])))
        print(f"N={N} split join list: f histories, all answers to one honest party", s.free(hc + [s.stream[(i, j)] for i in al if i != j]))
        again = lambda P, s=s0, c=None: [s.R(i, 0) + s.hank(s.w, c or s.coin2, s.X(i, 0)) for i in P]
        votes = sum((s0.vote(i) for i in al[f:T - 1]), [])
        print(f"N={N} rejoin (row with no tail): T-1 points", s0.free(h0 + votes)[1], "-> one more party deals again", s0.free(h0 + votes + again([al[-1]]))[1], "; nobody read, all deal again", s0.free(again(al))[1])
        third = random.Random(2).choices(range(p), k=len(s5.coin))
        print(f"N={N} rejoin (row with a tail of 5): nobody read, all deal again", s5.free(again(al, s5)), "; and once more", s5.free(again(al, s5) + again(al, s5, third)))
main()
