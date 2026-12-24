"""A model of Nunatak on cores (proofs/nunatak-cores.md, section 5) at full size, with 13 summands, under a stock verifier.

Run:  python3 nunatak_cores_toy.py        (numpy, scipy and cryptography, about six minutes)

The adders are exact sums of indices, pads are uniform terms with the right sum, and no tag or check is played. Each signature goes
to the ML-DSA-65 verifier of the package cryptography. The first three rows sign with three blocks and reuse nonces and blocks.
The other rows are near forms 1 to 4 of the text. Each drops one rule at the honest signer, and the same move also runs under all rules.
There party 0 is honest. The adversary is the coordinator with 12 parties, and it knows their dithers and masks and 12 of the 13 summands at each place.
It reads what opens, names J and gives the replies. The key and the values of party 0 serve only to form what opens, and in the lines that are marked as the judge.
"""
import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from _fips204 import *
f, NSIG = 12, 300
T, G, R, R2, BY, BW = f + 1, 2 * G2, 11, 9, 19, 17; CELL = (Q - 1) >> R; rng = np.random.default_rng(7)
mul = lambda c, v: centre(intt(ntt(c) * ntt(v) % Q)); inv = lambda k: pow(k, -1, Q)
enc = lambda x: np.minimum(x + x // 1023, (1 << 23) - 1)                        # larger preimage under F - floor(F / 1024)
def core(rows, k, b, worst=None):
    """f + 1 uniform residues, each lifted to the multiple of k; returns the residue and the summed index."""
    xi = rng.integers(0, Q, (T, rows, 256)); F = enc(xi)
    if worst is not None:                                                        # f owners sit at one end of their cells
        F[1:] = (F[1:] >> (23 - b) << (23 - b)) + worst * ((1 << (23 - b)) - 1); xi[1:] = F[1:] - (F[1:] >> 10)   # they keep these bits
    idx = (((-xi) % k) << b) + (F >> (23 - b))                                   # xi1 and I1 sum what the f cheaters own, with the public offset
    return dict(xi=xi.sum(0) % Q, I=idx.sum(0) + f // 2, lift=(Q * ((-xi) % k) + xi).sum(0), xi1=xi[1:].sum(0) % Q, I1=idx[1:].sum(0) + f // 2)
def ends(b, extra): kap = 1 << (23 - b); return (f - f // 2) * kap + 2 * T, (f // 2) * kap + T + extra      # (Lo, Up)
LO, UP = ends(BY, 0); LO2, UP2 = ends(BW, 16)
def nonce(worst=None):
    n = core(L, 8, BY, worst); n["u"] = rng.integers(0, 8, (T, L, 256)); n["g"] = ((n["I"] >> BY) + n["u"].sum(0)) % 8; return n
top = lambda c, J, u2: ((((c["I"] >> (BW - R2 + 4)) + (J >> (R - R2))) >> (R2 - 4)) + u2.sum(0)) % 16      # a core keeps its top nine places
def attempt(A, n, c, dither=None, mask=True, off=0):
    m, m2 = rng.integers(-4, 5, (T, L, 256)), rng.integers(-4, 5, (T, K, 256)); m[0] *= mask
    u2 = rng.integers(0, 16, (T, K, 256)) if dither is None else dither
    y = ((n["xi"] + n["g"] - n["u"].sum(0)) * inv(8) - G - m.sum(0)) % Q
    w = (intt(mat(A, ntt(y))) + m2.sum(0)) % Q
    tot = (w + (u2.sum(0) - c["xi"]) * inv(16)) % Q
    d = rng.integers(0, Q, (T, K, 256)); d[0] = (tot - d[1:].sum(0)) % Q
    if (d == Q - 1).any(): return None                                           # void
    J = (((d // CELL).sum(0) + (1 << (R - 5)) + T // 2 + 2 >> (R - R2) << (R - R2)) + off) % (1 << R); Dt = J * CELL      # a multiple of 4, unless off
    w1 = top(c, J, u2)
    return dict(y=y, w=w, m=m, u2=u2, Dt=Dt, J=J, x=(c["xi"] + 16 * Dt) % Q, w1=w1, N2=(c["lift"] + 16 * Dt + Q * (u2.sum(0) - w1) + 8 * Q) % (16 * Q) - 8 * Q, e=centre(tot + G2 - Dt))
def keygen():
    rho = rng.bytes(32); A = expand_a(rho); s1, s2 = rng.integers(-4, 5, (L, 256)), rng.integers(-4, 5, (K, 256))
    t = (intt(mat(A, ntt(s1))) + s2) % Q; t1, t0 = power2round(t); return A, s1, s2, t, t1, t0, pk_encode(rho, t1)
def sign_many(nsig, blocks=3, erode=True, worst=None, off=0):
    A, s1, s2, t, t1, t0, pk = keygen(); ver = MLDSA65PublicKey.from_public_bytes(pk); st = dict(att=0, non=0, blk=0, rel=0, ok=0, false=0, hints=0, void=0)
    lo2, up2 = (LO2 + 16 * BETA, UP2 + 16 * BETA) if erode else (LO2, UP2); rows = K // blocks
    n, c = nonce(worst), core(K, 16, BW, worst); st["non"] += 1
    for i in range(nsig):
        msg = b"m%d" % i; mu = message_rep(pk, msg)
        while True:
            a = attempt(A, n, c, off=off)
            if a is None: st["void"] += 1; st["blk"] += blocks; c = core(K, 16, BW, worst); continue      # a void attempt drops its blocks
            st["att"] += 1; ct = challenge(mu, a["w1"]); ch = sample_in_ball(ct); cs2 = mul(ch, s2); p2 = (a["x"] - 16 * cs2) % Q; good = True; new = core(K, 16, BW, worst)
            for b in range(blocks):
                sl = slice(b * rows, (b + 1) * rows); st["blk"] += 1
                for k in c: c[k][sl] = new[k][sl]                                # an opened block is spent and replaced
                if not ((p2[sl] >= lo2) & (p2[sl] < Q - up2)).all(): good = False; break
            if not good: continue
            ct0 = mul(ch, t0); v = (p2 + a["w1"] - 8 * G) // 16
            if ((v + ct0 > G2) | (v + ct0 <= -G2)).sum() > OMEGA: continue        # early count of hints, to spare the nonce
            psi = (n["xi"] + 8 * mul(ch, s1)) % Q; old = n; n = nonce(worst); st["non"] += 1
            if not ((psi >= LO + 8 * BETA) & (psi < Q - UP - 8 * BETA)).all(): continue
            st["rel"] += 1; st["false"] += int((a["N2"] != p2 + 16 * cs2).any())      # the judge
            num = psi + old["g"] - old["u"].sum(0); assert (num % 8 == 0).all()
            z = num // 8 - G - a["m"].sum(0); assert ((z - a["y"] - mul(ch, s1)) % Q == 0).all()
            wv = (intt(mat(A, ntt(z))) - mul(ch, t1 << D)) % Q; h = (high_bits(wv) != a["w1"]).astype(int)
            if off: st["ok"] += 1; break      # this row counts releases
            if np.abs(z).max() >= G1 - BETA or h.sum() > OMEGA: continue
            ver.verify(sig_encode(ct, z, h), msg); st["ok"] += 1; st["hints"] += h.sum(); break
    return st
if __name__ == "__main__":
    import sys
    import scipy.sparse as sp
    from scipy.optimize import linprog
    bad = []
    def check(text, good): print("ok  " if good else "FAIL", text, flush=True); bad.extend([] if good else [text])
    def row(name, nsig, **kw):
        s = sign_many(nsig, **kw); k = s["ok"]
        print(f"{name}: {k} {'released' if 'off' in kw else 'verified'}; attempts {s['att']/k:.2f}, nonces {(s['non']-1)/k:.2f}, cores {s['blk']/3/k:.2f}, releases {s['rel']/k:.3f}, {'' if 'off' in kw else 'hints %.1f, ' % (s['hints'] / k)}void {s['void']}, false lifts {s['false']}", flush=True)
        return s["false"]
    honest = [row("three blocks", NSIG), row("cheaters at the low ends of their cells", NSIG // 4, worst=0), row("at the high ends", NSIG // 4, worst=1)]
    print("4. No margin on (T1), or a J off the grid. False lifts count releases with a false lift at some place")
    a, b, c = row("no margin on the low part, cheaters at the low ends", NSIG, erode=False, worst=0), row("a cell number off the grid", NSIG // 4, off=1), row("control, the margin stays, cheaters at the low ends", NSIG, worst=0)
    d = row("control, a cell number shifted by one step of the grid", NSIG // 4, off=4)
    check("false lifts are released in both near forms, and none under all rules", a > 0 and b > 0 and c == d == 0 == sum(honest))
    A, s1, s2, t, t1, t0, pk = keygen(); mu = message_rep(pk, b"x"); lo2, up2, lo, up = LO2 + 16 * BETA, Q - UP2 - 16 * BETA, LO + 8 * BETA, Q - UP - 8 * BETA
    def view(n, c, **kw):
        a = attempt(A, n, c, **kw)                                               # a void attempt ends the play on this core
        return (a, sample_in_ball(challenge(mu, a["w1"]))) if a else (None, None)

    print("1. A block that opened serves again")
    def again(spend, lie):
        """Two attempts on one core. The coordinator names all three blocks twice. It gives the polynomials of s2 that it finds."""
        c, spent, seen = core(K, 16, BW), set(), []
        for _ in range(2):
            new = core(K, 16, BW)
            for b in spent:                                                      # the signer refuses a spent block, so a new one takes its place
                for k in c: c[k][2 * b:2 * b + 2] = new[k][2 * b:2 * b + 2]
            spent = set(); a, ch = view(nonce(), c)
            if a is None: return again(spend, lie)
            p2 = (a["x"] - 16 * mul(ch, s2)) % Q; got = {}
            for b in range(3):
                if spend: spent.add(b)
                got[b] = (p2 - 16 * a["Dt"])[2 * b:2 * b + 2] % Q; reply = np.full((2, 256), Q // 2) if lie else p2[2 * b:2 * b + 2]
                if not ((reply >= lo2) & (reply < up2)).all(): break
            seen.append((got, ch))                                               # the coordinator closes the attempt
        (g1, c1), (g2, c2) = seen; den = np.array([pow(int(v), -1, Q) for v in ntt(c2 - c1)]); right = 0
        for b in g1.keys() & g2.keys(): right += int((centre(intt(ntt((g1[b] - g2[b]) * inv(16) % Q) * den % Q)) == s2[2 * b:2 * b + 2]).all(1).sum())      # the judge
        return right
    for spend in (False, True):
        true, false = [again(spend, False) for _ in range(5)], [again(spend, True) for _ in range(5)]
        check(f"{'control, an opened block is spent' if spend else 'no mark of spent'}: polynomials of s2, of 6, from one pair of attempts: {true} on true replies, {false} on replies that pass (T1)",
              true == false == [0] * 5 if spend else min(true) >= 2 and false == [6] * 5)

    print("2. The old dither on a carried block")
    def dither(old):
        u = rng.integers(0, 16, (T, K, 256))
        if old is not None: u[0] = old
        return u
    for fresh in (False, True):
        hit = moved = still = tot = 0
        for _ in range(60):
            c, n, u = core(K, 16, BW), nonce(), dither(None); v = dither(None if fresh else u[0]); (a, _), (b, _) = view(n, c, dither=u), view(n, c, dither=v)
            if a is None or b is None: continue
            seen = (a["w1"] - b["w1"] - (a["J"] >> (R - 4)) + (b["J"] >> (R - 4)) - u[1:].sum(0) + v[1:].sum(0)) % 16
            car = lambda z: ((c["I"] % (1 << BW)) + ((z["J"] % (1 << (R - 4))) << (BW - R + 4))) >> BW      # the judge
            d = (car(a) - car(b)) % 16; hit += (seen == d)[d != 0].sum(); moved += (d != 0).sum(); still += (seen == d)[d == 0].sum(); tot += d.size
        check(f"{'control, fresh dither' if fresh else 'old dither'}: two values of w1 give the difference of the carries at {hit / moved:.3f} of the places where it is not 0, and at {still / (tot - moved):.3f} of the others",
              max(hit / moved, still / (tot - moved)) < 0.07 if fresh else hit == moved and still == tot - moved)
    gamma = lambda B: B - (B >> 10)
    def edges(count, fresh):
        """Six attempts on each core. Five carries under named J give its middle digits, so an interval for the summand of party 0. In the sixth attempt all blocks open, on replies that pass (T1).
        Once J is named, w1 reads no entry, so entries and voids are left out. It gives bounds (row, end) for each polynomial: row times s2 is at most end."""
        rows, ends_ = [[] for _ in range(K)], [[] for _ in range(K)]
        for _ in range(count):
            c, u = core(K, 16, BW), dither(None); base = (top(c, np.zeros((K, 256), int), u) - u[1:].sum(0)) % 16; mid = np.zeros((K, 256), int)
            for bit in (16, 8, 4, 2, 1):
                J = (32 - mid - bit) << (R - R2); v = dither(None if fresh else u[0]); w1 = top(c, J, v)
                mid += bit * ((w1 - v[1:].sum(0) - base) % 16 == 1)
            ch = sample_in_ball(challenge(mu, w1)); p2 = (c["xi"] + 16 * CELL * J - 16 * mul(ch, s2)) % Q      # the blocks open
            y, cell = p2 - 16 * CELL * J - c["xi1"], ((mid << 12) - c["I1"]) % (1 << BW)
            first, last = gamma(cell << 6), gamma((cell + 4095) % (1 << BW) << 6 | 63)
            for sign, gap in ((-1, centre(y - first)), (1, centre(last - y))):     # first <= y + 16 c s2 <= last
                for k, i in np.argwhere(np.abs(gap) < 16 * 45):
                    rows[k].append(sign * np.r_[ch[i::-1], -ch[:i:-1]]); ends_[k].append(gap[k, i] // 16)
        return [(np.array(r, dtype=np.int8), np.array(e)) for r, e in zip(rows, ends_)]
    def solve(rows, ends_):
        r = linprog(np.r_[np.zeros(256), -1], A_ub=sp.hstack([sp.csr_matrix(rows), np.ones((len(rows), 1))]).tocsr(), b_ub=ends_ + .5, bounds=[(-4, 4)] * 256 + [(None, None)], method="highs-ipm")
        return np.rint(r.x[:256])
    for fresh, cores in ((False, 12000), (True, 3000)):
        got = edges(cores, fresh); count = sum(len(r) for r, _ in got); broken = sum(int((r @ s2[k] > e).sum()) for k, (r, e) in enumerate(got))      # the judge
        if fresh: check(f"control, fresh dither: {cores} cores give {count} bounds, and the key breaks {broken}", 3 * broken > count)
        else:
            right = [int((solve(r, e) == s2[k]).sum()) for k, (r, e) in enumerate(got)]; r, e = got[0]; few = int((solve(r[:len(r) // 4], e[:len(r) // 4]) == s2[0]).sum())      # the judge
            check(f"old dither, J named by the coordinator: {cores} cores ({6 * cores} attempts) give {count} bounds on c s2, and the key breaks {broken}; a linear program finds {right} of the 256 entries of each polynomial, and {few} of the first from a quarter of its bounds", broken == 0 and min(right) == 256)

    print("3. No mask m at the honest signer. The coordinator gives replies that pass step 2, so each attempt opens its blocks and its nonce")
    for mask in (False, True):
        right, near, cases, draws = [0, 0], [0, 0], [0, 0], 0
        while cases[1] < 30:
            n, c = nonce(), core(K, 16, BW); a, ch = view(n, c, mask=mask)
            if a is None: continue
            cs1 = mul(ch, s1); psi, p2 = (n["xi"] + 8 * cs1) % Q, (a["x"] - 16 * mul(ch, s2)) % Q; edge = np.argwhere((psi < lo) | (psi >= up))
            if not 1 <= len(edge) <= 3: continue
            v = (Q // 2 + a["w1"] - 8 * G) // 16 + mul(ch, t0); assert lo2 <= Q // 2 < up2 and ((v > G2) | (v <= -G2)).sum() <= OMEGA      # the reply (q - 1)/2 passes step 2
            rest, best = n["u"][1:].sum(0), None; draws += 1
            for pick in range(2 ** len(edge)):                                    # a place at the low end may have wrapped from above, and one at the high end from below
                k = np.zeros((L, 256), int)
                for e, (i, j) in enumerate(edge): k[i, j] = (pick >> e & 1) * (1 if psi[i, j] < lo else -1)
                ps = psi + k * Q; zz = (ps + n["g"] - rest) // 8 - G - a["m"][1:].sum(0)
                res = np.abs(centre((intt(mat(A, ntt(zz))) - mul(ch, t) + G2) * 16 - p2)).mean()
                if best is None or res < best[0]: best = (res, k)
            N = (n["lift"] + Q * (n["u"].sum(0) - n["g"]) + 4 * Q) % (8 * Q) - 4 * Q; wrap = (N + 8 * cs1 - psi) // Q      # the judge
            for i, j in edge:
                w = int(wrap[i, j] != 0); cases[w] += 1; right[w] += int(best[1][i, j] == wrap[i, j]); near[w] += int((abs(centre(psi[i, j])) < 200) == w)
        check(f"{'control, with its mask' if mask else 'no mask'}: in {draws} responses with one to three places that fail (T2), the move reads the side right at {right[1]} of {cases[1]} places that wrapped and at {right[0]} of {cases[0]} that did not; "
              f"a guess from psi alone (within 200 of the cut) at {near[1]} and {near[0]}", right[0] < 0.6 * cases[0] and near[0] < cases[0] if mask else right == cases and near[0] < cases[0])
    sys.exit(bool(bad))
