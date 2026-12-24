"""Lines, slots and tables of proofs/yedoma.md (sections 3 and 7) on integers: what the circuits of _exact_gates.py give, with no bits.

The steps follow the text digit by digit, so they also show what a code beyond the bounds on Q+ would give.
"""
import itertools
import math
from functools import lru_cache
from types import SimpleNamespace as Box

import numpy as np

import _exact_gates as X
from _exact_coarse import NAMED, matrix
from _exact_coarse_values import inverse, rank
from _fips204 import BETA, G1, G2, Q, centre

p, G = 1021, 2 * G2
MOD = {23: Q, 10: p}
def times(c, s, m=Q):
    ext = np.concatenate([-s, s], -1)
    return sum(c[i] * ext[..., 256 - i:512 - i] for i in np.nonzero(c)[0]) % m
def hints(u, e, w1): return np.where(e > 0, u < e, (e < 0) & (u >= G + e + (w1 == 0)))


@lru_cache(None)
def form(code):
    """code is ("leaders", f), ("table", M, f), ("chain", name) or ("weights", w, ...). Formed from it: E, the seat of each column (-1 for the set of leaders), the columns that absorb, off and the largest value."""
    if code[0] in ("leaders", "table"):
        m = X.leaders(code[1]) if code[0] == "leaders" else X.CODES[code[1:]]; E = np.array(X.columns(m)).T
        L = {n: X.lines(X.Circuit(1), m, X.fresh(m, n), 2**n - 1) for n in MOD}; off, hi = {n: np.array([o for *_, o in L[n]]) for n in MOD}, {n: max(h for _, h, _ in L[n]) for n in MOD}
        seat = [*range(code[1]), -1] if code[0] == "leaders" else [c % m["dealers"] for c in range(E.shape[1])]
    else:
        m, E = None, np.array(matrix(NAMED[code[1]]) if code[0] == "chain" else [code[1:]]); assert E.min() >= 0
        off, hi = {n: np.zeros(len(E), np.int64) for n in MOD}, {n: int(E.sum(1).max()) * (2**n - 1) for n in MOD}
        seat = [c % NAMED[code[1]]["M"] if code[0] == "chain" else c for c in range(E.shape[1])]
    S = []
    for c in sorted(range(E.shape[1]), key=lambda c: (seat[c] >= 0, abs(E[:, c]).sum())):
        if len(S) < len(E) and all(rank(E[:, S + [c]], m_) > len(S) for m_ in MOD.values()): S.append(c)
    return Box(E=E, k=len(E), seat=seat, seats=max(seat) + 1, lead=code[0] == "leaders", S=S, inv={n: inverse(E[:, S], MOD[n]) for n in MOD}, off=off, hi=hi, mat=m)
def top(code, n, more=0): return form(code).hi[n] + more >> n      # Q+
@lru_cache(None)
def hides(code, f, n):
    F = form(code)
    return code[1] == f if F.lead else all(rank(F.E[:, [c for c in range(len(F.seat)) if F.seat[c] not in U]], MOD[n]) == F.k for U in itertools.combinations(range(F.seats), f))


def residue(F, n, xi): return (F.E @ xi).T.ravel() % MOD[n]
def numbers(F, n, xi, D):
    """The numbers that honest dealers enter: xi, and on the columns S what makes each line D more."""
    V = xi.copy(); V[F.S] += F.inv[n] @ ((D.reshape(-1, F.k) - F.off[n]).T % MOD[n])
    return V % MOD[n]
def total(F, n, V, more=0): return ((F.E @ V).T + F.off[n]).ravel() + more
def fold_q(T, keep): K = T >> 23; return (T & 2**23 - 1) + (K << 13) + 8191 - K & 2**keep - 1
def fold_p(T, keep): return (T & 1023) + 3 * ((T >> 10) + 1) & 2**keep - 1
agree = lambda x, n: ((x == 0) | (x == 2**n - 1)) * 1


def nonce(T):
    m = fold_q(T, 21); d20 = m >> 20; d21 = (T >> 21 ^ T >> 20 & 1 - d20) & 1; d22 = (T >> 22 ^ T >> 21 & 1 - d21) & 1; U = m & 2**20 - 1
    return d20 + 2 * d21 + 4 * d22, Box(flag=agree(U >> 9, 11), low=U & 511, b4=0 * U, side=U >> 19)


def ripple(V, c0):
    """The nonce on leaders in one ripple. Gives k0 too."""
    f = len(V) - 1; R = (V >> c0).sum(0); K, R = R >> 23 - c0, (R & 2**(23 - c0) - 1) << c0; m = (V & 2**c0 - 1).sum(0) + R + (K << 13) + f - K + 8192 & 2**21 - 1
    d20 = m >> 20; d21 = (R >> 21 ^ R >> 20 & 1 - d20) & 1; d22 = (R >> 22 ^ R >> 21 & 1 - d21) & 1; U = m & 2**20 - 1
    return d20 + 2 * d21 + 4 * d22, Box(flag=agree(U >> 9, 11), low=U & 511, b4=0 * U, side=U >> 19), 8192 + f


def rounding(T, most, plus):
    L, K = T & 2**23 - 1, T >> 23
    if plus:
        H = L >> 13; t0, eq, sig, H0 = 0, agree(H >> 1, 9), H >> 9, H & 1; l = (L & 8191) + 1 - K; beta = 1 ^ K ^ l >> 13
    else:
        k = max(most.bit_length(), 2); lo = (L >> 13 & 2**k - 1) + K; c, lo, u = lo >> k & 1, lo & 2**k - 1, L >> 13 + k; u0, uj, equ = u & 1, u >> 9 - k, agree(u >> 1, 9 - k)
        t0, sig, H0 = equ & uj & u0 & c, lo >> k - 1, lo & 1
        eq = equ & agree(lo >> 1, k - 1) & ((1 ^ uj ^ u0) & (1 ^ u0 ^ c) ^ sig & (1 ^ c ^ uj ^ u0 ^ u0 & c)); l = (L & 8191) + 8192 - K - t0; beta = 1 ^ l >> 13
    beta, l = beta & 1, l & 8191; g = 1 ^ H0 ^ H0 & beta ^ sig & (H0 ^ beta) ^ t0 & (1 ^ H0 ^ beta); j = sig & (H0 ^ beta); flag = eq & g; z = flag & j
    return (l & 15) - z & 15, Box(flag=flag, low=l >> 4, b4=z & ((l & 15) == 0), side=sig ^ j)


@lru_cache(None)
def layout(n, J):
    x = X.sort_counts(n, J); return dict(n=n, J=J, fan=tuple(x["fan"]), caps=tuple(x["caps"]), late=tuple(x["late"]), blocks=np.arange(n // 8), digits=X.DIGITS[n])
@lru_cache(None)
def overflow(kind, n, fan, caps, late):
    """The sum over all caps of the chance that a part which passes breaks it."""
    size = [8 * math.prod(fan[:i]) for i in range(len(fan))]; near = X.NEAR["w" if kind == "w" else "y"]
    return sum(n // m * X.tail(m, near, c) for m, c in zip(size, caps)) + sum(X.tail(n // fan[-1] * (i + 1), near, c) for i, c in enumerate(late))
def sort(x, lay):
    """The slots of one part: place, payload, the bit of the zone and lambda. blocks lists the blocks that the tree reads, in order. At an overflow place and payload are zeros here, and the comparison with the circuit leaves them out."""
    at = (8 * lay["blocks"][:, None] + np.arange(8)).ravel(); F, size, ok, J = x.flag[at], 8, True, lay["J"]
    for cap, m in zip(lay["caps"], lay["fan"]): ok &= bool((F.reshape(-1, size).sum(1) <= cap).all()); size *= m
    ok &= bool((np.cumsum(F.reshape(lay["fan"][-1], -1).sum(1)) <= lay["late"]).all()); hit = at[F == 1][:J * ok]
    fill = lambda v: np.pad(v[hit], (0, J - len(hit))); nu, low, side, b4 = (np.arange(J) < len(hit)) * 1, fill(x.low), fill(x.side), fill(x.b4)
    Z = ok & (low >> 2 == 0); lam = Z & b4 & (low & 3 == 0); live = nu ^ lam ^ Z & side & (low & 3 != 3); lam = lam * 1; lam[0] ^= 1 - ok
    return Box(place=fill(np.arange(lay["n"])), low=low, side=side, b4=b4, live=live, lam=lam)


@lru_cache(None)
def lagrange(bits):
    x, out = np.arange(p), np.ones((p, 2**bits), np.int64)
    for k in range(2**bits):
        for m in range(2**bits):
            if m != k: out[:, k] = out[:, k] * (x - m) * pow(k - m, -1, p) % p
    return out
def link(fold, xi, bits, part):
    """The vector a_j or b_j from a kept digit, and the opened sum of place and digit."""
    hat, theta = (xi + 3 - (fold >> bits << bits)) % p, part ^ fold & 2**bits - 1
    return np.take_along_axis(lagrange(bits)[hat], np.arange(2**bits) ^ theta[:, None], 1)
def tables(n, root):
    x = root & n >> 10; y = x & n >> 5; A = np.zeros((len(n), 34), np.int64); A[np.arange(len(n)), n >> 5 & 31] = root
    A[:, 0] ^= x ^ y; A[:, 1] ^= y; A[:, 32], A[:, 33] = x ^ y, y
    return A, n & 31
def mark(S, v): return S.lam ^ (S.A & ((32 * np.arange(34) + (S.l + v + 196)[:, None]) % p < 393)).sum(1) & 1


def against_bits(fault=0):
    """The model against the circuits on bits, near all edges and with largest numbers, zeros and second names. Gives the outputs that differ and the cases. fault moves the lines of the model by one."""
    import exact_seeds_gates as XG
    rng = XG.rng = np.random.default_rng(3); wrong = seen = 0; n = 4000
    for code in (("leaders", 1), ("leaders", 2), ("table", 9, 4), ("table", 13, 6)):
        F = form(code); m, zero = F.mat, [0] * F.k; pad = lambda T, w: T + [X.ZERO] * (w - len(T)); rows = lambda T: T.reshape(n, F.k).T + fault
        edge = lambda: (rng.choice([0, 8191, Q - 8193, Q - 1, 2**20 - 8191, 2**21 - 8703, 2**22 - 7680, 7 * 2**20], n) + rng.integers(-40, 40, n) * rng.choice([1, 16, 400], n)) % Q
        for kind in ("nonce", "rounding"):
            plus = kind == "rounding" and code == ("leaders", 1); V = XG.enter(m, zero, F.off[23], [edge() for _ in zero], Q, 23, n); V[-1] += 8191 * plus; c = X.Circuit(n); num = lambda w: XG.number(c, w, n)
            for (T, *_), t in zip(X.lines(c, m, [XG.wires(v, 23) for v in V], 2**23 - 1), rows(total(F, 23, V))):
                if kind == "nonce": U, h, near = X.nonce(c, pad(T, 24)); a, x = nonce(t); got, want = [num(h), num([near]), num(U[:9]), num(U[19:]), num(X.fold(c, pad(T, 24), 23, 20))], [a, x.flag, x.low, x.side, fold_q(t, 20)]
                else: w1, near, pay = X.rounding(c, pad(T, 24), plus); a, x = rounding(t, top(code, 23), plus); got, want = [num(w1), num([near]), num(pay[:9]), num(pay[9:10]), num(pay[10:])], [a, x.flag, x.low, x.b4, x.side]
                wrong += int((np.array(got) != want).any(0).sum()); seen += n
            if F.lead and kind == "nonce":
                U, h, near, k0 = X.nonce_first(c, X.lines(c, m, [XG.wires(v, 23) for v in V], 2**23 - 1, raw=True)[0]); V[0] += fault; a, x, k = ripple(V, 18)
                wrong += int(((num(h) != a) | (a > 0) & (np.array([num([near]), num(U[:9]), num(U[19:])]) != [x.flag, x.low, x.side]).any(0) | (k != k0)).sum()); seen += n
        A, root = rng.integers(0, 1024, n), rng.integers(0, 2, n); V = XG.enter(m, zero, F.off[10], [rng.integers(0, p, n) for _ in zero], p, 10, n); c = X.Circuit(n); num = lambda w: XG.number(c, w, n)
        for (T, *_), (T2, *_), t in zip(X.lines(c, m, [XG.wires(v, 10) for v in V], 1023), X.lines(c, m, [XG.wires(v, 10) for v in V], 1023, [[(XG.wires(A, 10), 1023)]] * F.k), rows(total(F, 10, V))):
            lo, hi = X.tables(c, X.fold(c, T2, 10, 11), XG.wires(root, 1)[0]); a, l = tables(fold_p(t + A, 11), root)
            wrong += int(((num(X.fold(c, pad(T, 10), 10, 10)) != fold_p(t, 10)) | (np.array([num([x]) for x in hi]).T != a).any(1) | (num(lo) != 1 << l)).sum()); seen += n
    for size, J in ((512, 15), (768, 17), (1280, 20), (1536, 26)):
        lay, n = layout(size, J), 200; flag = (rng.random((size, n)) < rng.choice([0.15, 0.7, 1.2], n) * J / size) * 1; pay = rng.integers(0, 2048, (size, n)) * rng.integers(0, 2, (size, n)) | rng.integers(0, 4, (size, n)) | rng.integers(0, 4, (size, n)) << 9
        c = X.Circuit(n); ok, sl = X.sort(c, [XG.wires(x, 1)[0] for x in flag], [XG.wires(x, 11) for x in pay], J, 8, list(lay["fan"]), list(lay["caps"]), list(lay["late"])); num = lambda w: XG.number(c, w, n)
        got = np.array([[num(pl) * num([ok]), num(x) * num([ok]), *(num([t]) for t in X.trim(c, nu, x[:9], x[10], x[9], ok))] for nu, pl, x in sl]); got[0, 3] ^= 1 - num([ok])
        for i in range(n):
            S = sort(Box(flag=np.roll(flag[:, i], fault), low=pay[:, i] & 511, side=pay[:, i] >> 10, b4=pay[:, i] >> 9 & 1), lay); wrong += int((got[:, :, i].T != [S.place, S.low + 512 * S.b4 + 1024 * S.side, S.live, S.lam]).any()); seen += 1
    return wrong, seen
