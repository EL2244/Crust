"""Lines, slots and tables of proofs/other-sets-yedoma.md on values, for sets_yedoma_inputs.py.

Folds, roundings and trims run the circuits on bits of _sets_yedoma.py. Sums of lines, the ripple for leaders, sorting and one-hot tables run on integers.
"""
import itertools
import math
from functools import lru_cache
from types import SimpleNamespace as Box

import numpy as np

import _sets_yedoma as Y
from _exact_coarse_values import inverse, rank
from _exact_gates import Circuit, fold, tail
from _ntt_layers import intt, ntt
from _sets import Q, centre
from exact_seeds_gates import number, wires

TREES = {44: dict(w=((2, 2, 2, 2, 8), (8, 10, 12, 14, 16), (16, 19, 22, 24, 26, 27, 28, 28)), K=((2, 2, 4, 4), (8, 9, 11, 14), (14, 17, 19, 19)), F=((2, 2, 4, 4), (8, 9, 11, 14), (14, 17, 19, 19))),
         65: dict(w=((2, 2, 2, 4, 6), (8, 9, 11, 12, 17), (17, 20, 23, 25, 26, 26)), K=((2, 2, 2, 4, 3), (7, 8, 10, 11, 14), (14, 17, 17)), F=((2, 2, 4, 4), (7, 8, 9, 12), (12, 14, 15, 15))),
         87: dict(w=((2, 2, 2, 2, 2, 8), (7, 8, 9, 11, 12, 14), (14, 16, 18, 19, 21, 22, 22, 22)), K=((2, 2, 2, 4, 5), (7, 8, 8, 9, 12), (12, 14, 15, 16, 16)), F=((4, 4, 4), (7, 8, 10), (10, 12, 12, 12)))}
COLUMNS = {"lean": (21, 89, 136), "as specified": (29, 165, 160), "large": (30, 14, 192), "65": (26, 9, 160)}      # degree d, c in X^d = X + c, least bits of a short verdict
par = lru_cache(None)(lambda name: Y.Par(name))
def layout(name, x): n, J, *d = par(name).parts[x]; fan, caps, late = TREES[name][x]; return dict(n=n, J=J, fan=fan, caps=caps, late=late, digits=tuple(d))
def times(c, s, m=Q):
    ext = np.concatenate([-s, s], -1)
    return sum(c[i] * ext[..., 256 - i:512 - i] for i in np.nonzero(c)[0]) % m
def hints(u, e, w1, G): return np.where(e > 0, u < e, (e < 0) & (u >= G + e + (w1 == 0)))
agree = lambda x, n: ((x == 0) | (x == 2**n - 1)) * 1


@lru_cache(None)
def form(code, m):
    """code is ("leaders", f) or ("rows", rows, seats). Gives E, the seat of each column (-1 for the set of leaders) and the columns that absorb, modulo m."""
    E, seat = (np.ones((1, code[1] + 1), np.int64), [*range(code[1]), -1]) if code[0] == "leaders" else (np.array(code[1]), list(code[2])); S = []
    for c in sorted(range(E.shape[1]), key=lambda c: (seat[c] >= 0, E[:, c].sum())):
        if len(S) < len(E) and rank(E[:, S + [c]], m) > len(S): S.append(c)
    return Box(E=E, k=len(E), seat=seat, seats=max(seat) + 1, lead=code[0] == "leaders", S=S, inv=inverse(E[:, S], m), m=m, n=m.bit_length())
weights = lambda *w: ("rows", (w,), tuple(range(len(w))))
def top(code, m, more=0): F = form(code, m); return int(F.E.sum(1).max()) * (2**F.n - 1) + more >> F.n      # Q+
@lru_cache(None)
def hides(code, f, m):
    F = form(code, m)
    return code[1] == f if F.lead else all(rank(F.E[:, [c for c in range(len(F.seat)) if F.seat[c] not in U]], m) == F.k for U in itertools.combinations(range(F.seats), f))
def total(F, xi, D, second=(), plus=0):
    """The lines, on the numbers that dealers enter. Those at the seats in second enter second names where they can."""
    V = xi.copy(); V[F.S] += F.inv @ (D.reshape(-1, F.k).T % F.m); V %= F.m; V[-1] += plus
    for c in range(len(V)):
        if F.seat[c] in second: V[c] += F.m * (V[c] + F.m < 2**F.n)
    return (F.E @ V).T.ravel(), V
def folded(T, n, most, keep): c = Circuit(len(T)); return number(c, fold(c, wires(T, n + max(most.bit_length(), 1)), n, keep), len(T))


def nonce(T, most, P):
    c = Circuit(len(T)); W = wires(T, 23 + max(most.bit_length(), 1)); m = fold(c, W, 23, P.nb + 1)
    return number(c, Y.opened_top(c, W, m[P.nb], P.nb), len(T)), number(c, m[:P.nb], len(T)), 8191
def ripple(V, c0, P):
    f, nb = len(V) - 1, P.nb; R = (V >> c0).sum(0); K, R = R >> 23 - c0, (R & 2**(23 - c0) - 1) << c0; m = (V & 2**c0 - 1).sum(0) + R + (K << 13) + f - K + 8192 & 2**(nb + 1) - 1; d = h = m >> nb
    for i in range(nb, 22): d = (R >> i + 1 ^ R >> i & 1 - d) & 1; h = h + (d << i + 1 - nb)
    return h, m & 2**nb - 1, 8192 + f
def payload(U, P): return agree(U >> P.n - 1, P.nb - P.n + 1), U & 2**(P.n - 1) - 1 | U >> P.nb - 1 << P.n - 1
def rounding(T, most, P, plus):
    c = Circuit(len(T)); w1, near, pay = Y.rounding(c, wires(T, 23 + min(max(most.bit_length(), 1), 5 if P.name == 44 else 6)), P, plus)      # digits of Q past the circuit are lost
    return number(c, w1, len(T)), number(c, [near], len(T)), number(c, pay, len(T)), getattr(c, "names", None)
names_of = lru_cache(None)(lambda most, plus: tuple(rounding(np.zeros(1, np.int64), most, par(44), plus)[3]))


@lru_cache(None)
def overflow(name, kind, n, fan, caps, late):
    """The sum over all caps of the chance that a part which passes breaks it."""
    size, near = [8 * math.prod(fan[:i]) for i in range(len(fan))], par(name).chance["w" if kind == "w" else "y"]
    return sum(n // m * tail(m, near, c) for m, c in zip(size, caps)) + sum(tail(n // fan[-1] * (i + 1), near, c) for i, c in enumerate(late))
def sort(flag, pay, lay):
    size, ok, J = 8, True, lay["J"]
    for cap, m in zip(lay["caps"], lay["fan"]): ok &= bool((flag.reshape(-1, size).sum(1) <= cap).all()); size *= m
    ok &= bool((np.cumsum(flag.reshape(lay["fan"][-1], -1).sum(1)) <= lay["late"]).all()); hit = np.nonzero(flag)[0][:J * ok]; fill = lambda v: np.pad(v, (0, J - len(hit)))
    return Box(place=fill(hit), pay=fill(pay[hit]), nu=(np.arange(J) < len(hit)) * 1, ok=np.full(J, ok * 1))
MORE = {44: dict(w=545, y=511), 87: dict(w=512, y=511), 65: dict(w=1024, y=1023)}      # the further summands of a mask
def trim(S, kind, P, fault=None):
    """The bit of the zone, lambda and the further summand of the mask, for the slots of one part."""
    n = len(S.nu); c = Circuit(n, fault); root, lone, ex = Y.trim(c, wires(S.nu, 1)[0], wires(S.pay, P.width[kind == "w"]), wires(S.ok, 1)[0], kind, P)
    S.live, S.lam, S.more = number(c, [root], n), number(c, [lone], n), sum(number(c, w, n) for w, _ in ex); S.lam[0] ^= 1 - S.ok[0]
@lru_cache(None)
def lagrange(p, bits):
    x, out = np.arange(p), np.ones((p, 2**bits), np.int64)
    for k in range(2**bits):
        for m in range(2**bits):
            if m != k: out[:, k] = out[:, k] * (x - m) * pow(k - m, -1, p) % p
    return out
def link(fold_, xi, bits, part, p):
    """The vector a_j or b_j from a kept digit, and the opened sum of place and digit."""
    hat, theta = (xi + 3 - (fold_ >> bits << bits)) % p, part ^ fold_ & 2**bits - 1
    return np.take_along_axis(lagrange(p, bits)[hat], np.arange(2**bits) ^ theta[:, None], 1), theta
def tables(n, root, P):
    x = root & n >> P.n; y = x & n >> 5; A = np.zeros((len(n), P.table), np.int64); A[np.arange(len(n)), n >> 5 & P.table - 3] = root
    A[:, 0] ^= x ^ y; A[:, 1] ^= y; A[:, -2], A[:, -1] = x ^ y, y
    return A, n & 31
def mark(S, v, p, beta, inv, rows):
    """Rows of the table that are full need no product, and the first 'rows' of the others take one."""
    T = ((np.arange(32 * S.A.shape[1]).reshape(1, -1, 32) + v[:, None, None]) * inv + beta) % p < 2 * beta + 1; full = T.all(2); some = T.any(2) & ~full
    return S.lam ^ (S.A & (full | some & (np.cumsum(some, 1) <= rows) & T[np.arange(len(v)), :, S.l])).sum(1) & 1
def joined(err, size, d, c, p):
    """Whether the errors of a dot, one row for each column, leave a nonzero element of the field in some group. Column i of a cut takes X^i."""
    for at in range(0, len(err), size):
        x = np.zeros((64, err.shape[1]), np.int64); x[:len(err[at:at + size])] = err[at:at + size]
        for i in range(63, d - 1, -1): x[i - d] += c * x[i]; x[i - d + 1] += x[i]; x[i] = 0; x %= p
        if (x % p).any(): return True
    return False
