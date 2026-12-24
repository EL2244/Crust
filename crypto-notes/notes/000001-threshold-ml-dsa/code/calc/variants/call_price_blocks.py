"""What a Gaussian target with unseen forms gains on the key of least mean factor on two blocks of five, at 7 of 10 (proofs/lower-bounds/whole-root.md, section 3).

Run:  python3 call_price_blocks.py   (under a minute)
All counts are for the flat limit at the error 2^-64. The joint shift has the length b along the shortest map Xi, and the target is centred with the covariance Id - q.
The text takes b = 0.724, near the shift T b0 sqrt(F) of 17 signers on blocks of 12 and 13. The script also reads the shift of the seven signers themselves.
The key comes from the program of proofs/glaze-block-keys.md, section 1, on whole matrices. The logarithm of the moment E R^s of the ratio R of target to real density is convex in q.
So its least value over all unseen q is taken at a form that permutations inside the blocks fix, and the script finds it at the order s where the error is decided.
The count at this q is exact, by inversion of the moment. It is a value that a target reaches, and no bound on other targets.
"""
import sys
from itertools import combinations, permutations, product
from math import exp, log, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.linalg import null_space, orth
from scipy.optimize import brentq, minimize, minimize_scalar

from _block_keys import optimum
from _masked_sharing import best_sharing, johnson, shift

EPS, checks = 2.0 ** -64, []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)


def two_blocks(n1, n2, T):
    """The Gram matrix of least largest mean over the signers of a set, with a lower and an upper value of this mean."""
    block, Js = [set(range(n1)), set(range(n1, n1 + n2))], [frozenset(J) for J in combinations(range(n1 + n2), T - 1)]
    kind, means = np.unique([len(J & block[0]) for J in Js], return_inverse=True)[1], []
    for t in range(max(0, T - n2), min(n1, T) + 1):
        rows = [np.array([[(size > len(J & B)) * (i not in J) / max(1, len(set(s) - J)) for J in Js] for s in combinations(sorted(B), size) for i in s]) for B, size in zip(block, (t, T - t)) if size]
        means.append(sum(size / T * a.T @ a / len(a) for a, size in zip(rows, [x for x in (t, T - t) if x])))
    mu, lam, low, high = np.ones(len(means)), 1.0 * np.bincount(kind), 0, np.inf
    while high > low * (1 + 1e-6):
        mu, lam = mu / mu.sum(), lam / lam.sum()
        d = np.sqrt((lam / np.bincount(kind))[kind])
        w, v = np.linalg.eigh(np.outer(d, d) * sum(m * x for m, x in zip(mu, means)))
        v, root = v[:, w > 1e-12 * w.max()], np.sqrt(w[w > 1e-12 * w.max()])
        gram, each = (v * root) @ v.T / np.outer(d, d), np.array([np.sum(np.outer(d, d) * ((v / root) @ v.T) * x) for x in means])
        top = np.array([np.diag(gram)[kind == x].max() for x in range(len(lam))])
        low, high = max(low, root.sum() ** 2), each.max() * top.max()
        mu, lam = mu * each / each.max(), lam * top / top.max()
    return Js, gram / top.max(), low, high


def pieces(group):
    """For orthogonal matrices that form a group: its irreducible subspaces by type, as arrays (copy, coordinate, basis vector) on which the group acts alike."""
    rng, types = np.random.default_rng(1), []
    X, Y = (sum(g @ (a + a.T) @ g.T for g in group) / len(group) for a in rng.standard_normal((2, *group[0].shape)))
    w, U = np.linalg.eigh(X)
    for u in np.split(U, np.nonzero(np.diff(w) > 1e-7)[0] + 1, axis=1):
        for t in types:
            if t[0].shape == u.shape and np.linalg.norm(B := t[0].T @ Y @ u) > 1e-7:
                t.append(u @ B.T * sqrt(len(B)) / np.linalg.norm(B))
                break
        else:
            types.append([u])
    return [np.array(t) for t in types]


class Forms:
    """The shortest map at the set S, and the unseen forms that the permutations of S inside the blocks fix."""
    def __init__(s, Js, gram, S, n1):
        T, e, U = len(S), *np.linalg.eigh(gram)
        psi = U[:, e > 1e-9 * e.max()] * np.sqrt(e[e > 1e-9 * e.max()])
        miss = [tuple(x for x, h in enumerate(S) if h not in J) for J in Js]
        s.P = {A: np.eye(T) for A in miss}
        for A, P in s.P.items(): P[np.ix_(A, A)] = 1 / len(A)
        rows = np.concatenate([np.kron(s.P[A], p[None]) for A, p in zip(miss, psi)])
        Xi = np.linalg.lstsq(rows, np.concatenate([s.P[A][A[0]] for A in miss]), rcond=1e-10)[0].reshape(T, -1)
        names = [(A, sum(j < n1 for j in J)) for A, J in zip(miss, Js)]
        kinds = sorted(set(names), key=lambda x: (len(x[0]), x))
        mean = np.array([psi[[x == k for x in names]].mean(0) for k in kinds])  # means over the outsiders of each block
        W = orth(mean.T, 1e-9)
        L = W @ null_space(mean[:T] @ W)                                        # the span of the means, off the first level
        s.all, phi, late = list(zip(miss, psi @ L)), mean @ L, (Xi @ L).ravel()
        s.F, s.late, s.rank, s.off = (Xi ** 2).sum() / T, late @ late / (Xi ** 2).sum(), W.shape[1], np.abs(Xi - Xi @ W @ W.T).max()
        sides, back, group = [[x for x, h in enumerate(S) if (h < n1) == b] for b in (True, False)], np.linalg.pinv(phi), []
        for a, b in product(*map(permutations, sides)):
            g = dict(zip(sides[0] + sides[1], a + b))
            group.append(np.kron(np.eye(T)[:, [g[x] for x in range(T)]], (back @ phi[[kinds.index((tuple(sorted(g[x] for x in A)), k)) for A, k in kinds]]).T))
        s.types = pieces(group)
        s.up = [np.triu_indices(len(u)) for u in s.types]
        s.scale = [np.where(i == j, 1, sqrt(.5)) / sqrt(u.shape[2]) for u, (i, j) in zip(s.types, s.up)]
        R, seen = np.zeros((0, sum(len(x) for x in s.scale))), set()
        for (A, k), p in zip(kinds[T:], phi[T:]):
            if (shape := (sum(x in sides[0] for x in A), len(A), k)) not in seen:  # one class for each orbit
                seen.add(shape); left, right, cols = np.kron(s.P[A], p[None]), np.kron(s.P[A], np.eye(len(p))), []
                for u, (i, j), c in zip(s.types, s.up, s.scale):
                    x = np.einsum("atd,bnd->abtn", left @ u, right @ u)
                    cols.append(((x[i, j] + (i != j)[:, None, None] * x[j, i]) * c[:, None, None]).reshape(len(i), -1))
                R = np.linalg.qr(np.concatenate([R, np.concatenate(cols).T]), mode="r")
        s.basis = null_space(R, 1e-9)
        s.x = [u.sum(2) @ late / sqrt(late @ late) if u.shape[2] == 1 else np.zeros(len(u)) for u in s.types]
        s.square = np.concatenate([np.outer(x, x)[i, j] / c for x, (i, j), c in zip(s.x, s.up, s.scale)])
    def split(s, p):
        out, at = [], 0
        for u, (i, j), c in zip(s.types, s.up, s.scale):
            C = np.zeros((len(u), len(u))); C[i, j] = C[j, i] = p[at:at + len(i)] * c; at += len(i); out.append(C)
        return out
    def seen(s, p):
        """The largest value of the form on V_A (x) psi_J against V_A (x) all, over all coalitions J."""
        q = sum(np.einsum("ab,and,bmd->nm", C, u, u, optimize=True) for C, u in zip(s.split(p), s.types))
        return max(np.abs(np.kron(s.P[A], p_[None]) @ q @ np.kron(s.P[A], np.eye(len(p_)))).max() for A, p_ in s.all)
    def moment(s, p, b):
        """The map from s to ln E R^s under the real density."""
        c, d, a = map(np.concatenate, zip(*[(w, np.full(len(w), u.shape[2]), (V.T @ x) ** 2) for C, u, x in zip(s.split(p), s.types, s.x) for w, V in [np.linalg.eigh(C)]]))
        return lambda t: t * (t - 1) * b * b / 2 * (1 - s.late + s.late * np.sum(a / (1 + (t - 1) * c))) - np.sum(d * ((t - 1) * np.log(1 - c) + np.log(1 + (t - 1) * c + 0j))) / 2, c.min()
    def least(s, b, t):
        """The unseen form of least moment at the order t."""
        def f(y):
            v, grad = 0, []
            for C, u, x, (i, j), k in zip(s.split(s.basis @ y), s.types, s.x, s.up, s.scale):
                c, V = np.linalg.eigh(C)
                if c.max() >= 1 or (t - 1) * c.min() <= -1: return 1e9, 0 * y
                z = V @ (V.T @ x / (1 + (t - 1) * c))
                v += t * (t - 1) * b * b / 2 * s.late * x @ z - u.shape[2] * np.sum((t - 1) * np.log(1 - c) + np.log(1 + (t - 1) * c)) / 2
                G = u.shape[2] * (t - 1) / 2 * (V * (1 / (1 - c) - 1 / (1 + (t - 1) * c))) @ V.T - t * (t - 1) ** 2 * b * b / 2 * s.late * np.outer(z, z)
                grad.append(G[i, j] * k * np.where(i == j, 1, 2))
            return v, s.basis.T @ np.concatenate(grad)
        return s.basis @ minimize(f, np.zeros(s.basis.shape[1]), jac=True, method="L-BFGS-B", options=dict(maxiter=2000, ftol=1e-15, gtol=1e-9)).x
    def attempts(s, p, b):
        """1/g at which the mean of (sqrt(g R) - 1)_+^2 is EPS times g, and the order that decides it."""
        (lm, low), k = s.moment(p, b), lambda t: 1 / (t - 1) - 2 / (t - .5) + 1 / t
        def error(lg):
            t = minimize_scalar(lambda t: t * lg + lm(t).real + log(k(t)), bounds=(1.5, min(60, 1 - .999 / min(low, -1e-9))), method="bounded").x
            base = t * lg + lm(t).real
            return base + log(quad(lambda y: (np.exp((t + 1j * y) * lg + lm(t + 1j * y) - base) * k(t + 1j * y)).real, 0, 40, limit=400, epsabs=1e-14)[0] / pi), t
        lg = brentq(lambda lg: error(lg)[0] - lg - log(EPS), -10 * b, -7.5 * b, xtol=1e-9)
        return exp(-lg), error(lg)[1]
    def gain(s, b):
        cut, t = s.attempts(0 * s.square, b)
        for _ in range(3):
            p = s.least(b, t); best, t = s.attempts(p, b)
        return cut, best, p


print("set | classes of coalitions, rank | F of the shortest map, late share | unseen forms, unseen share | b | the cut; with the form | gain")
def line(name, f, b):
    cut, best, p = f.gain(b)
    share = np.sum((f.basis.T @ f.square) ** 2)
    print("  %s | %d, %d | %.3f, %.3f | %d, %.4f | %.3f | %.4g; %.4g | %.1f%%" % (name, len({(A, tuple(np.round(x, 7))) for A, x in f.all}), f.rank, f.F, f.late, f.basis.shape[1], share, b, cut, best, 100 - 100 * best / cut), flush=True)
    return cut, best, share, f.seen(p) / np.linalg.norm(p), f.seen(f.square), f.off
one = []
for T, N in ((3, 5), (5, 7)):
    Js, g = [frozenset(J) for J in combinations(range(N), T - 1)], best_sharing(T, N)[1] @ johnson(T, N)[2]
    one.append(line("%d of %d, the best sharing" % (T, N), Forms(Js, np.array([[g[len(x - y)] for y in Js] for x in Js]), range(T), N), .513))
check("control: the best sharings return 82.8 and 82.6 attempts and the share 0.0018 of call_price_crossed.py, which samples", all(abs(x[0] - 82.79) < .03 and abs(x[1] - 82.63) < .05 for x in one) and abs(one[0][2] - .001765) < 1e-5)
Js, gram, low, high = two_blocks(5, 5, 7)
check("control: the mean factor %.4f to %.4f is that of block_keys_bound.py (2.480)" % (low, high), abs(high / optimum((5, 5), 7, 6, True)[0] - 1) < 1e-3 and np.diag(gram).max() < 1 + 1e-9)
b0 = shift(6.3, 1.41, 124000, 24500)[0]
print("  T b0 sqrt(F) at b0 = %.5f: %.3f for 17 of 25 on blocks of 12 and 13, %.3f for 7 of 10" % (b0, 17 * b0 * sqrt(optimum((12, 13), 17, 16, True)[0]), 7 * b0 * sqrt(high)))
forms = {t: Forms(Js, gram, [*range(t), *range(5, 12 - t)], 5) for t in (2, 3)}
two = [line("7 of 10, %d and %d signers in the blocks" % (t, 7 - t), f, b) for b in (.724, 7 * b0 * sqrt(high)) for t, f in forms.items()]
check("each form in use is unseen by each coalition, and the shortest map lies in the span of the means", all(x[3] < 1e-8 and x[5] < 1e-8 for x in one + two))
check("control: the square of the late shift is seen", all(x[4] > 1e-3 for x in one + two))
print("%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if all(checks) else 1)
