# The label algebra of Section 4 at toy sizes, which give no security. Names follow the page.
# A node is a dictionary that holds its digest and its tree. PL is the pair (P | Lambda), and P and omega are the
# parent's.
import numpy as np, random, hashlib

d, logq, log_base, log_base_t, ell, g, w, B, log_phi = 4, 160, 4, 20, 8, 5, 16, 4, 16
q = 1 << logq
digits = logq // log_base
theta = logq // log_base_t
m = d * digits
mt = d * theta
gamma = m << log_base - 1
delta0 = mt << log_base_t - 1
beta = ell * B * delta0**2 + B
Phi = 1 << log_phi
E = (Phi + 1) * beta * gamma ** (g - 1)
Delta = 1 << (2 * w * E).bit_length() + 2

H = lambda *a: hashlib.blake2b(repr(a).encode(), digest_size=16).hexdigest()
arr = lambda x: np.array(x, dtype=object)
zero = lambda *shape: np.zeros(shape, dtype=object)


def uniform(seed, rows, cols):
    z = random.Random(seed)
    return arr([[z.getrandbits(logq) for _ in range(cols)] for _ in range(rows)])


def noise(seed, cols, bound):
    z = random.Random(seed)
    return arr([z.randint(-bound, bound) for _ in range(cols)])


def gadget(lb):
    k = logq // lb
    return arr([[1 << lb * (j % k) if j // k == i else 0 for j in range(d * k)] for i in range(d)])


G, Gt = gadget(log_base), gadget(log_base_t)
G0 = np.concatenate([G, zero(d, w)], 1)


def ginv(X, lb):
    """Balanced digits."""
    out, b = [], 1 << lb
    for r in X % q:
        for _ in range(logq // lb):
            digit = (r + b // 2) % b - b // 2
            out.append(digit)
            r = (r - digit) // b
    return arr(out)


norm = lambda v: max(abs(int(x)) for x in ((v + q // 2) % q - q // 2).flat)
close = lambda v: norm(v) <= 4 * E
A = lambda pp, i: [uniform(H('A', pp, i, j), d, mt) for j in range(ell)]


def tree(Ai, S, empty):
    """The value at the top and the digit matrices D of the tree of S, whose empty subtrees have the given value."""
    D = {}

    def value(j, prefix, part):
        if not part:
            return empty
        if j == 0:
            return 0 * empty
        X0 = value(j - 1, 2 * prefix, [t for t in part if not t >> j - 1 & 1])
        X1 = value(j - 1, 2 * prefix + 1, [t for t in part if t >> j - 1 & 1])
        D[j, prefix] = ginv(X1 - X0, log_base_t)
        return (X0 + Ai[j - 1].dot(D[j, prefix])) % q

    return value(ell, 0, list(S)), D


def Dig(pp, sets, aux=None, broken=None):
    """The nodes along one history."""
    P, omega, out = G, H(pp), []
    for i, S in enumerate(sets):
        Rt, D = tree(A(pp, i), S, Gt)
        omega2 = H(omega, aux, sorted(S))
        V = G0 if broken == 'V is G' else uniform(H('V', i if broken == 'V by place' else omega2), d, m + w)
        W = ginv(V, log_base_t)
        L = Rt.dot(W) % q
        Z = ginv(L, log_base)
        PL = P.dot(Z) % q
        r = uniform(H('r', pp, omega2, PL[:, m:].tolist()), 1, w)[0]
        out.append(dict(D=D, W=W, Z=Z, PL=PL, P=P, omega=omega, V=V, L=L, r=r))
        P, omega = PL[:, :m], omega2
    return out


secret = lambda k, pp: uniform(H(k, pp, 's'), 1, d)[0]
tau = lambda k, i: int(H(k, 'tag', i), 16) % (1 << ell)
phi = lambda i: Phi * beta * gamma ** (i - 1) if i else 0


def Rel(k, pp, i, node, f=None, s=None, noise_seed=None, P=None):
    """The release key (tau, c, y) of place i. The optional arguments replace a part, for the attacks."""
    s = secret(k, pp) if s is None else s
    P = node['P'] if P is None else P
    t = tau(k, i)
    c = [
        (s.dot(a - (t >> j & 1) * Gt) + noise(noise_seed or H(k, pp, i, j), mt, B)) % q for j, a in enumerate(A(pp, i))
    ]
    if f is None:
        f = noise(H(k, pp, node['omega'], P.tolist()), m, phi(i))
    return t, c, (s.dot(P - G) + f) % q


def eta(t, c, D, width=mt):
    return sum((c[j - 1].dot(D[j, t >> j]) for j in range(1, ell + 1) if (j, t >> j) in D), zero(width)) % q


def push(rk, i, last, nodes):
    """The vector a of Der, for a key of place i, at the node whose last place is last."""
    a = (rk[2].dot(nodes[i]['Z']) + eta(rk[0], rk[1], nodes[i]['D']).dot(nodes[i]['W'])) % q
    for x in range(i + 1, last + 1):
        a = a[:m].dot(nodes[x]['Z']) % q
    return a


rnd = lambda x, step=Delta: int(x) % q // step
Lab = lambda s, node, step=Delta: [rnd(x, step) for x in s.dot(node['PL'][:, m:]) + node['r']]
Der = lambda a, node, step=Delta, e=E: [{rnd(x - e, step), rnd(x + e, step)} for x in a[m:] + node['r']]
listed = lambda label, candidates: all(a in b for a, b in zip(label, candidates))


def from_gadget(v):
    """s from a sample of G, as in Theorem 4(e)."""
    out = []
    for i in range(d):
        s = 0
        for j in range(digits - 1, -1, -1):
            x = (int(v[i * digits + j]) - (s << log_base * j)) % q
            s += ((x + (q >> log_base + 1)) >> logq - log_base) % (1 << log_base) << log_base * (digits - 1 - j)
        out.append(s)
    return out


def solve(M, v):
    """s from s M = v, without noise."""
    rows = [[int(M[i][j]) % q for i in range(d)] + [int(v[j]) % q] for j in range(M.shape[1])]
    for c in range(d):
        p = next(r for r in range(c, len(rows)) if rows[r][c] & 1)
        rows[c], rows[p] = rows[p], rows[c]
        inv = pow(rows[c][c], -1, q)
        rows[c] = [x * inv % q for x in rows[c]]
        for r in range(len(rows)):
            if r != c and rows[r][c]:
                f = rows[r][c]
                rows[r] = [(a - f * b) % q for a, b in zip(rows[r], rows[c])]
    return [rows[i][d] for i in range(d)]
