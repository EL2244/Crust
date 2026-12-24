"""From differences of two values kappa to the key, on the affine plane (pingo_forms_inputs.py): least squares at each root, message passing with rounding, and linear algebra."""
from _pingo_forms_lead import *


def chains(diffs):
    """The values kappa that differences join, each up to one unknown vector for its group."""
    near, at, group = {}, {}, {}
    for i, A, B, d in diffs:
        near.setdefault((i, A), []).append(((i, B), -d)), near.setdefault((i, B), []).append(((i, A), d))
    for n, root in enumerate(near):
        todo = [(root, np.zeros(128))]
        while todo:
            x, v = todo.pop()
            if x not in at:
                at[x], group[x] = v, n
                todo += [(y, v + d) for y, d in near[x]]
    return at, list(group.values())


def products(lead, hidden, have, S, diffs):
    """At each root, the weighted norm of the hidden piece and its products with the known pieces, with their precision."""
    gram = np.einsum("ujr,vjr,j->ruv", S, S.conj(), 1 / lead.var[:, 0]).real
    at, group = chains([x for x in diffs if x[0] in hidden])
    w = np.array([[(i in u) / len(set(A) & set(u)) for u in [hidden, *have]] for i, A in at])
    seen, same = np.array([fft(np.concatenate([d, [0], -d[:0:-1]])).real[:128] for d in at.values()]).T, np.equal.outer(group, group)
    centre = np.eye(len(w)) - same / same.sum(axis=1)  # takes the unknown vector of each group out
    scale = UNIT / (1 - max(1200**2 / lead.var[-1, 0], 32 * 1183**2 / lead.var[0, 0]))**0.5
    slope, fixed = np.concatenate([w[:, :1]**2, 2 * w[:, :1] * w[:, 1:]], axis=1), np.einsum("eu,ruv,ev->re", w[:, 1:], gram, w[:, 1:])
    value = lambda x: np.sqrt(np.maximum(x @ slope.T + fixed, 1e-3 * fixed.mean()))
    left = lambda x: (seen - scale * value(x)) @ centre
    theta = np.zeros((128, 12))
    theta[:, 0] = (256 * 20 / 3 / lead.var).sum()
    for _ in range(60):
        J = np.einsum("ef,rfa->rea", centre, scale * slope / (2 * value(theta)[..., None]))
        info = np.einsum("rea,reb->rab", J, J)
        move = np.linalg.solve(info, np.einsum("rea,re->ra", J, left(theta))[..., None])[..., 0]
        tries = np.array([theta + x * move for x in (0, 1 / 16, 1 / 4, 1 / 2, 1)])
        theta = tries[np.argmin([(left(x)**2).sum(axis=1) for x in tries], axis=0), np.arange(128)]
    return theta, info / ((left(theta)**2).sum(axis=1) / (len(w) - len(set(group)) - 12))[:, None, None]


def normed(m, cov, D, l, goal, noise, grid=np.linspace(-6, 6, 481)):
    """Mean and covariance of a normal z at each root, given that the sum of D z^2 - l z is goal up to this variance. The widest direction is summed on a grid, and the others are taken as normal."""
    R = np.linalg.cholesky(cov)
    lam, turn = np.linalg.eigh(np.einsum("rab,a,rac->rbc", R, D, R))
    R, top = R @ turn, np.eye(22)[-1]
    b = np.einsum("rab,ra->rb", R, 2 * D * m - l)
    V = (b[:, :-1]**2 + 2 * lam[:, :-1]**2).sum(axis=1) + noise + (0.05 * (abs(b[:, -1]) + 4 * lam[:, -1]))**2  # the last term keeps a peak wider than the grid
    res = (goal - (D * m * m - l * m).sum(axis=1) - lam[:, :-1].sum(axis=1))[:, None] - b[:, -1:] * grid - lam[:, -1:] * grid**2
    w = -grid**2 / 2 - res**2 / (2 * V[:, None])
    w = np.exp(w - w.max(axis=1, keepdims=True))
    E = lambda x: (w * x).sum(axis=1) / w.sum(axis=1)
    k, co = b * (1 - top) / V[:, None], lambda x, y: (E(x * y) - E(x) * E(y))[:, None, None]
    C = np.eye(22) + k[:, :, None] * k[:, None] * (co(res, res) - V[:, None, None]) + np.outer(top, top) * (co(grid, grid) - 1) + co(grid, res) * (k[:, :, None] * top + k[:, None] * top[:, None])
    return m + np.einsum("rab,rb->ra", R, k * E(res)[:, None] + np.outer(E(grid), top)), R @ C @ R.transpose(0, 2, 1)


def guesses(lead, S, theta, full, rounds=30):
    """Guesses of the second part of the hidden piece. The products are linear in the piece, and the norm is read given their errors."""
    var = np.tile(lead.var[:, 0], 2)
    Hm = np.concatenate([S.real, S.imag], axis=1).transpose(2, 0, 1) / var * 128**0.5
    to = lambda x: (lambda f: np.concatenate([f.real, f.imag]).T / 128**0.5)(fft(x)[:, :128])
    back = lambda z: (lambda f: ifft(np.concatenate([f, f[:, ::-1].conj()], axis=1)))((z[:, :11] + 1j * z[:, 11:]).T * 128**0.5)
    y, W, lean = theta[:, 1:], np.linalg.inv(np.linalg.inv(full)[:, 1:, 1:]), -full[:, 0, 1:] / full[:, :1, 0]
    norm = 128 / var, np.einsum("rua,ru->ra", Hm, lean), theta[:, 0] - (lean * y).sum(axis=1), 1 / full[:, 0, 0]
    A, b, at, values = np.einsum("rua,ruv,rvb->rab", Hm, W, Hm), np.einsum("rua,ruv,rv->ra", Hm, W, y), np.repeat([0, 1], [5, 6]), np.arange(-4, 5)
    mean, r, g = (lambda x: np.array([x[at == p].mean() for p in (0, 1)])), np.zeros((11, 256)), np.full(2, 3 / 20)
    for n in range(rounds):
        cov = np.linalg.inv(A + np.diag(np.tile(g[at], 2)))
        m, cov = normed(np.einsum("rab,rb->ra", cov, b + np.tile(g[at], 2) * to(r)), cov, *norm)
        x, eta = back(m), 1 / mean(np.diagonal(cov, axis1=1, axis2=2).reshape(128, 2, 11).mean(axis=(0, 1)))
        h = np.maximum(eta - g, 1e-6)
        t = (eta[at, None] * x - g[at, None] * r) / h[at, None]
        w = -h[at, None, None] / 2 * (t[..., None] - values)**2
        w = np.exp(w - w.max(axis=-1, keepdims=True))
        w /= w.sum(axis=-1, keepdims=True)
        x = w @ values
        new = np.clip(1 / np.maximum(mean(w @ values**2 - x**2), 1e-6) - h, 1e-3, 30)
        keep = 0.3 * (n > 0)
        r, g = keep * r + (1 - keep) * ((new + h)[at, None] * x - h[at, None] * t) / new[at, None], keep * g + (1 - keep) * new
        yield np.rint(x[5:]).astype(np.int64).ravel()


def solve(A, v):
    """The vector x with A x = v on the first five rows, slot by slot."""
    m = np.concatenate([A[:5], np.array([ml.ntt(p, ml.ZETAS) for p in v.reshape(6, 256)[:5] % Q])[:, None]], axis=1) % Q
    for c in range(5):
        m[c] = m[c] * np.array([pow(int(x), -1, Q) for x in m[c, c]]) % Q
        m = np.array([row if r == c else (row - row[c] * m[c]) % Q for r, row in enumerate(m)])
    return ml.centred(np.concatenate([ml.intt(p, ml.ZETAS) for p in m[:, 5]]))


def key_from(lead, diffs):
    """The key, if the differences give it."""
    hidden = next(u for u in lead.holders() if not lead.knows(u))
    have = [u for u in lead.holders() if u != hidden]
    S, known = np.array([fft(lead.piece(u).reshape(11, 256))[:, :128] for u in have]), sum(lead.piece(u) for u in have)
    for second in guesses(lead, S, *products(lead, hidden, have, S, diffs)) if diffs else ():
        first = solve(lead.A, lead.t - image(lead.A, known) - second)
        if abs(first).max() <= 4:
            return known + np.concatenate([first, second])


def signs(lead, x, tries=60):
    """True if a stock verifier takes a signature from the short vector x, made with wide nonces and no test."""
    for _ in range(tries if x is not None else 0):
        y = np.rint(lead.net.rng.standard_normal(N1 + N2) * np.repeat([105000, 21000], [N1, N2])).astype(np.int64)
        pick = st.steer(st.Key(PS, lead.A, lead.t0, 21000, flips=6), hashed(lead.pk, b"", b"not approved"), image(lead.A, y))
        sig = pick and st.combine(PS, lead.A, lead.t1, pick[1], pick[2], pick[3], (pick[0] + y[:N1] + ml.times(pick[3], x[:N1] % Q)) % Q)
        if sig:
            return ml.stock_verify(PS, lead.pk, b"", b"not approved", sig)
    return False
