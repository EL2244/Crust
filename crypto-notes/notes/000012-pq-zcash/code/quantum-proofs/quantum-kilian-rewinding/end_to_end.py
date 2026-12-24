# The rewinding theorem end to end: exact density matrices, true n, real return; two rounds, adaptive verifier,
# colliding openings.
import numpy as np, itertools
from scipy.linalg import expm
from fill import fill

z = 0.3
worst = -9
for seed in range(12):
    rng = np.random.default_rng(seed)
    coll = seed % 3 == 2
    d = 3
    U = lambda n, s: (lambda a: expm(1j * s * (a + a.conj().T)))(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    # V reads f2[rho2]=a, then f1[(rho1+a)%3]=b1 and f1[rho2]=b2; acc is a random table; valid[i][cm][p] is the set of
    # openable symbols
    acc = rng.random((3, 2, 2, 2, 2)) < 0.75
    v1 = [{0, 1} if coll and p == 0 else {rng.integers(2)} for p in range(3)]
    v2 = [[{0, 1} if coll else {rng.integers(2)} for p in range(2)] for cm in range(2)]
    K1 = {r1: U(2 * d, [0.2, 1][seed % 2])[:, :d].reshape(2, d, d) for r1 in range(3)}
    K2 = {}
    for r1, cm, r2 in itertools.product(range(3), range(2), range(2)):
        a = min(v2[cm][r2])
        h = 4 * a + 2 * min(v1[(r1 + a) % 3]) + min(v1[r2])
        K2[r1, cm, r2] = U(8 * d, [0.03, 0.08][seed % 2])[:, h * d : (h + 1) * d].reshape(8, d, d)

    def tr(r1, cm, r2, h):
        a, b1, b2 = h >> 2, h >> 1 & 1, h & 1
        p = (r1 + a) % 3
        return (
            (a in v2[cm][r2] and b1 in v1[p] and b2 in v1[r2] and (p != r2 or b1 == b2) and acc[r1, r2, a, b1, b2]),
            {p: b1, r2: b2},
            {r2: a},
        )

    W1 = list(itertools.product(range(3), range(2), range(2), range(8)))
    io = np.vstack([K2[w[:3]][w[3]] @ K1[w[0]][w[1]] for w in W1]) / np.sqrt(6)
    rep = lambda x: [y for y in x for _ in range(d)]
    ok = np.array(rep([tr(*w)[0] for w in W1]))
    e, V = np.linalg.eigh(io.conj().T @ (ok[:, None] * io))
    psi = V[:, -1] if seed % 4 else (V[:, -1] + V[:, 0]) / 2**0.5
    b = np.linalg.norm(ok * (io @ psi)) ** 2
    iop = ne = full = 0
    for tb1, r in fill(np.outer(psi, psi.conj()), io, ok, rep([tr(*w)[1] for w in W1]), 3, 2, z / 2).items():
        t1 = dict(tb1)
        if np.real(np.trace(r)) < 1e-9:
            continue
        for r1, cm in itertools.product(range(3), range(2)):
            W2 = [(r1, cm, r2, h) for r2 in range(2) for h in range(8)]
            i2 = np.vstack([K2[w[:3]][w[3]] for w in W2]) / np.sqrt(2)
            T = [tr(*w) for w in W2]
            ok2 = np.array(rep([x[0] and all(p in t1 for p in x[1]) for x in T]))
            for tb2, s in fill(
                K1[r1][cm] @ r @ K1[r1][cm].conj().T / 3, i2, ok2, rep([x[2] for x in T]), 2, 1, z / 2
            ).items():
                t2 = dict(tb2)
                wt = np.real(np.diag(i2 @ s @ i2.conj().T))
                fu = ok2 & np.array(rep([all(p in t2 for p in x[2]) for x in T]))
                df = np.array(
                    rep(
                        [
                            any(t1.get(p) != u for p, u in x[1].items()) or any(t2.get(p) != u for p, u in x[2].items())
                            for x in T
                        ]
                    )
                )
                full += wt @ fu
                ne += wt @ (fu & df)
                iop += np.real(np.trace(s)) * np.mean(
                    [acc[r1, r2, t2.get(r2, 0), t1.get((r1 + t2.get(r2, 0)) % 3, 0), t1.get(r2, 0)] for r2 in range(2)]
                )
    assert iop >= full - ne - 1e-9
    worst = max(worst, (b - full) / z)
    print(
        'prover',
        seed,
        'colliding' if coll else 'binding',
        'accepts %.3f; filled and accepted %.3f, differing %.3f; IOP accepts %.3f' % (b, full, ne, iop),
        flush=True,
    )
print('largest loss / zeta %.3f' % worst)
