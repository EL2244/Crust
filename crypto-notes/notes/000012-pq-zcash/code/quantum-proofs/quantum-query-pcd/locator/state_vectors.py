# State vectors, m = 1, extended space C[N*] x (F+bot)^2; real oracle against Lam O Lam; identities for W (bad
# challenge), F (empty cell) and Theta.
# usage: p d; d = 3 is a control
import sys
from labels import *


def run(p, d):
    s = Model(p, 1, d)
    g = np.random.default_rng(7)
    om = np.exp(2j * np.pi / p)
    k = d - 1
    nc = p**k
    bas = np.array(
        [
            pad(x, d + 1)
            for x in [np.array([1, p - 1]), np.array([0, 1])]
            + [pmul(np.array([0, 1, p - 1]), np.array([0] * i + [1]), p) for i in range(k)]
        ]
    )
    allphi = np.array(list(itertools.product(range(p), repeat=d + 1)))
    co = allphi @ bas.T % p
    pw = p ** np.arange(k)[::-1]
    lift = {}
    for phi, c in zip(allphi, co):
        if c[0] == 0 and c[1] == 0:
            lift[int(c[2:] @ pw)] = phi
    Bc, rho = zip(*[s.full(lift[c]) for c in range(nc)])
    rho = np.array(rho)
    hv = np.append(np.arange(p), 0)
    ph = np.append(np.ones(p) / p**0.5, 0)
    a = ph.copy()
    a[p] = -1
    S = np.eye(p + 1) - np.outer(a, a)

    def Lam(K, x):  # x[...,c,h0,h1]
        x = x.copy()
        i = [c for c in range(nc) if 0 in K[c]]
        x[..., i, :, :] = np.einsum('ab,...cbj->...caj', S, x[..., i, :, :])
        i = [c for c in range(nc) if 1 in K[c]]
        x[..., i, :, :] = x[..., i, :, :] @ S
        return x

    def Bplus(J):
        return [
            s.loc(lift[c], [z for z in J if not s.iscube(z)])[0] | {z[0] for z in J if s.iscube(z)} for c in range(nc)
        ]

    def T(e, x, Bp=None):
        ce = bas @ e % p
        out = np.zeros_like(x)
        cs = np.array(list(itertools.product(range(p), repeat=k)))
        c2 = ((cs + ce[2:]) % p) @ pw
        be = (ce[:2] + rho[c2] - rho) % p
        if Bp is not None:
            be = be * np.array([[w in Bp[c] for w in (0, 1)] for c in range(nc)])
        out[..., c2, :, :] = x * om ** (
            be[:, 0, None, None] * hv[None, :, None] + be[:, 1, None, None] * hv[None, None, :]
        )
        return out

    comp = [{0, 1} - Bc[c] for c in range(nc)]
    Bp = {z: Bplus([(z,)]) for z in range(p)}
    K = {z: [Bp[z][c] - Bc[c] for c in range(nc)] for z in range(p)}
    Fy = om ** np.outer(np.arange(p), np.arange(p)) / p**0.5

    def qD(x, bad=False):  # x[z,y,c,h0,h1]
        x = np.einsum('ay,zy...->za...', Fy, x)
        o = np.zeros_like(x)
        for z in range(p):
            v = Lam(K[z], x[z])
            v = np.array([T(a_ * s.ev((z,)) % p, v[a_], Bp[z]) for a_ in range(p)])
            o[z] = v if bad else Lam(K[z], v)
        return np.einsum('ay,za...->zy...', Fy.conj(), o)

    fz = allphi @ np.array([s.ev((z,)) for z in range(p)]).T % p  # rows read as coefficient vectors of f

    def qR(x):
        o = np.zeros_like(x)
        for z in range(p):
            for y in range(p):
                o[z, (y + fz[:, z]) % p, np.arange(len(fz))] = x[z, y]
        return o

    ci = co[:, 2:] @ pw
    ps = (co[:, :2] + rho[ci]) % p

    def toD(x):
        sh = x.shape[:-1]
        y = np.fft.fftn(x.reshape(sh + (p,) * (d + 1)), axes=range(len(sh), len(sh) + d + 1), norm='ortho').reshape(
            sh + (-1,)
        )
        o = np.zeros(sh + (nc, p, p), complex)
        o[..., ci, ps[:, 0], ps[:, 1]] = y
        o = np.fft.ifft2(o, norm='ortho')
        e = np.zeros(sh + (nc, p + 1, p + 1), complex)
        e[..., :p, :p] = o
        return Lam(comp, e)

    nr = np.linalg.norm
    res = {}
    if p <= 5:
        dist = ctl = ent = 0
        for rep in range(3):
            xr = np.zeros((p, p, p ** (d + 1)), complex)
            xr[0, 0] = p ** (-(d + 1) / 2)
            xd = np.zeros((p, p, nc, p + 1, p + 1), complex)
            xd[0, 0, 0, p, p] = 1
            xb = xd.copy()
            for j in range(4):
                U = np.linalg.qr(g.normal(size=(p * p, p * p)) + 1j * g.normal(size=(p * p, p * p)))[0]
                ap = lambda x: (U @ x.reshape(p * p, -1)).reshape(x.shape)
                xr = qR(ap(xr))
                xd = qD(ap(xd))
                xb = qD(ap(xb), True)
                dist = max(dist, nr(toD(xr) - xd))
                if j == 0:
                    ent = max(ent, nr(xd[..., :p, :p]))
            ctl = max(ctl, nr(toD(xr) - xb))
        res.update(dist=dist, two_entries_after_one_query=ent, control_no_unload=ctl)
    rv = lambda: (lambda x: x / nr(x))(g.normal(size=(nc, p + 1, p + 1)) + 1j * g.normal(size=(nc, p + 1, p + 1)))
    com = lam = gid = wf = idem = 0
    for xi in (0, 1):
        for rep in range(4):
            u = int(g.integers(2, p))
            al, be_ = g.integers(0, p, 2)
            gf = g.integers(0, p, p) if rep % 2 else (al * np.arange(p) + be_) % p
            ind = np.zeros((p, p))
            ind[np.arange(p), gf] = 1
            cf = np.fft.fft2(ind) / p**2
            BJ = Bplus([(u,), (xi,)])
            KJ = [BJ[c] - Bc[c] for c in range(nc)]
            Wh = lambda x, R=None: sum(
                cf[i, j] * T((i * s.ev((u,)) + j * s.ev((xi,))) % p, x, R)
                for i in range(p)
                for j in range(p)
                if abs(cf[i, j]) > 1e-12
            )
            Wt = lambda x: Lam(comp, Wh(Lam(comp, x)))
            x = rv()
            z = int(g.integers(0, p))
            e = int(g.integers(1, p)) * s.ev((z,)) % p
            O = lambda x: Lam(K[z], T(e, Lam(K[z], x), Bp[z]))
            com = max(com, nr(Wt(O(x)) - O(Wt(x))))
            lam = max(lam, nr(Wt(x) - Lam(KJ, Wh(Lam(KJ, x), BJ))))
            idem = max(idem, nr(Wt(Wt(x)) - Wt(x)))
            Fm = np.zeros((nc, p + 1, p + 1))
            un = [c for c in range(nc) if xi not in Bc[c]]
            if xi:
                Fm[un, :, p] = 1
            else:
                Fm[un, p, :] = 1
            v = Fm * rv()
            for _ in range(25):
                v = Fm * Wt(v / nr(v))
            wf = max(wf, nr(v) * p)
            # Theta = A - Lam A Lam, A = [cell filled] P, splits into a transcript part and an empty-cell part on real
            # states; P = [other cell = 2] stands for the transcript
            Nm = np.ones((p + 1, p + 1))
            Pm = np.zeros((p + 1, p + 1))
            if xi:
                Nm[:, p] = 0
                Pm[2, :] = 1
            else:
                Nm[p, :] = 0
                Pm[:, 2] = 1
            x = rv()
            x[:, p, :] = 0
            x[:, :, p] = 0
            x = Lam(comp, x)
            Kz = K[z]
            K1 = [t - {xi} for t in Kz]
            ink = np.array([xi in t for t in Kz])[:, None, None]
            for P in (Pm, 1 - Pm):
                G = Nm * P * x - Lam(Kz, Nm * P * Lam(Kz, x))
                y = np.where(ink, 1, Nm) * x
                gid = max(gid, nr(G - (P * y - Lam(K1, P * Lam(K1, y))) + ink * (1 - Nm) * P * x))
    res.update(comm_W_O=com, W_is_LamWLam=lam, W_idempotent=idem, Theta_identity=gid, WF2_over_eps=wf)
    print('state p', p, 'd', d, {k: float('%.3g' % v) for k, v in res.items()}, flush=True)


if __name__ == '__main__':
    run(int(sys.argv[1]), int(sys.argv[2]))
