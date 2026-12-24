# Locator at individual degree d, on labels: cube shifts (L0), cosets of a step (L1), unlocated points (L2), and the
# compressed step.
# usage: p m d walks; d >= 4 is the claim, d = 3 and d = 2 are controls
import sys
from labels import *


def run(p, m, d, trials, seed):
    s = Model(p, m, d)
    r = random.Random(seed)
    st = dict(
        steps=0,
        load=0,
        unload=0,
        wd=0,
        L0=0,
        sub=0,
        coset=0,
        supp=0,
        lab=0,
        size=0,
        ent=0,
        L2n=0,
        L2bad=0,
        L2kn=0,
        L2kbad=0,
        Jload=0,
        Jsupp=0,
    )
    for trial in range(trials):
        ctx = (
            r.choice(s.cube),
            r.randrange(m),
            [r.choice([(0,), (1,), (2, 3), (2, 3), (0, 2), (0, 1, 4 % p)]) for _ in range(m)],
        )
        modes = r.choice(
            [
                ['rand'],
                ['edge'],
                ['line'],
                ['grid'],
                ['grid', 'cube'],
                ['edge', 'cube'],
                ['rand', 'edge', 'line', 'grid', 'cube'],
            ]
        )
        phi = np.zeros((d + 1,) * m, dtype=np.int64)
        hist = []
        tF = 0
        for j in range(r.randrange(2, 9)):
            if hist and r.random() < 0.25:
                z, a = r.choice(hist)
                a = (-a) % p
            else:
                z, a = s.point(r, r.choice(modes), ctx), r.randrange(1, p)
            hist.append((z, a))
            cu = s.iscube(z)
            tF += not cu
            ph2 = (phi + a * s.ev(z)) % p
            B, ps = s.full(phi)
            B2, ps2 = s.full(ph2)
            st['wd'] += s.loc(ph2, rnd=r)[2]
            if cu:
                Bp = B | {s.cube.index(z)}
                Bp2 = B2 | {s.cube.index(z)}
            else:
                Bp = s.loc(phi, [z])[0]
                Bp2 = s.loc(ph2, [z])[0]
            st['steps'] += 1
            st['coset'] += Bp != Bp2
            st['sub'] += not (B <= Bp and B2 <= Bp)
            st['load'] = max(st['load'], len(Bp - B))
            st['unload'] = max(st['unload'], len(Bp - B2))
            be = (ps2 - ps) % p
            st['supp'] += not set(np.flatnonzero(be)) <= Bp
            if tF:
                st['size'] = max(st['size'], len(B2) / tF)
            # L0: cube shift moves psi by beta, keeps B, keeps beta(c,e)
            b = [r.randrange(p) for _ in s.cube]
            sh = sum(x * s.ev(w) for x, w in zip(b, s.cube)) % p
            Bs, pss = s.full((phi + sh) % p)
            Bs2, pss2 = s.full((ph2 + sh) % p)
            st['L0'] += Bs != B or ((pss - ps - np.array(b)) % p).any() or ((pss2 - pss - be) % p).any()
            # Comp(phi+e) = Lam' O Lam Comp(phi) on cell Fourier labels (-1 = bot)
            comp = lambda BB, x: [(-1 if (w not in BB and x[w] == 0) else int(x[w])) for w in range(s.N)]
            sw = lambda K, x: [({0: -1, -1: 0}.get(y, y) if w in K else y) for w, y in enumerate(x)]
            x = sw(Bp - B, comp(B, ps))
            x = [(y if (y < 0 or w not in Bp) else (y + int(be[w])) % p) for w, y in enumerate(x)]
            x = sw(Bp - B2, x)
            st['lab'] += x != comp(B2, ps2)
            st['ent'] = max(st['ent'], sum(y >= 0 for y in x) / (j + 1))
            phi = ph2
            # L2 with random / structured J
            J = [s.point(r, r.choice(modes + ['line']), ctx) for _ in range(r.randrange(1, 4))]
            jj = sum(r.randrange(p) * s.ev(u) for u in J) % p
            RJ = s.R(J)
            B3, ps3 = s.full((phi + jj) % p)
            BJ = s.loc(phi, J)[0]
            st['Jload'] = max(st['Jload'], len(BJ - B2) / len(J))
            st['Jsupp'] += not (B3 <= BJ and set(np.flatnonzero((ps3 - ps2) % p)) <= BJ)
            for w in range(s.N):
                if w not in RJ | B2 | B3:
                    st['L2n'] += 1
                    st['L2bad'] += ps3[w] != ps2[w]
        # L2, adversarial: phi in <S>, phi+j in <S'>+cube*, j in <J>, solved by a kernel
        for _ in range(3):
            mo = r.choice([['line'], ['grid'], ['line', 'edge'], ['grid', 'line']])
            S = [s.point(r, r.choice(mo), ctx) for _ in range(r.randrange(1, 4))]
            S2 = [s.point(r, r.choice(mo), ctx) for _ in range(r.randrange(1, 4))]
            J = [s.point(r, r.choice(mo), ctx) for _ in range(r.randrange(1, 5))]
            RJ = s.R(J)
            pts = S + J + S2 + s.cube
            A = np.array([s.ev(u).reshape(-1) for u in pts])
            K = nullspace(A, p)
            if not K:
                continue
            k = sum(r.randrange(p) * q for q in K) % p
            f1 = (k[: len(S)] @ A[: len(S)] % p).reshape(phi.shape)
            f2 = (k[: len(S) + len(J)] @ A[: len(S) + len(J)] % p).reshape(phi.shape)
            if not ((f2 - f1) % p).any():
                continue
            B1, p1 = s.full(f1)
            B3, p3 = s.full(f2)
            for w in range(s.N):
                if w not in RJ | B1 | B3:
                    st['L2kn'] += 1
                    st['L2kbad'] += p1[w] != p3[w]
    print(
        'p',
        p,
        'm',
        m,
        'd',
        d,
        {k: (round(float(v), 2) if isinstance(v, float) else int(v)) for k, v in st.items()},
        flush=True,
    )


if __name__ == '__main__':
    p, m, d, trials = sys.argv[1:5]
    run(int(p), int(m), int(d), int(trials), 1)
