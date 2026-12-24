#!/usr/bin/env python3
"""For each check of Verify, a signature that fails that check alone: both verifiers reject it, and the device's verifier accepts it once the check is cut out."""
from multiprocessing import Pool
from device import *
CUTS = {'norm': ('norm() > (i64)BN * BN || ', ''), 'j': ('j >= NL || ', ''), 'challenge': ('if (!differ(c, S->c, D)) return 1; }\n  return 0;', '}\n  return 1;'),
        'tau': ('return !r && !a[0] && len == 1;', 'return 1;')}


def without(i, h, cut):
    text, d = open('scheme.h').read(), 'build/cut_%s%d_%s' % (cut, i, h)
    assert text.count(CUTS[cut][0]) == 1
    os.makedirs(d, exist_ok=True)
    open(d + '/scheme.h', 'w').write(text.replace(*CUTS[cut]))
    open(d + '/verifier.c', 'w').write(open('verifier.c').read())
    return firmware(i, h, flags='-I.', name='_cut_' + cut, main=d + '/verifier.c')


def craft(S, R, r, mu, j=0, turn=0):
    """A signature with s = 0 from a narrow nonce, for query j, with the challenge times x^turn."""
    b = S.b
    y1 = np.array([round(R.gauss(0, 2 ** b.zbits)) for _ in range(b.m1)])
    u = (S.A @ y1 - b.bp) % b.q
    near = S.context(u)[0]
    w = near % b.J
    c = S.dense([v + turn for v in S.H(w, mu, j, {})])
    Z = np.concatenate([y1, b.rep(near) - u]) + S.times(c, r)
    return S.encode(j, c, Z[:b.m1], w, (b.rep(w) - Z[b.m1:]) % b.q)[0]


def long(S, R, r, mu):
    """The first response of the output signer that is too long in norm and fits the bytes."""
    b, ck = S.b, R.randbytes(64)
    for n in range(10 ** 5):
        o = S.trial(None, ck, mu, n)
        if o:
            j, c, z, w = o
            Z = z + S.times(c, r)
            e = Z @ Z > b.B ** 2 and S.encode(j, c, Z[:b.m1], w, (b.rep(w) - Z[b.m1:]) % b.q)
            if e:
                return e[0]


def one(job):
    i, h = job
    S, R, v = Scheme(i, h), random.Random(i), firmware(i, h, name='_verifier', main='verifier.c')
    b, run = S.b, lambda e, tau, tag, m, sig: em.run(e, kit.request(1, bytes(32), aux=tag + m + tau + sig))['cnt'][0] == 0
    tag, m = R.randbytes(b.lam), R.randbytes(b.lam)
    while True:     # a key whose string plus J_r^n still fits the length
        _, r, t = S.rand(0, R.randbytes(64))
        tau = S.pack(t)
        top = b.Jr ** b.n + int.from_bytes(tau, 'little')
        if top < 256 ** b.taulen:
            break
    top = top.to_bytes(b.taulen, 'little')
    mu = lambda tau: S.X('T', S.X('R', tau), tag) + m
    cases = {'norm': (tau, long(S, R, r, mu(tau))), 'j': (tau, craft(S, R, r, mu(tau), j=b.NL)), 'challenge': (tau, craft(S, R, r, mu(tau), turn=1)), 'tau': (top, craft(S, R, r, mu(top)))}
    good = craft(S, R, r, mu(tau))
    out = ['%s %d %d' % (k, S.verify(a, tag, m, s) + run(v, a, tag, m, s), run(without(i, h, k), a, tag, m, s)) for k, (a, s) in cases.items()]
    return '%d %s | %d | %s | %s' % (i, h, S.verify(tau, tag, m, good) + run(v, tau, tag, m, good), ', '.join(out), 2 * b.hlo < b.J and 8 * b.raw == b.m1 * b.zbits)


if __name__ == '__main__':
    print('set hash | verifiers that accept an unspoiled signature | for each check: verifiers that accept, and the same for the device code without the check |')
    print('no two hints name one grid index, and the low bits fill their bytes')
    with Pool(4) as p:
        print(*p.map(one, [(i, h) for h in ('blake3', 'shake') for i in range(1, 7)], 1), sep='\n')
