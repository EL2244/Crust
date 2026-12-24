#!/usr/bin/env python3
"""The emulated device against the reference, byte for byte; altered requests; altered signatures."""
from multiprocessing import Pool
from device import *


def flip(x, R):
    x = bytearray(x)
    x[R.randrange(len(x))] ^= 1 << R.randrange(8)
    return bytes(x)


def one(job):
    i, h = job
    S, e, v, x, R = Scheme(i, h), firmware(i, h), firmware(i, h, name='_verifier', main='verifier.c'), host(i, h), random.Random(i)
    plain = [firmware(i, h, k, name='_other%d' % k, more=0) for k in (0, 255)]     # the C kernels; the rare path of a query, taken whenever its part runs out
    dev = lambda a, e=e: em.run(e, kit.request(1, a['seed'], a['fields'], a['rnd'], a['tables'], S.request(*(a[k] for k in 'id n index rs salt derived group'.split()))))
    both = lambda tau, tag, m, sig: S.verify(tau, tag, m, sig) + (em.run(v, kit.request(1, bytes(32), aux=tag + m + tau + sig))['cnt'][0] == 0)
    same = good = outs = refused = tried = 0
    for n in range(20):
        a, inp, pub = case(S, n, x if n else None)
        ref, r = S.sign(**a), em.run(e, inp)
        same += r['out'][:r['cnt'][1]] == ref and (n > 2 or all(dev(a, p)['out'] == r['out'] for p in plain))
        sig = unseal(S, a, ref)
        good += both(*pub, sig) == 2
    for n in range(3):
        rs, tag, m = R.randbytes(64), R.randbytes(S.b.lam), R.randbytes(S.b.lam)
        _, r, tau = S.rand(0, rs)
        outs += both(S.pack(tau), tag, m, S.sign_output(r, S.X('T', S.X('R', S.pack(tau)), tag) + m, R.randbytes(64))) == 2
    g = a['group']
    put = lambda n, f, val: dict(a, group=[t[:f] + (val,) + t[f + 1:] if j == n else t for j, t in enumerate(g)])
    bad = [dict(a, n=a['n'] + 1), dict(a, rs=flip(a['rs'], R)), dict(a, id=a['id'] + 1), dict(a, seed=flip(a['seed'], R)), dict(a, index=1), dict(a, index=2), dict(a, index=3),
           dict(a, group=g[:3]), dict(a, group=[g[1], g[0]] + g[2:]), dict(a, group=[g[0]] + g), put(2, 1, PAY), put(3, 1, CHANGE), put(1, 1, CHANGE)]
    bad += [put(n, 2, g[n][2] + 1) for n in range(4)] + [put(n, f, flip(g[n][f], R)) for n in range(4) for f in (3, 4, 5, 6) if (n, f) != (2, 4)]
    bad += [dict(a, derived=[flip(t, R) if j == n else t for j, t in enumerate(a['derived'])]) for n in range(4)]
    for q in bad:
        r = dev(q)
        refused += r['cnt'][0] > 0 and r['cnt'][1] == 0 and S.sign(**q) is None
    tau, tag, m = pub
    top = (S.b.Jr ** S.b.n + int.from_bytes(tau, 'little')).to_bytes(S.b.taulen + 1, 'little')
    forged = [(flip(tau, R), tag, m, sig) for _ in range(10)] + [(tau, flip(tag, R), m, sig), (tau, tag, flip(m, R), sig)] + [(tau, tag, m, flip(sig, R)) for _ in range(40)]
    raw, body = sig[:S.b.raw], sig[S.b.raw:].lstrip(b'\0')
    forged += [(tau, tag, m, raw + body.ljust(S.b.siglen - S.b.raw, b'\0')), (tau, tag, m, raw + flip(sig[S.b.raw:S.b.raw + 1], R) + sig[S.b.raw + 1:]), (tau, tag, m, sig[:-1] + flip(sig[-1:], R)),
               (tau, tag, m, bytes(S.b.siglen))] + [(top[:-1], tag, m, sig)] * (top[-1] == 0)
    forged = [f for f in forged if f != (tau, tag, m, sig)]
    kat = em.run(e, b'\2' + inp[1:])
    return '%d %s | %d %d %d | %d of %d | %d of %d | %s' % (i, h, same, good, outs, refused, len(bad), sum(both(*f) == 0 for f in forged), len(forged), kat['cnt'][0] == 0)


if __name__ == '__main__':
    print('set hash | of 20 requests: replies equal to the reference, signatures that both verifiers accept; of 3 outputs, accepted |')
    print('altered requests that both signers refuse | altered signatures, keys and messages that both verifiers reject | known answer')
    with Pool(4) as p:
        print(*p.map(one, [(i, h) for h in ('blake3', 'shake') for i in range(1, 7)], 1), sep='\n')
