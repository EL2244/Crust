#!/usr/bin/env python3
"""Instructions, cycles and memory of the emulated device. Every signature is run whole, and its reply is compared with that of the host build.
usage: costs.py [signatures per build] [processes]"""
from multiprocessing import Pool
from device import *
N, PROCS = (int(sys.argv[j]) if len(sys.argv) > j else v for j, v in ((1, 5000), (2, 4)))
BUILDS = [(i, h) for h in ('blake3', 'shake') for i in range(1, 7)]
STEPS = (1, 2, 3, 4, 5, 10, 20, 21, 22, 30, 31, 50, 60)


def part(job):
    (i, h, e, x), first, n = job
    S, rows = Scheme(i, h), []
    for c in range(first, first + n):
        a, inp, v = case(S, c, x)
        r, o = em.run(e, inp), sp.run([x, 'run'], input=inp, capture_output=True).stdout.split()
        steps = [[b[1] - a[1] for a, b in zip(r['insns'], r['insns'][1:]) if a[0] == s] for s in STEPS]
        rows.append([dict(r['insns'])[98], dict(r['marks'])[98], r['cnt'][0] == 0 and r['out'][:r['cnt'][1]] == bytes.fromhex(o[-1].decode()), r['stack'], r['cnt'][1],
                     *map(int, o[2:9]), *map(sum, steps), *map(len, steps)])
    return rows


def verifier(i, h, x):
    S, e, m = Scheme(i, h), firmware(i, h, name='_verifier', main='verifier.c'), []
    for c in range(20):
        a, inp, (tau, tag, msg) = case(S, c, x)
        sig = unseal(S, a, bytes.fromhex(sp.run([x, 'run'], input=inp, capture_output=True).stdout.split()[-1].decode()))
        r = em.run(e, kit.request(1, bytes(32), aux=tag + msg + tau + sig))
        assert r['cnt'][0] == 0
        t = dict(r['insns'])
        m.append((t[98], dict(r['marks'])[98], t[2] - t[1]))
    return np.mean(m, 0) / 1e6


if __name__ == '__main__':
    made = [(i, h, firmware(i, h), host(i, h)) for i, h in BUILDS]
    em.run(made[0][2], b'')
    with Pool(PROCS) as p:
        res = p.map(part, [(m, f, min(50, N - f)) for m in made for f in range(0, N, 50)], 1)
    per, more, fits = len(res) // len(made), [], []
    print('set hash, replies equal to the host build, of %d | million instructions to sign: mean, standard error, median, 99th percentile | the same in cycles |' % N)
    print('bytes of static RAM, stack, flash, request, reply | Verify: million instructions, cycles, and instructions to unpack tau')
    for n, (i, h, e, x) in enumerate(made):
        R = np.array(sum(res[n * per:(n + 1) * per], []), float)
        _, fl, ram = em.image(e)
        st = lambda v: '%.2f %.2f %.2f %.2f' % (v.mean(), v.std() / len(v) ** .5, np.median(v), np.quantile(v, .99))
        print(i, h, int(R[:, 2].sum()), '|', st(R[:, 0] / 1e6), '|', st(R[:, 1] / 1e6), '|', ram, int(R[:, 3].max()), len(fl), len(case(Scheme(i, h), 0, x)[1]) - 136, int(R[0, 4]),
              '| %.2f %.2f %.2f' % tuple(verifier(i, h, x)))
        s = dict(zip(STEPS, zip(R[:, 12:25].sum(0), R[:, 25:].sum(0))))
        NL = build(i, h).NL
        more.append('%d %s | %.3f | %.3f %d | %.3f %.3f | %.3f %.3f %.3f %.3f %.3f | %.2f' % (
            i, h, s[10][0] / s[10][1] / 1e6, (s[20][0] + s[22][0]) / s[20][1] / 1e6, s[21][0] / s[21][1] / NL, s[30][0] / s[30][1] / 1e6, s[31][0] / s[31][1] / 1e6,
            *(sum(s[k][0] for k in ks) / N / 1e6 for ks in ((1,), (2, 3), (4, 5), (50,), (60,))), sum(s[k][0] for k in (1, 2, 3, 4, 5, 50, 60)) / N / 1e6))
    print('\nmillion instructions of each step: set hash | nonce, product and weight test | a list: fixed part, and instructions for each query | shift, encoding |')
    print('per signature: KeyGen, Rand and packing, tags and nonce key, Verify, encryption | their sum')
    print(*more, sep='\n')
