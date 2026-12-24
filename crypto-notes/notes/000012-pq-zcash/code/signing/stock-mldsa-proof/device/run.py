# Forms X and Y on the emulator, in the wallet shell and alone. Replies are compared with host.py and verified by
# OpenSSL. Millions of cycles.
from host import *
import random, openssl
from fit import fit
from multiprocessing import Pool

os.chdir(HERE)
sys.path.insert(0, HERE + '/../../../shared/device-shell')
import shell, wallet as w

RUNS = 300
SEED = bytes(range(32))
CHECKS = {(1, 0): 'verify, repeat the attempt', (2, 1): "the hash signer's checks", (3, 1): 'all checks'}


def good(a, lw, m, r, want):
    return (
        r == want and a.accepts(lw, m, r) and openssl.verify(10 * a.s.k + a.s.l, a.parts(r)[1], m, CTX, a.parts(r)[2])
    )


def whole(j):
    e, d, a, i = j
    q, m = d.payment(i)
    z = random.Random(i).randbytes(32)
    r = shell.run(e, q, SEED, noise=z)
    fl = em.image(e)[1]
    y = shell.symbols(e)
    want, n = a.reply(SEED, m, z, fl[-32:])
    return (
        good(a, d.tk, m, r['reply'], want),
        n,
        r['at'],
        r['flash'],
        y['_bss_end'] - y['_ram'] + r['cnt'][2],
        r['waits'],
    )


def alone(j):
    e, a, i = j
    R = random.Random(i)
    sd, m, z, im = (R.randbytes(32) for _ in range(4))
    r = em.run(e, a.request(1, sd, m, z, im))
    want, n = a.reply(sd, m, z, im)
    return (
        good(a, a.leaf_word(sd), m, r['out'][: len(want)], want),
        n,
        dict(r['marks']),
        r['flash'],
        r['ram'] + r['stack'],
    )


def started(j):  # eight enrollments, each with a signature on the word 0, and eight exports
    e, form, i = j
    sd = random.Random(i).randbytes(32)
    return sum(
        Account(form, chain=w.CHAINID, label=w.n(k)).reply(sd, w.Z, w.Z, w.Z)[1] for k in range(8)
    ) / 8, shell.restore(e, sd)


if __name__ == '__main__':
    os.environ['WS'] = '1'
    P = Pool(int(os.environ.get('PROCS', 4)))
    print('In the wallet shell: one approval of a default payment, mean (99th percentile)')
    for form, n in (('X', 87), ('Y', 87), ('X', 65), ('X', 44)):
        for (c, k), name in CHECKS.items():
            e = wallet(form, c, k, n)
            d = shell.Device(e, SEED)
            a = Account(form, n, chain=w.CHAINID)
            assert d.tk == a.leaf_word(SEED)
            R = P.map(whole, [(e, d, a, i) for i in range(RUNS)])
            m, p, b = fit([(x[1], x[2][99]) for x in R], n)
            # fmt: off
            print(
                'form %s ML-DSA-%d %-27s equal %d/%d, reply %d | %5.1f (%.1f), an attempt %.2f, before the screen %.1f | slow flash x%.2f | flash %d, RAM while signing %d'
                % (
                    form, n, name, sum(x[0] for x in R), RUNS, 32 + a.s.pk + a.s.sig, m, p, b, R[0][2][72] / 1e6,
                    R[0][5][1], R[0][3], max(x[4] for x in R),
                ),
                flush=True,
            )
            # fmt: on
        if n == 87:
            key = lambda kind, label: Account(form, chain=w.CHAINID, kind=kind, label=label).leaf_word(SEED)
            lb = b'\1' + bytes(30) + b'\7'
            got = [shell.Device(e, SEED, i).tk for i in (1, 2)] + [
                shell.run(e, w.ask(6, x, b'\0'), SEED)['reply'][32:64] for x in (b'\1' + bytes(31), lb)
            ]
            print(
                'form %s ML-DSA-87 leaf words of two more single and two shared accounts as host.py: %s, all different: %s'
                % (
                    form,
                    got == [key(0, w.n(1, 32)), key(0, w.n(2, 32)), key(1, w.n(1, 32)), key(1, lb)],
                    len({d.tk, *got}) == 5,
                ),
                flush=True,
            )
            print(
                'form %s ML-DSA-87 serving a host that has just started: %.0f'
                % (form, fit(P.map(started, [(e, form, i) for i in range(16)]), n)[0]),
                flush=True,
            )
    print('Alone: the leaf word, then the reply')
    for form in 'XY':
        a = Account(form, chain=bytes(range(32)), kind=1, label=b'\2' * 32)
        for c, more in ((1, ''), (2, ''), (3, ''), (1, '-DKEEP_T=0')):
            e = image(form, c, more=more)
            R = P.map(alone, [(e, a, i) for i in range(RUNS)])
            m, p, b = fit([(x[1], x[2][98]) for x in R], 87)
            print(
                'form %s check %d %-10s equal %d/%d | %5.1f (%.1f), leaf word %.1f | flash %d, RAM %d'
                % (form, c, more, sum(x[0] for x in R), RUNS, m, p, R[0][2][1] / 1e6, R[0][3], max(x[4] for x in R)),
                flush=True,
            )
    a = Account('X')
    r, _ = a.reply(SEED, SEED, SEED, SEED)
    lw = a.leaf_word(SEED)
    R = random.Random(1)
    bad = 0
    for _ in range(300):
        g = bytearray(r)
        g[R.randrange(len(g))] ^= 1 << R.randrange(8)
        bad += a.accepts(lw, SEED, bytes(g))
    print('replies with one bit changed that the host accepts: %d of 300' % bad)
