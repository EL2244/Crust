# plans.py: privacy without the KEM's terms at N honest plans, with the birthday terms of Theorem B counted at N_c = 4N.
# Labels give lg N, then plan bytes + locator bytes. Each line starts with (cap on collision work, slowdown ct, 1 for
# the first stage or 0 for the second).
from classical import *
from honest_work import WORK

row = lambda f, prs: '%.2f;%.2f;%.1f' % (*cells(f, prs), lg(min(f(1.0, pr) for pr in prs)))


def rows(j):
    cap, ct, nn = j
    k = {**C[cap], 'ct': ct, 'nonode': nn}
    mf.W = mf.wf(k.pop('Wb', 64))
    P = mf.mk(**k)
    P['lo'] = 1
    P['sg'] = k.get('sig', 60)
    ios = (3, 4, 5) if mf.W < 2.0**250 or nn else (0, 2, 4)
    prs = [mf.prep(P, a, io) for io in ios for a in ([8.0] if nn else [2.0 ** (-i / 4) for i in range(-4, 30)])]
    o = []
    B = dict(P, xb=1)
    U = 2.0**30
    for n in (38, 51, 52, 61, 62, 64):
        N = 2.0**n
        H = 2.0 ** WORK['scan_low'] + N * 2.0 ** WORK['payment']
        lin = 21 * N * 2.0**-128 - 2.0**-46.4
        for lab, x in (('16+16', 1.5 * (4 * N) ** 2 * 2.0**-127), ('24+24', 1.5 * (4 * N) ** 2 * 2.0**-191 + 2.0**-81)):
            o.append('plans%d %s %s' % (n, lab, row(lambda A, pr: err(A, H, 0, B, pr, 1, U, 1, 0) + lin + x, prs)))
    return j, o


if __name__ == '__main__':
    with mp.Pool(int(os.environ.get('JOBS', 1))) as p:
        for j, o in p.imap(rows, [(cap, ct, nn) for cap in (240, 255) for ct in (1, 4) for nn in (1, 0)]):
            print(j, ' | '.join(o), flush=True)
