# coin_widths.py: privacy bits without the KEM's terms, by the width of the wallet's random values.
# Each line starts with (cap on collision work, slowdown ct, 1 for the first stage or 0 for the second).
# base: the bound with no birthday terms. err() includes 2^-46.4, their value for 16 bytes at N_c = 2^40, so that is
# subtracted.
# Cr+l: r plan bytes and l locator bytes, under the page's charges (16 per plan or address, 1 per string, 2^10 per
# proved group, 8U per posted part).
# Lw: w bytes, with up to T plans and addresses in the birthday terms; LL: up to T groups and posted parts too.
# The rest take 30 bytes. g: lg of the charge per group; U: lg of the number of keys; two users: the doubled bound of
# Theorem B's corollary;
# keys u, c: 2^39 posted parts, each tried by 2^u accounts at 2^c; H: lg of the honest work, with fl the lg of the
# floor; unit c: 2^c honest work per unit of the attacker's.
import classical
from classical import *

cells = lambda f, prs: classical.cells(f, prs, 22, 0.0005)


def rows(j):
    cap, ct, nn = j
    k = {**C[cap], 'ct': ct, 'nonode': nn}
    mf.W = mf.wf(k.pop('Wb', 64))
    P = mf.mk(**k)
    P['lo'] = 1
    P['sg'] = k.get('sig', 60)
    ios = (3, 4, 5) if mf.W < 2.0**250 or nn else (0, 2, 4)
    prs = [mf.prep(P, a, io) for io in ios for a in ([8.0] if nn else [2.0 ** (-i / 4) for i in range(-4, 30)])]
    B = dict(P, xb=1)
    U = 2.0**30
    base = lambda A, pr, H=0, U=U: err(A, H, 0, B, pr, 1, U, 1, 0) - 2.0**-46.4
    lin = lambda T, g=10, s=4: T * 2.0**-g * (21 * 2.0**-128 + 2 * T * ct * 2.0**-256) + T * 2.0 ** (-128 - s)
    q = lambda T, r, l: T * T * (2.0 ** (-8 * r - 8) + 2.0 ** (-8 * l - 6))
    o = [('base', cells(base, prs))]
    for r, l in ((16, 16), (24, 24), (28, 28), (29, 29), (29, 30), (30, 29), (30, 30), (28, 29)):
        o.append(('C%d+%d' % (r, l), cells(lambda A, pr: base(A, pr) + lin(A) + q(A, r, l), prs)))
    for w in (24, 29, 30, 31):
        o.append(('L%d' % w, cells(lambda A, pr: base(A, pr) + lin(A) + 3 * A * A * 2.0 ** (-8 * w), prs)))
    o.append(('LL32', cells(lambda A, pr: base(A, pr) + lin(A, 0, 0) + 3 * A * A * 2.0**-256, prs)))
    for g in (8, 9):
        o.append(('g%d' % g, cells(lambda A, pr: base(A, pr) + lin(A, g) + q(A, 30, 30), prs)))
    for u in (88, 89, 90):
        o.append(('U%d' % u, cells(lambda A, pr: base(A, pr, 0, 2.0**u) + lin(A) + q(A, 30, 30), prs)))
    o.append(('U T/16', cells(lambda A, pr: base(A, pr, 0, A / 16) + lin(A) + q(A, 30, 30), prs)))
    o.append(('two users', cells(lambda A, pr: 2 * (base(A, pr) + lin(A) + q(A, 30, 30)), prs)))
    for u, c in ((56, 3), (57, 3), (44, 14.2), (45, 14.2)):
        o.append(
            (
                'keys%d c%g' % (u, c),
                cells(
                    lambda A, pr: base(A, pr, 2.0 ** (39 + u + c), 2.0**u)
                    + lin(A + 2.0 ** (39 + u + c))
                    + q(A + 2.0 ** (39 + u + c), 30, 30),
                    prs,
                ),
            )
        )
    for h in (72, 78, 83.2, 89, 98, 109.2):
        o.append(
            (
                'H%d fl%.1f' % (h, lg(min(base(1.0, pr, 2.0**h) + lin(2.0**h) + q(2.0**h, 30, 30) for pr in prs))),
                cells(lambda A, pr: base(A, pr, 2.0**h) + lin(A + 2.0**h) + q(A + 2.0**h, 30, 30), prs),
            )
        )
    for c in (7, 25):
        o.append(
            (
                'unit c%d' % c,
                cells(lambda A, pr: base(A, pr, A * 2.0**c) + lin(A * 2.0**c) + q(A * 2.0**c, 30, 30), prs),
            )
        )
    return j, o


if __name__ == '__main__':
    with mp.Pool(int(os.environ.get('JOBS', 1))) as p:
        for j, o in p.imap(rows, [(cap, ct, nn) for nn in (1, 0) for cap in (240, 255) for ct in (1, 4)]):
            print(j, ' | '.join('%s %.3f;%.3f' % (l, *v) for l, v in o), flush=True)
