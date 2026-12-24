# Evaluates Theorem L with Corollary 1, for the merge proofs and leaves of merging-cutting-proofs.
# A figure is log2 T at which the bound reaches the given error, to the nearest tenth.
# The queries, the items of a run and the time of the search for collisions are each bounded by T.
import os, sys
from itertools import product
from math import ceil, log2, prod

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/merge-bound'))
from merge_bound import PAY, eight, k1, six, wf

FIELD = 2.0**256
k2 = 182  # the largest word, packed by 256 bits
k = k1 * k2
N_INF, C_INF = 1 + 4 * k + 6 * (k1 + k2), 2 * k + 24 * (k1 + k2)  # Lemma A
DIMS = (k1, k2, k)
L = sum(leaf['cnt'] for leaf in PAY)
M = [leaf['v'] - leaf['t'] + leaf['v'] // (leaf['t'] + 1) for leaf in PAY]
A = [m / (leaf['err'] + 1) for m, leaf in zip(M, PAY)]


def blind(alpha):
    """n and zeta of Lemma 2, with two lines per dimension. Sharing alpha by square roots minimizes n."""
    n, zeta = 1, 0
    for dim in DIMS:
        lines, share = 2 * dim, dim**0.5 / sum(d**0.5 for d in DIMS)
        beta = lines / (lines - dim + 1)
        m = max(6, ceil(0.84 * beta / (share * alpha)) + 2)
        n += lines * m
        zeta += beta * m * (m - 1) / 2 / FIELD
    return n, zeta


def rungs(f, Delta, g, total):
    """nu_j and alpha_j for j = 0..g, with F = f and Delta * prod(alpha_j) = total. Section 9 shows total = 1/5."""
    nu = [f] + [f**j for j in range(1, g + 1)]
    x = (Delta / total * prod(nu[1:])) ** (1 / g)
    return nu, [1] + [n / x for n in nu[1:]]


def bound(T, nodes, digest, Delta, g, total):
    """The error for g rungs, then the times T + C + X_0 and X_L; g = 0 is the plain form, alpha * Delta = total."""
    W, Wp = wf(64), wf(digest)
    WR = Wp  # witnesses are searched for collisions of the truncated hash
    f = F = max(n['cb'] for n in nodes)
    cN = max((n['r'] + 1) / Wp + (n['t'] + 2) / W for n in nodes)
    cL = max((x['r'] + 1) / Wp + (1 + a) * (x['t'] + 2) / W for x, a in zip(PAY, A))
    delta = 2 * T * T / Wp

    def charge(x, i, a=0, stall=0):  # all T queries spent on round i of type x
        return (
            T
            * 2.0 ** -x['b'][i]
            * (2.0 ** -x['e'][i] + T / Wp + (i == 0) * (1 + a) * (x['l'] + 1) * T / W + (i == x['r'] - 1) * stall)
        )

    # Lemma 1(a) is applied to each of these three sums separately.
    Qo = T * max(2.0 ** -n['b'][1] for n in nodes)
    Lam = max(charge(n, i) for n in nodes for i in range(n['r']))
    leaves = max(charge(x, i, a, 2 * (x['v'] / x['l']) ** x['t']) for x, a in zip(PAY, A) for i in range(x['r']))

    per_X0 = 1 / Wp + 1 / WR  # error per unit of X_0, and per unit of C apart from p
    per_C = per_X0 + L * cL + (max(M) + 1) * L / WR
    fills = T * T * max(2.0 ** -x['b'][-1] * (m + 2) for x, m in zip(PAY, M))
    seal = T * 2.0**-120 + T * T * (2.0**-249 + 2.0**-255)
    rest = seal + 1.5 * T * T / 2.0**256 + T / Wp + (2 * T + fills) / WR + leaves + (1 + max(A)) * delta

    if g == 0:
        n, zeta = blind(total / Delta)
        C = f * Qo * n * T
        err = rest + per_C * C + (f * Lam + F * cN * C + delta + f * Qo * zeta) / (1 - total)
        return err, T + C, (max(M) + 1) * L * C + fills

    nu, alpha = rungs(f, Delta, g, total)
    if alpha[g] > 0.5:
        return float('inf'), 0, 0
    m = [ceil(220 * g * Delta * prod(alpha[:j])) for j in range(g + 1)]
    alpha_inf = [6.72 / (mj - 2) for mj in m]
    Theta = Delta * (prod(alpha) + sum(alpha_inf[j] * prod(alpha[:j]) for j in range(1, g + 1)))
    C = misses = 0
    for j in range(g, -1, -1):
        n, zeta = blind(alpha[j]) if j else (0, 0)
        sites, psi = nu[j] * Qo, m[j] ** 2 / FIELD
        V = nu[j] * Lam + (cN if j else F * cN) * C + delta
        slow = T * C_INF * (V + 6 * sites * psi)  # time per unit of H_j
        price = per_C * (1 - Theta) + F * cN if j else per_X0
        H = 1 + ceil((2.31 * sites / (slow * price)) ** 0.5)  # balances that time against eta_j
        X = T * sites * (n + N_INF) + slow * H
        miss = sites * (zeta + 2.31 / (H - 1) + 12 * psi)
        if j:
            C, misses = C + X, misses + miss
    p = (V + misses) / (1 - Theta)  # V, X and miss are now those of j = 0
    err = rest + per_C * C + per_X0 * X + (1 + alpha_inf[0] * Delta) * p + miss
    return err, T + C + X, (max(M) + 1) * L * C + fills


def optimum(nodes, digest, log_delta, ladder=True, goal=0.5):
    """log2 T, and the g and total that give it."""
    best = (0, 0, 0)
    for g, total in product(range(1, 14) if ladder else (0,), (0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9)):
        lo, hi = 1, 128
        while hi - lo > 0.001:
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if bound(2.0**mid, nodes, digest, 2.0**log_delta, g, total)[0] <= goal else (lo, mid)
        best = max(best, (lo, g, total))
    return best


def bits(nodes, digest, log_delta, ladder=True, goal=0.5):
    best = optimum(nodes, digest, log_delta, ladder, goal)
    return '%5.1f' % best[0] + (' (g = %d)' % best[1] if ladder else '')


def row(label, b2, *args, **kw):
    cells = [bits(nodes, digest, *args, **kw) for nodes in (six(b2), six(b2) + eight(b2)) for digest in (56, 62)]
    print(('%-36s' % label + ''.join('%-17s' % c for c in cells)).rstrip())


def times(nodes, log_delta, ladder):
    """log2 of the extractor's mean time at 62 bytes, for words and ports and with the witnesses."""
    log_t, g, total = optimum(nodes, 62, log_delta, ladder)
    _, words, witnesses = bound(2.0**log_t, nodes, 62, 2.0**log_delta, g, total)
    return log2(words), log2(words + witnesses)


if __name__ == '__main__':
    print('%-36s%-17s%-17s%-17s%s' % ('slots, digest bytes', '2, 56', '2, 62', '4, 56', '4, 62'))
    print('Section 10: b_2 = 18')
    for d in (13, 26, 40, 64, 80):
        row('  ladder, Delta = 2^%d' % d, 18, d)
    for d in (13, 26, 40):
        row('  plain form, Delta = 2^%d' % d, 18, d, ladder=False)
    cases = [(d, True) for d in (13, 26, 40, 64)] + [(d, False) for d in (13, 26, 40)]
    words, whole = zip(*(times(nodes, *case) for nodes in (six(18), six(18) + eight(18)) for case in cases))
    print('  log2 mean time of the extractor at 62 bytes, over these rows but Delta = 2^80:')
    print('    %.1f to %.1f for words and ports,' % (min(words), max(words)), end=' ')
    print('%.1f to %.1f with the witnesses' % (min(whole), max(whole)))
    print('Part III: b_2 = 20')
    row('  ladder, Delta = 2^46', 20, 46)
    row('  the same, error 2^-20', 20, 46, goal=2.0**-20)
    row('  the same, error 1/2, b_2 = 18', 18, 46)
    nu, alpha = rungs(2, 2.0**40, 7, 0.2)
    print('Section 9: two slots, Delta = 2^40, g = 7')
    print('  1/alpha_j:', ' '.join('%.0f' % (1 / a) for a in alpha[1:]))
    print(
        '  blind draws per fork point: ladder 2^%.1f, plain form 2^%.1f'
        % (log2(sum(n * blind(a)[0] for n, a in zip(nu[1:], alpha[1:]))), log2(2 * blind(0.9 / 2.0**40)[0]))
    )
