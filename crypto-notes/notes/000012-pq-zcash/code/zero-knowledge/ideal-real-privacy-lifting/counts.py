# Call counts, search costs and terms of the privacy bound. All large figures are printed as log2.
from inspect import signature
from math import log2, ceil, e as E

W = 32  # bytes in a word; integers take 8
lg = log2


def add(*x):  # log2 of a sum, given the log2 of its terms
    m = max(x)
    return m + lg(sum(2.0 ** (y - m) for y in x))


blocks = lambda b: ceil(b / 64)  # BLAKE3 compressions for b bytes of arguments

# Bytes of arguments for each tag (Appendix B). The tag itself takes no room in the block.
ARG = dict(
    pk=2 * W,
    cm=3 * W + 8,
    pad=3 * W + 8,
    mk=3 * W,
    nf=W + 8,
    sp=2 * W,
    ou=3 * W + 8,
    rk=2 * W,
    fb=2 * W,
    fm=W + 16,
    fcw=2 * W,
    cg=W + 8,
    fee=2 * W + 24,
    af=2 * W,
    ch=16 * W,
    list=W + 2,
    wd=W,
    wdkeyed=2 * W,
)


def cost(tags):
    return len(tags), sum(blocks(ARG[t]) for t in tags)


print('== Calls in the search on the site (F)')
word = 'fb fm fcw cg cm fee ch list wd'.split()


def site(word):
    (wc, wb), (cc, cb) = cost(word), cost(['ch'])
    return dict(entry=(3 * wc + cc, 3 * wb + cb), try_a=(cc, cb), try_b=(2 * wc + cc, 2 * wb + cb))


S, SF = site(word), site(word + ['af'])
print('word of a valueless payment:', ' '.join(word), '= %d calls, %d compressions' % cost(word))
for name, s in (('Close alone', S), ('Close fused with an approval', SF)):
    print(name + ':', ', '.join('%s %d calls (%d compressions)' % (k, *v) for k, v in s.items()))

print('== Compressions in proving one entry, with the mergeable 128 kB proof')
# columns, bytes, ground bits
levels = [(63 * 2**14, 8 * (55 + 8), 21), (44 * 2**13, 24 * 2**4, 18), (33 * 2**13, 24 * 2**3, 18)]
step = sum(n * (blocks(b) + 1) + 2**g for n, b, g in levels) + 2**13
steps = 3 * 3 + 2 + 1  # signature, closing step and mask for each word; two Gathers; Keep
print('one step %.1f, %d steps %.1f, allowed 30' % (lg(step), steps, lg(step * steps)))
PROOF = 30


def time(entry, tr, rho, NN, J):  # the least entry*N + tr*rho*N' for this N*N', plus J proofs
    return add(1 + (lg(entry * tr) + rho + NN) / 2, J + PROOF)


def draws(entry, tr, rho, NN, J):  # draws in the runs that define eps' and eps''
    return 1 + (lg(entry / tr) + NN - rho) / 4, 1 + (NN - J) / 2


rep = lambda m, n: 2 * m - 1 - n  # ideal chance of a repeat among 2^m draws
ex = lambda x: -(2.0**x) * lg(E)  # log2 exp(-2^x)


def case_a(Z=40, rho=30, NN=265, J=117, n=256, key=256, s=S, u=0):
    en, tr = s['entry'][u], s['try_a'][u]
    T = time(en, tr, rho, NN, J)
    m1, m2 = draws(en, tr, rho, NN, J)
    t = dict(
        prf=1 + Z + T - key, miss=1 + rho + add(lg(5) + rep(m1, n), ex(NN - n - 2)), stop=1 + lg(5) + rho + rep(m2, n)
    )
    return T, (m1, m2), t


def case_b(Z=40, rho=30, sig=34, tau=-67, NN=331, J=152, j=67, P3=-100, hops=19, key=256, s=S, u=0, eta=-102):
    en, tr = s['entry'][u], s['try_b'][u]
    n = 256
    T = add(time(en, tr, rho, NN, J), j + PROOF + 20)
    m1, m2 = draws(en, tr, rho, NN, J)  # 2^20 epochs
    t = dict(
        prf=1 + Z + T - key,
        light=3 + sig + tau,
        hops=1 + sig + lg(hops) + T - key,
        miss=1 + sig + add(lg(5) + rep(m1, n), ex(tau + NN - n - 1)),
        stop=1 + lg(5) + rho + rep(m2, n),
        hide=1 + sig + lg(3) + eta,
        j=add(2 + sig - j, 1 + j + P3),
    )
    return T, (m1, m2), t


def show(name, r):
    T, m, t = r
    print(
        '%s: T %.1f, draws %.1f and %.1f, share %.1f | ' % (name, T, *m, add(*t.values()))
        + ' '.join('%s %.1f' % x for x in t.items())
    )


print('== The search at 2^30 uploads and 2^40 keys (T in calls; the terms are those of the advantage)')
K = dict(sig=30, tau=-65, NN=328, J=154, j=66, hops=4)
chosen = lambda f, *k: ', '.join('%s %d' % (x, signature(f).parameters[x].default) for x in k)
print(
    'chosen: (a) %s; (b) %s; keyed word tau %d, NN %d, J %d, j %d'
    % (chosen(case_a, 'NN', 'J'), chosen(case_b, 'tau', 'NN', 'J', 'j'), K['tau'], K['NN'], K['J'], K['j'])
)
show('Theorem 3(a)', case_a())
show('Theorem 3(b)', case_b())
show('keyed word', case_b(**K))


def remark(NN, rho=30, n=256):  # case (a) with the miss bounded as in the Remark on one random layer
    T, m, t = case_a(NN=NN)
    N = (NN + rho + lg(S['try_a'][0] / S['entry'][0])) / 2
    t['miss'] = 1 + add(lg(5) + rep(1 + N / 2, n), rho + add(lg(5) + rep(m[0], n), N - n - 1, ex(NN - n - 5)))
    return T, m, t


for NN in (265, 266, 267, 268):
    show('Remark, NN %d' % NN, remark(NN))
print('T / sqrt(rho) in case (a): %.1f' % (case_a()[0] - 15))
t = case_b()[2]
print('case (b) without the terms in j: %.1f' % add(*(v for k, v in t.items() if k != 'j')))
show('3(b) at P3 = 2^-95, j = 2^65', case_b(P3=-95, j=65))
for name, (T, m, t) in (('(a)', case_a()), ('(b)', case_b())):
    print(
        "case %s: 10 rho eps'' meets the share at eps'' %.1f, for %.1f draws, where the ideal value is %.1f"
        % (name, add(*t.values()) - lg(10) - 30, m[1], rep(m[1], 256))
    )
for name, s, u in (('fused', SF, 0), ('in compressions', S, 1), ('fused, in compressions', SF, 1)):
    print(
        '%s: T %.1f (a), %.1f (b), %.1f (keyed word)'
        % (name, case_a(s=s, u=u)[0], case_b(s=s, u=u)[0], case_b(s=s, u=u, **K)[0])
    )
print('Keccak claim T^2/2^513 in 2Z eps_S: %.1f' % (41 + 2 * case_b(**K)[0] - 513))


def best_b(key=256, **kw):  # retune tau, N*N', J and j for the least share
    out = []
    for tau in range(-90, -20):
        for d in (5, 6, 7, 8):
            NN = 257 + d - tau
            for J in range(100, 180, 2):
                j = round((1 + kw.get('sig', 34) - kw.get('P3', -100)) / 2)
                r = case_b(tau=tau, NN=NN, J=J, j=j, key=key, **kw)
                out.append((add(*r[2].values()), tau, NN, J, r[0]))
    return min(out)


def best_a(**kw):
    n = kw.get('n', 256)
    return min(
        (add(*case_a(NN=n + d, J=J, **kw)[2].values()), n + d, J, case_a(NN=n + d, J=J, **kw)[0])
        for d in (7, 8, 9)
        for J in range(60, 200)
    )


print('== The least strength of the PRFs at which the share is below 1')
print('case (a), parameters as above: %.1f' % (256 + add(*case_a()[2].values())))
k = next(k / 10 for k in range(2000, 2560, 5) if best_b(key=k / 10)[0] < 0)
print('case (b), retuned: %.1f, with share %.1f, tau %d, NN %d, J %d, T %.1f' % (k, *best_b(key=k)))
show('tau -39, NN 301, J 110, strength 213', case_b(tau=-39, NN=301, J=110, key=213))

print('== Digest length n against privacy and supply, case (a), keys of 256 bits')
for n in (192, 210, 224, 256, 320, 384):
    sh, NN, J, T = best_a(n=n)
    mint = time(*[S[k][0] for k in ('entry', 'try_a')], 0, n + 9, 12)
    print(
        'n %d: formula %.0f, best share %.1f (NN %d, J %d, T %.1f), one mint %.1f, sum %.1f'
        % (n, n / 2 - 192, sh, NN, J, T, mint, mint - min(sh, 0))
    )

print('== Larger ledgers')
show('2^37 versions, 2^47 keys, (a)', case_a(Z=47, rho=37, J=121))
print(
    '2^37 versions, 2^47 keys, (b): share %.1f, tau %d, NN %d, J %d, T %.1f' % best_b(Z=47, rho=37, sig=41, eta=-98.5)
)
print(
    '2^30 versions of 4,095 actions (2^13 members, 2^15 keys and words each), (b): share %.1f, tau %d, NN %d, J %d, T %.1f'
    % best_b(Z=45, sig=43)
)

print('== Simulation rules, attacker of 2^80 calls')
A, Z = 80, 40
print('2 Z eps: %.1f; Theorem 5, 2 Z (eps + 3 eps + eps_c): %.1f' % (1 + Z + A - 256, 1 + Z + lg(5) + A - 256))
for b in (64, 128):
    print('%d bytes of advice, 2 Z sqrt(S T / 2^256): %.1f' % (b, 1 + Z + (lg(8 * b) + A - 256) / 2))
c = rep(A + 1, 256)
print(
    'collisions among 2^81 calls %.1f; 4 eps_c %.1f; 6 eps_c %.1f; written words, 6 q Z delta %.1f'
    % (c, c + 2, c + lg(6), lg(6) + A + Z - 256)
)
for name, n0 in (('81 kB', 48 * 2**13), ('128 kB', 63 * 2**14)):
    for a in (1, 8):
        eta = (30 + lg(a * (n0 + 1)) - 256 - 1) / 2
        print(
            '%s proof, %d attempts per release: delta_W %.1f, eta %.1f, 6 eta %.1f'
            % (name, a, lg(a * (n0 + 1)) - 256, eta, eta + lg(6))
        )
print('Theorem 5, 2 Z eps_c at the general eps_c: %.1f' % (1 + Z + c))
ROUND, SIG = 132, 152  # bits of the 128 kB proof's round error and of the default signer
print('extraction: one proof %d, 2 eps_E %d' % (A - ROUND, 1 + A - ROUND))
print('forgery at 2^81 calls: 2 Z eps_sig %d; one bound for all keys %d' % (1 + Z + A + 1 - SIG, 1 + A + 1 - SIG))
print(
    'T + 4 Q^2 for T: drawn constant at Q = 2^64, share %.1f; 4 Q^2 = T of case (a) at Q %.1f'
    % (1 + Z + add(A, 2 + 2 * 64) - 256, (case_a()[0] - 2) / 2)
)

print('== Keyed calls of the reference payment')
spend, out, fee = 'pk cm mk nf nf sp rk'.split(), 'ou rk cm pad'.split(), 'fb fm fcw cg cm'.split()
pay, appr = 2 * spend + 2 * out + fee, ['rk'] * 4 + ['fcw']
n, b = cost(pay + appr + ['wdkeyed'])
print('payment %d, approvals %d, word 1: %d calls, %d BLAKE3 blocks' % (len(pay), len(appr), n, b))
print('longest input with an 8-byte tag: %d bytes, rate 136' % (8 + max(ARG[t] for t in pay + appr)))
for name, r in (('SHAKE256', 24), ('TurboSHAKE256', 12)):
    print('%s, six rounds to a block: %d blocks, %d more' % (name, n * r // 6, n * r // 6 - b))
d = 24 // 6 - cost(['nf'])[1]
print('a closed epoch on SHAKE256: %d blocks more; 2 inputs of 18 epochs %d; 98 epochs %d' % (d, 36 * d, 98 * d))
