# Sizes of the tree scheme (Section 8), with binary gadgets and worst-case norms.
# The large modulus meets the correctness condition of Theorem 1(a) only, with K = 1,
# depth 0 and unit bounds, so its sizes are lower bounds for this way of choosing parameters.
from math import ceil, log2

BETA = 21
# Largest log q for each log k: ePrint 2024/463, Table 5.2, ternary secrets.
CAP = {128: {13: 214, 14: 430, 15: 868, 16: 1747, 17: 3523}, 256: {13: 114, 14: 230, 15: 462, 16: 929, 17: 1866}}


def large_modulus(d, logq):
    """L = log Q with Q/q = theta^(5(d+2)), where theta = 2v and v = 2L^2."""
    L = d
    for _ in range(30):
        L = ceil(5 * (d + 2) * log2(4 * L * L)) + logq
    return L


def moduli(J, ell, lam, k):
    """The least log q that meets the noise bounds of Section 4 (p = 2, w = ell), and its L."""
    logq = 1
    while True:
        gamma = k * logq
        L = large_modulus(2 * J * k * gamma * logq, logq)
        nu = (BETA + 1) * 2 * L**3 * logq + 2
        alpha = zeta = ell * gamma * BETA
        for j in range(1, J + 1):
            phi = 1 << ((alpha << lam) - 1).bit_length()
            zeta = (j + 1) * gamma * zeta + gamma * phi + nu
            alpha *= 2 * gamma
        if 2 ** (logq - 1) >= 2 ** (lam + 1) * ell * gamma * zeta:
            return logq, L
        logq += 1


for J, target, ell in ((4, 128, 256), (11, 128, 256), (11, 256, 384)):
    lam = target + 64
    for logk, cap in CAP[target].items():
        k = 2**logk
        logq, L = moduli(J, ell, lam, k)
        if logq <= cap:
            break
    else:
        raise ValueError('no dimension in the table fits')
    gamma, v = k * logq, 2 * L * L
    print(f'{2**(J + 1)} epochs (J = {J}), target {target}, ell = {ell}, lambda = {lam}')
    print(f'  probes {2 * J}, with lag {4 * J - 2}')
    print(f'  log k {logk}, log q {logq} (the table allows {cap})')
    print(f'  rows c_i {ell * gamma * logq / 8e9:.0f} GB, one digest {k * gamma * logq / 8e12:.0f} TB')
    print(
        f'  L 2^{log2(L):.1f}, one program commitment 2^{log2(v * L):.1f} bits,'
        f' z 2^{log2((2 * v)**2 * L * L):.1f} bits'
    )
