# Sizes for labels released on inclusion (Section 6, Labels): the ring form with p = 2 and w = l, for worst-case noise.
from math import log2, ceil, factorial

# Largest log q for each log d, from Table 5.2 of Bossuat et al. (ePrint 2024/463), ternary secret, classical cost
# model.
CAP = {
    128: {12: 106, 13: 214, 14: 430, 15: 868, 16: 1747, 17: 3523},
    256: {12: 56, 13: 114, 14: 230, 15: 462, 16: 929, 17: 1866},
}
B = 21  # centered binomial noise from 42 coin tosses, deviation 3.24
n = 100 * 2 * 75 * 4096  # inputs per epoch at 100 transactions per second
up = lambda x, y: -(-x // y)


def fits(l, g, logd, logq, theta, a, logphi, kappa, layers):
    """q >= 2^(kappa+1) w E in exact integers. g = 0 is the ratchet. layers is 2 with the W layer and 1 without."""
    d = 1 << logd
    delta0 = theta * d << up(logq, theta) - 1
    beta = l * B * delta0**layers + B
    E = ((1 << logphi) + 1) * beta * (d * up(logq, a) << a - 1) ** (g - 1) if g else beta
    return 1 << logq >= (l * E) << kappa + 1


def best(level, g, layers):
    """The parameters with the smallest release key."""
    l = {128: 256, 256: 384}[level]
    kappa = 16 if g else level + 1
    found = None
    for logd, cap in CAP[level].items():
        for theta in range(layers + 1, 80):
            for a in range(1, 60) if g else [1]:
                for logq in range(40, cap + 1):
                    logm = logd + log2(up(logq, a))
                    logphi = ceil(level + 1 + logm) if g else 0  # 2m / Phi <= 2^-level
                    rough = 1 + kappa + log2(l * l * B) + layers * (log2(theta) + logd + up(logq, theta) - 1)
                    if g:
                        rough += logphi + (g - 1) * (logm + a - 1)
                    if logq >= rough and fits(l, g, logd, logq, theta, a, logphi, kappa, layers):
                        y = (up(logq, a) << logd) * logq / 8 if g else 0
                        key = (l * theta << logd) * logq / 8 + y
                        if not found or key < found['key']:
                            found = dict(
                                key=key, y=y, l=l, logd=logd, logq=logq, theta=theta, a=a, logphi=logphi, kappa=kappa
                            )
                        break
    return found


gap = 32 * (2 + 2 * ceil(log2(n)))  # two leaves and their paths
print(
    'inputs per epoch %.3g, epochs per year %.0f, bytes in a gap of an epoch tree %d'
    % (n, 365.25 * 86400 / (75 * 4096), gap)
)
for g in (2, 8, 32, 0):
    r, bare, high = best(128, g, 2), best(128, g, 1), best(256, g, 2)
    d, logq, theta, l = 1 << r['logd'], r['logq'], r['theta'], r['l']
    read = d * logq / 8 / (g or 1)
    print('chain, g = %d' % g if g else 'ratchet')
    print(
        '  log d %d, log q %d, theta %d' % (r['logd'], logq, theta)
        + (', base 2^%d, log Phi %d' % (r['a'], r['logphi']) if g else '')
    )
    print(
        '  release key %.0f MB; without the W layer %.0f MB; at 256 bits %.0f MB'
        % (r['key'] / 1e6, bare['key'] / 1e6, high['key'] / 1e6)
    )
    print(
        '  download of P %.0f MB; public reads per epoch of age %.0f kB, or %.0f gaps'
        % (r['y'] / 1e6, read / 1e3, read / gap)
    )
    print(
        '  keys written per epoch %.0f PB' % (n * r['key'] / 1e15)
        + ("; builder's state %.0f PB" % (2 * n * g * r['y'] / 1e15) if g else '')
    )
    if g:
        print('  last term of Theorem 4(c): Q_r 2^%d' % (2 - r['kappa'] - r['logphi']))
    # Form: one equation modulo q, with a range check on its noise, for each coordinate of the key.
    print('  Form: %.0f million equations modulo q' % (r['key'] * 8 / logq / 1e6))
    # The tree of an epoch has about n (l - log n) inner vertices. Each multiplies a row of theta ring elements by a
    # theta x theta matrix of digits. With q split into 60-bit limbs, charge a transform (d log d / 2 products)
    # and a pointwise product (d) for each entry of that matrix and each limb.
    vertices = n * (l - log2(n))
    print(
        '  tree: %.2g inner vertices, %.1g word multiplications per epoch'
        % (vertices, vertices * theta**2 * up(logq, 60) * d * (r['logd'] / 2 + 1))
    )
print('list of 2^12 or more entries at kappa = 16: 2^%.1f' % (-14 * 12 - log2(factorial(12))))
