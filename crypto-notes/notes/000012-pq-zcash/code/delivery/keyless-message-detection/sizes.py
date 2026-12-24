# The scale of the construction (Section H): the recurrences of Lemma 7 with logarithms in place of the charge lambda.
# Sizes are far too large for floats, so every quantity x is held as lg x.
from math import ceil, log2


def add(*xs):  # lg of a sum, from the lg of each term
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


LAM, L = 128, 64
L1, W = 9 * L, LAM + 2 * L  # address bits L', output coordinates w
TAU = 12  # lg of the bits of an ASHE-FHE ciphertext
SYM = 12  # lg of the depth allowed for the leaf test and the PRF calls
DIM = 5  # lg of (lattice dimension / lg modulus)


def fix(f, x):  # fixed point of a slowly growing map
    for _ in range(200):
        x = f(x)
    return x


# lg lg Q for input length d and depth Delta: lg Q = (d+1)(Delta+5) lg omega, omega = t n, t = 4 n^2
def swap_modulus(d, delta):
    return fix(lambda Q: add(d, 0) + add(delta, log2(5)) + log2(2 + 3 * (DIM + 2 * Q)), 10.0)


def z_bits(Q):  # z has t^2 n = 16 n^5 entries of lg Q bits, n = K lg Q
    return 4 + 5 * (DIM + 2 * Q) + Q


# depth of an arithmetic step on two mu x mu matrices modulo q: lg of the input length
def step_small(q):
    return log2(1 + 2 * (DIM + 2 * q) + q)


def step_large(d, Q):  # the same on a list of d binary matrices of side v = 2 n^2
    return log2(d + 2 * (1 + 2 * (DIM + 2 * Q)))


def sizes(c):  # c: lg of the depth that one homomorphic gate costs
    Q1 = Q2 = 500.0
    d = 500.0
    for _ in range(100):
        big1, big2 = step_large(d, Q1), step_large(d, Q2)
        q, Dh, a = [], [], []
        for i in range(3):

            def depth(qi):
                # L steps of one product and two binary searches on strings of 3w bits; symmetric calls; pads
                if i == 0:
                    D = add(log2(L) + add(step_small(qi), log2(2 * (L + 1) * (1 + log2(3 * W)))), SYM, log2(3) + big2)
                else:  # Ev of the layer below, and for layer 2 the three steps of the swap
                    D = add(1 + Dh[-1] + a[-1], log2(3) + big1)
                return c + add(D, step_small(qi))

            def modulus(qi):  # error mu (L' mu)^Dhat, on top of q_0
                e = add(depth(qi), 1) + log2(log2(L1) + DIM + 2 * qi)
                return add(e, log2(L + 6)) if i == 0 else add(e, q[0])

            qi = fix(modulus, 20.0)
            q.append(qi)
            Dh.append(depth(qi))
            a.append(step_small(qi))
        J, terms = log2(2 * LAM + 1), []
        # digest of layer i: J tau matrices of kappa x mu entries; next layer's outputs: J tau (1 + mu lg q)
        for qi in q:
            terms.append(J + TAU + (DIM + qi) + (DIM + 2 * qi) + qi)
            J = J + TAU + add(0, DIM + 3 * qi)
        d = add(*terms)
        delta1 = add(Dh[0] + a[0], Dh[1] + a[1], log2(4) + big2)
        delta2 = add(add(delta1, log2(5)) + big1, Dh[2] + a[2])
        Q1, Q2 = swap_modulus(d, delta1), swap_modulus(d, delta2)
    return dict(q=q, d=d, Q1=Q1, Q2=Q2, a0=DIM + 2 * q[0] + log2(W), addr=z_bits(Q1), entry=z_bits(Q2))


for c in (0, 6, 10):
    s = sizes(c)
    print(
        'c 2^%d: lg lg q_i %s, lg d %.1f, lg lg Q_1 %.1f, lg lg Q_2 %.1f | lg bits: a_0 %.0f, address %.0f, entry %.0f'
        % (c, ' '.join('%.1f' % x for x in s['q']), s['d'], s['Q1'], s['Q2'], s['a0'], s['addr'], s['entry'])
    )
print('one swap, d = 128, depth 0: lg bits of z %.1f' % z_bits(swap_modulus(7, -60)))
print('probes in the shortest read at kbar = 64:', 2 * L + 2 * L * 64)

# what the table leaves out
s = sizes(0)
small = [2 ** step_small(x) for x in s['q']]
large = [2 ** step_large(s['d'], s[Q]) for Q in ('Q1', 'Q2')]
omega = [2 + 3 * (DIM + 2 * s[Q]) for Q in ('Q1', 'Q2')]
print(
    'c 2^0: lg S of small steps %.0f %.0f %.0f, of large steps %.0f %.0f, lg omega %.0f %.0f' % (*small, *large, *omega)
)
for e in (8, 2, 1.5):  # Build costs N^e, e = (1 + eps0)^3; p > L'^(2/eps0), degree bound p ceil(L'/lg p)
    eps0 = e ** (1 / 3) - 1
    p = 2 / eps0 * log2(L1)
    print('exponent %g: eps0 %.3f, lg p %.1f, lg of the degree bound %.1f' % (e, eps0, p, p + log2(ceil(L1 / p))))
for c in (0, 6):
    s = sizes(c)
    # level L-1: 2^(L-1) matrices a_0, then one tree of kappa x mu matrices per layer
    x2 = L - 1 + s['a0'] + sum((DIM + q) + (DIM + 2 * q) + q for q in s['q'])
    setup = 3 + 9 * (DIM + 2 * s['Q2'])  # (n v)^3 = 8 n^9 integers
    queries = log2(2 * L + 2 * L * 64) + s['a0']
    print(
        'c 2^%d: lg bits of x_2^+ %.1f, lg integers for M_g2 %.0f, lg queries %.1f, lg transactions scanned for as many bits %.1f'
        % (c, x2, setup, queries, queries - log2(8 * 1784))
    )
