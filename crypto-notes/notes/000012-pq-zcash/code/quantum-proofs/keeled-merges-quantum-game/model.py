# Size model of a cover (Section E): the terms of Theorem 1, the shape of the cover's proof, and its keel.
from functools import lru_cache
from math import ceil, comb, isqrt, log, log2, sqrt
import itertools
from decoder_cost import bound, threshold as sudan

# zero bits in each round and in the round of the positions; cost of a clock step
G, G_KEEL, C = 22, 24, 3
# words of a block, those of its six Keccak rounds, and lanes of products
WORDS, KECCAK, LANES = 200, 176, 4
FIELD = 2**191  # challenges
PER_STEP = 16  # multiplications in GF(2^64) to a step
SHARE = dict(errors=0.3, read=0.01, node=0.09, digest=0.09)  # of the 1/2 in Theorem 1


def width(advantage, allowed):
    return next(w for w in range(100, 900) if advantage(2.0**-w) <= allowed)


# Lemma 6 of table-filling-extraction, for one time and for two
cubic = lambda t: lambda p: 2 * (t + 3) ** 3 * p
staged = lambda t1, t2: lambda p: (2 * (t1 + 2) ** 3 + 68 * (t2 + 1) ** 2) * p


def sponge(t1, t2, p, pc=2.0**-512):
    """Theorem M(a) and the first bound of M(b) of sponge-collapsing-bound: collisions in the whole time, and the collapsing gap."""
    t = t1 + t2
    nu = 7 * (t + 1) ** 1.5 * 2.0**-800
    a = lambda x: sqrt(1.34 * (p + pc)) * (x + 1) ** 1.5
    u = 1.74 * ((t2 + 1) * sqrt(p) + 2 / 3 * ((t + 2) ** 1.5 - t1**1.5) * sqrt(pc))
    return (a(t) + nu) ** 2, a(t1) ** 2 + 6 * a(t1) * u + 3 * u * u + 7 * nu


def theorem1(q, T, b, r, total, openings, k, c=C):
    p = 2.0**-G
    Q = (sqrt(min(1, 2 * sqrt(p)) * (q - q * q / 2 / T)) + sqrt(r * p)) ** 2
    kappa, Phi = (2 * q + r) * p / T / Q, T * T * (sqrt(5.02 * Q / b) + 1.16 * sqrt(r)) ** 2 + 1000 * r
    L = sqrt((2 + 0.5 * log(r)) * Phi)
    tL = c * (4 * T + L)
    J = ceil(log(8 * r * openings) / log(1.25))
    K = 1550 * r * (r + 1) * J * J * total
    return dict(
        Phi=Phi,
        L=L,
        tL=tL,
        J=J,
        K=K,
        loss=17 * kappa * Phi,
        errors=SHARE['errors'] / (17 * kappa * Phi),
        n=ceil(2 * log2(16 * r * (T + L) / SHARE['read'])),
        # the bound on cl also bounds cr
        node=width(cubic(K * tL), SHARE['node'] * b / (J * r * k / 2 + 1)),
        digest=width(staged(2 * c * T, tL), SHARE['digest'] * 3 * b / (4 * r)),
    )


calls = lambda words: ceil((words + 1) / 17)  # 17 words to a call, one of them for the tag and padding


def level(t, d, m, mu):
    """(n, D, A, list size) for t strata of 2^d positions and rows of 2^m entries."""
    n, D = t << d, 2**m - 1
    A = isqrt((2 * mu + 1) ** 2 * n * D) // (2 * mu) + 1
    return n, D, A, n * (A - D) // (A * A - n * D)


@lru_cache(None)
def fit(m, k, d, later, bits, most):
    """The fewest openings, at a multiplicity up to most, at which both rounds of a matrix have errors below 2^-bits."""
    for t in range(24, 100):
        for mu in (x for x in (5, 10, 30, 100) if x <= most):
            n, D, A, L = level(t, d, m, mu)
            if 2 * D >= n or A >= n:
                continue
            # part 2 of the agreement theorem
            fold = (8 / 3 * (2**k - 1) * n * n / D * (mu + 0.5) ** 3 + (2 ** (k + 1) - 1) * L) / FIELD
            query = later * (((A - 1) / n) ** t + t / FIELD)
            if query <= 2.0**-bits and fold <= 2.0 ** -(bits + 3):
                return dict(k=k, d=d, t=t, mu=mu, n=n, m=m, L=L, error=fold + query)


@lru_cache(None)
def shape(nb, e):
    """The proof for 2^nb blocks with the fewest hash calls in Check: errors summing to at most e, a first rate of at least 1/28,
    and each later codeword at most half as long as the one before."""
    best = None
    for k0, s, later in itertools.product((5, 6, 7, 8), (2, 3), (1, 2, 3)):
        rows, m0, bits = ceil(WORDS / 2 ** (8 - k0)), nb + 8 - k0, round(-log2(e / (later + 1) / 1.2), 1)
        first = (nb - 2) // s if s == 3 else nb // 2 - 1
        pieces = [first] + [(nb - first + i) // (s - 1) for i in range(s - 1)]
        for ks in itertools.product((3, 4, 5, 6), repeat=later):
            last = m0 - sum(ks)
            if not 6 <= last <= 10:
                continue
            options, m = [(0, [], 1)], last
            for i, k in enumerate(reversed((k0,) + ks)):
                top, grown = i == later, []
                width_ = rows if top else 3 << k
                for d, most, (cost, lv, L) in itertools.product(
                    range(m - 3, m + (1 if top else 3)), (10, 30, 100), options
                ):
                    f = fit(m, k, d, L, bits, most)
                    if not f or (top and f['n'] > 28 << m) or (lv and lv[0]['n'] * lv[0]['w'] > f['n'] * width_ / 2):
                        continue
                    grown.append(
                        (cost + f['t'] * (calls(width_) + d) + calls(8 * f['t']), [dict(f, w=width_)] + lv, f['L'])
                    )
                keep = {}
                for x in sorted(grown, key=lambda x: x[0]):
                    keep.setdefault((x[1][0]['d'], x[1][0]['mu']), x)
                options, m = list(keep.values()), m + k
            if not options:
                continue
            cost, lv, L0 = min(options, key=lambda x: x[0])
            messages = (
                [65, 128, 5 << (pieces[0] + 1)]
                + [2 << x for x in pieces[1:]]
                + [192 + 2 * LANES, rows + 2**k0]
                + [2 << k for k in ks]
                + [2**last]
            )
            cost += sum(calls(3 * x + 8) for x in messages) + len(lv)
            # for one candidate, below 2^11 public equations
            front = ((LANES + 1) * 2 ** (nb + 2) + 2 * 127 + sum(2 << x for x in pieces) + 2**12 + 68) / FIELD
            error = L0 * front + comb(L0, 2) * (rows + 2**m0) / FIELD + sum(x['error'] for x in lv)
            if error <= e and (not best or cost < best['calls']):
                best = dict(
                    nb=nb,
                    rows=rows,
                    pieces=pieces,
                    lv=lv,
                    last=last,
                    messages=messages,
                    calls=cost,
                    r=len(messages) + len(lv),
                    error=error,
                    front=front,
                    bytes=8 * sum(x['t'] * (x['w'] + 8 * x['d'] + 8) for x in lv) + 24 * sum(messages),
                )
    return best


def cover(f, nb, rate, l, depth, errors, n, digest):
    """A cover of f covers like itself, in 2^nb blocks, with a keel of the given rate, degree l and siblings on a path.
    The error allowed is split evenly. Returns None if the checks of the children do not fit."""
    s = shape(nb, errors / 2)
    nB, dB = ceil(n / 8), ceil(digest / 8)
    cap, t = 2**12, 40
    for _ in range(40):
        record = (
            32 * f
            + s['r'] * (dB + 4 + 96)
            + t * (32 + nB)
            + 24 * (2 ** s['last'] + 1)
            + 8 * sum(x['t'] for x in s['lv'])
            + 8 * t * ceil(log2(cap / t + 1))
        )
        body = s['bytes'] + cap * nB
        B = f * (body + record)
        k = ceil(B / 32)
        alpha = sudan(k * rate, k, l) / (k * rate)
        t = ceil((-log2(errors / 2) - (G_KEEL - G)) / -log2(alpha))
        new = t * ceil(k * rate / 2**depth / t)
        if new == cap or new > 2**15:
            break
        cap = new
    length = cap << depth
    A = sudan(length, k, l)
    child = s['calls'] + ceil(cap * nB / 136) + ceil(record / 136)
    nodes = sum(x['t'] * x['d'] for x in s['lv'])
    products = (
        2 * sum(s['messages'])
        + 189
        + sum(x['t'] * ((x['w'] if i == 0 else x['w'] // 3) + 2) + 2 ** x['k'] for i, x in enumerate(s['lv']))
    )
    spare = 3 * products + 10 * nodes + 4 * cap
    if (
        new > 2**15
        or 2 * f * child > 2**nb
        or f * spare > (WORDS - KECCAK) << nb
        or f * (products + 2 * cap) > 3 * LANES << nb
    ):
        return None
    return dict(
        f=f,
        shape=s,
        t=t,
        cap=cap,
        depth=depth,
        length=length,
        k=k,
        l=l,
        alpha=A / length,
        B=B,
        body=body,
        record=record,
        child=child,
        spare=f * spare / ((WORDS - KECCAK) << nb),
        products=products,
        public=t * (32 + depth * nB) + s['r'] * (dB + 4) + 4 * f,
        list=length * (A - k + 1) // (A * A - length * (k - 1)),
        decode=4 * sum(bound(length, k, l)),
        sum=s['error'] + (A / length) ** t / 2 ** (G_KEEL - G),
    )


def seal_steps(nb, f, per_step):
    """Steps to decode the seal of one cover: rate 1/4, 58 products an encoded element, three to one in GF(2^192), and 9 for a fold."""
    return 4 * 1.25 * 2 ** (nb + 8) / f * (3 * 58 + 9 + 1) / per_step


def budget(v, b=0.25, years=1, covers=None, c=C, per_step=PER_STEP):
    """q', T and T' for a chain whose covers are all like v, and the terms of Theorem 1 there."""
    s = v['shape']
    base = 2**40.5 * years
    covers = covers or 2**51.5 * years / v['B']
    tries = (s['r'] - 1) * 2**G + 2**G_KEEL
    kV = covers * (s['r'] + v['t'] * (v['depth'] + 1) + 2**14) + base * 2**5  # with a seal for each cover
    # 2^26.2 for making the seal
    q = 2**60 + base * 2**13 + covers * (1.01 * tries + 2 * v['length'] + 2**26.2) + 2 * kV
    T = 2**60 + base * 2**22.2 + covers * (2.02 * tries + 2 * v['length'] + 2 ** (s['nb'] + 13) + 2**27)
    view = 2 * q + covers * (2 * v['length'] + v['decode'] / per_step + v['list'] * 2 ** s['nb'])
    top, ver = covers * seal_steps(s['nb'], v['f'], per_step), kV + covers * 2 ** (s['nb'] + 9)
    T1 = T + 2 * (ver + top + view)
    w = theorem1(
        q,
        T1,
        b,
        s['r'],
        sum(x['n'] for x in s['lv']),
        max(x['t'] for x in s['lv']),
        max(x['d'] for x in s['lv']) + 1,
        c,
    )
    return dict(
        w,
        covers=covers,
        q=q,
        T=T,
        T1=T1,
        view=view,
        top=top,
        ver=ver,
        decode=covers * v['decode'] / per_step,
        tries=tries,
    )


def design(f, nb, rate, l, start=113, **kw):
    """The cover with the shortest keel paths that fits in 2^nb blocks and meets Theorem 1 at its own budget.
    The error allowed starts at 2^-start and falls by half a bit at a time."""
    for depth in range(3, 20):
        errors, n, digest = 2**-start, 208, 208
        while True:
            v = cover(f, nb, rate, l, depth, errors, n, digest)
            if not v:
                break
            w = budget(v, **kw)
            if v['sum'] <= w['errors'] and w['n'] <= n and w['digest'] <= digest:
                return v, w, n, digest
            if v['sum'] > w['errors']:
                errors /= 2**0.5
            n, digest = max(n, 8 * ceil(w['n'] / 8)), max(digest, 8 * ceil(w['digest'] / 8))
