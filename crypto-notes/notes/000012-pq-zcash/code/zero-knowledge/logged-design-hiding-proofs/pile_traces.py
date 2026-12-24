# Crafted blocks against the pile rules: verdict and events under all tests, and with the named tests dropped.
from pile_ledger import *

less = lambda *k: tuple(a for a in ALL if a not in k)
R = lambda y, st='live': (y['d1'], y['n'], idx(y['l']), st)


def padswap(fx):  # a pad goes to an entry, the real name to a pad sink; counts fit
    s = N(fx)
    a = s.mint(20)
    s.h = 2
    X = s.ring([a], 2, 2, 1)
    P = s.mk([R(X)])
    n, _ = P['bits']['F']
    y = [w[0] for w in X['T'][0]['y0']]
    P['out']['F'] = [y[1], PAD]
    P['bits']['F'] = (n, route([2, 0, 1] + list(range(3, n))))
    return s.V(P, [X]), dict(s.ev)


def eswap(fx):  # index e-1 under a parent of index e and the reverse; counts fit
    s = N(fx)
    a, b = s.mint(20), s.mint(20)
    s.h = 9
    X = s.ring([a], 2, 8, 1)
    Z = s.ring([b], 2, 9, 1)
    I = lambda r, e, **k: s.mk(r, inner=1, e=e, **k)
    return s.V(s.mk([], [I([], 1, subs=[I([R(X)], 0)]), I([], 0, subs=[I([R(Z)], 1)])]), [X, Z]), dict(s.ev)


def twice(fx):  # mined ring answered by negative rows AND free sinks, junk ring unanswered
    s = N(fx)
    a, b = s.mint(20), s.mint(20)
    s.h = 2
    X = s.ring([a], 2, 2, 1)
    assert s.V(s.mk([R(X)]), [X])
    s.h = 3
    Y = s.ring([b], 2, 2, 1)
    j = (s.jring([s.junk(10**6, 0, (2, 0, 0))]), 2, 0)
    m = {w[0] for w in Y['T'][0]['y0']} | {H('k', Y['T'][0]['Psi'], Y['T'][0]['oc'])}
    return s.V(
        s.mk(
            [],
            [s.mk([R(Y), R(X, 'dead'), j + ('dead',)], inner=1)],
            neg=[R(X)[:3] + (0, 1)],
            cut=[R(X)[:3]],
            key=lambda y: y in m,
        ),
        [Y],
    ), dict(s.ev)


def h1(fx):  # child without y^1 under a parent with h1; inner negative row leaves junk y^1
    s = N(fx)
    a = s.mint(20)
    s.h = 9
    X = s.ring([a], 2, 8, 1)
    j = (s.jring([s.junk(0, 0, (2, 0, 0))]), 2, 0)
    I = lambda r, **k: s.mk(r, inner=1, e=0, **k)
    return s.V(s.mk([], [I([], subs=[I([R(X)], h1=0), I([j + ('dead',)])], neg=[j + (0, 0)])]), [X]), dict(s.ev)


def psi(fx):  # cut keeps the mined pair, drops the live one
    s = N(fx)
    a, b = s.mint(20), s.mint(20)
    s.h = 2
    X = s.ring([a], 2, 2, 1)
    assert s.V(s.mk([R(X)]), [X])
    s.h = 3
    Y = s.ring([b], 2, 2, 1)
    m = {w[0] for w in X['T'][0]['y0']} | {H('k', Y['T'][0]['Psi'], Y['T'][0]['oc'])}
    return s.V(s.mk([], [s.mk([R(Y), R(X, 'dead')], inner=1)], cut=[R(X)[:3]], key=lambda y: y in m), [Y]), dict(s.ev)


def sm(fx):  # two negative rows with seam bits exchanged; counts fit
    s = N(fx)
    a = s.mint(20)
    s.h = 9
    X = s.ring([a], 2, 8, 1)
    t = X['T'][0]
    I = lambda r, e: s.mk(r, inner=1, e=e)
    u = s.junk(0, 0, (2, 0, 0))
    j0 = (s.jring([u]), 2, 0)
    j1 = (s.jring([s.junk(0, 0, (2, 0, 1), y0=u['y0'], y1=t['y1'])]), 2, 1)
    return s.V(
        s.mk([R(X)], [I([j0 + ('dead',)], 0), I([j1 + ('dead',)], 1)], neg=[j0 + (0, 1), j1 + (1, 1)]), [X]
    ), dict(s.ev)


for f, k in (
    (padswap, ('pad',)),
    (eswap, ('sube',)),
    (twice, ('once',)),
    (h1, ('negY1', 'has1')),
    (h1, ('negY1',)),
    (psi, ('psiw',)),
    (sm, ('seamneg',)),
):
    print(f.__name__, 'all rules', f(ALL), '| less', k, f(less(*k)))
