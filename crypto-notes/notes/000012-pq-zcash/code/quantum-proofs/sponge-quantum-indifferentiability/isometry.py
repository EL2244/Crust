#!/usr/bin/env python3
"""Tests the comparison of the two worlds on tiny sponges and chains: every figure is an exact
operator norm, maximized over the query points and output phases that are listed."""

import itertools
from collections import defaultdict

import numpy as np
from scipy.sparse import coo_matrix

from worlds import Chain, Space, Sponge, combine, length, norm, sign, swap


def local_lemmas(s):
    """Lemmas 17 to 19, and the price of the left-out value, on one string."""
    N, theta = s.values, 2 ** (-s.c / 2)
    U, U1, iota = s.local["U"], s.local["U'"], s.local["iota"]
    C = swap(N, range(N))
    worst17 = max(abs(U1[0, 1:]).max(), abs(iota[0]).max(), abs(U1[0, 0] - 1), abs(U.T @ U - np.eye(N + 1)).max())
    worst18 = worst_out = 0
    for eta in range(N):
        for flag in (1.0, -1.0):
            P = np.diag([1.0] + [flag * sign(eta, y ^ 5 % N) for y in range(N)])
            R = s.read((0,), eta, add=5 % N, flag=flag)
            worst18 = max(worst18, abs(U @ P - R @ U).max(), abs(U1 @ C @ P @ C - R @ U1).max())
        worst_out = max(worst_out, np.linalg.norm(s.read((0,), eta, 1) - s.read((0,), eta), 2))
    one = two = 0
    for chosen in ([y for y in range(N) if s.inner(y) == 1], [1]):
        rest = [1 + y for y in range(N) if y not in chosen]
        for W in (U, U1):
            one = max(one, np.linalg.norm((W - iota)[:, [1 + y for y in chosen]], 2))
            two = max(two, np.linalg.norm(W[np.ix_([s.first + y for y in chosen], rest)], 2))
    print(
        "r %d c %d  Lemmas 17, 18 hold: %s  Lemma 19 over theta %.3f (2.83), %.3f (1)  left-out value %.3f (3)"
        % (s.r, s.c, max(worst17, worst18) < 1e-12, one / theta, two / theta, worst_out / theta)
    )


def lemma14(s, t):
    """H against cpO on all records of size at most t."""
    records = [
        dict(zip(d, i))
        for k in range(t + 1)
        for d in itertools.combinations(range(s.points), k)
        for i in itertools.permutations(range(s.values), k)
    ]
    worst = 0
    for inverse in (False, True):
        for point, eta in cases(s):
            number, entries = {}, []
            for i, J in enumerate(records):
                H = s.inverse_H(J, point, eta) if inverse else s.forward_H(J, point, eta)
                for terms, scale in ((H, 1), (s.cpO(J, point, eta, inverse), -1)):
                    entries += [
                        (number.setdefault(tuple(sorted(D.items())), len(number)), i, scale * a) for D, a in terms
                    ]
            rows, columns, data = zip(*entries)
            A = coo_matrix((data, (rows, columns))).tocsr()
            worst = max(worst, norm(len(records), lambda v: A.T @ (A @ v)))
    bound = 3 * ((2 * t + 2) / 2**s.c) ** 0.5 + 3 * (t / s.values) ** 0.5
    print("r %d c %d cap %d t %d  Lemma 14: norm %.3f, bound %.3f" % (s.r, s.c, s.cap, t, worst, bound))


def cases(m):
    """Query points whose inner part or slot is 0 or 1, and phases on the top bit and on low bits."""
    top = m.values >> 1
    points = (0, top | 1) if isinstance(m, Sponge) else (0, 1, 2, 3)
    return [(x, eta) for x in points for eta in (1, top, top | 2)]


def one_query(m, t, inverse, point, eta, everything):
    """The norms of Steps 1 and 2 and of S T - T H, on collision-free databases of size at most t."""
    near = lambda pairs: len(pairs) < 2 and all(pair[inverse] == point for pair in pairs)
    space = Space(m, m.databases(t, (lambda pairs: True) if everything else near))
    H = space.matrix(lambda J: (m.inverse_H if inverse else m.forward_H)(J, point, eta))
    S = lambda state, most=99: m.inverse_S(state, point, eta, most) if inverse else m.forward_S(state, point, eta)
    n = len(space.domain)
    T = lambda v: m.T(space.spread(v))
    back = lambda state: space.gather(m.T(state, adjoint=True))

    def whole(v):
        d = combine(S(T(v)), T(H @ v))
        return back(S(d, t))[:n] - H.T @ back(d)

    v = np.sin(np.arange(n) + 0.5)
    defects = [
        abs(np.linalg.norm(H @ v) / np.linalg.norm(v) - 1),
        abs(length(T(v)) / np.linalg.norm(v) - 1),
        length(combine(S(S(T(v))), T(v))) / np.linalg.norm(v),
    ]
    if not inverse and m.start_string(point):
        return [0, 0, norm(n, whole)] + defects

    matches = lambda tree: (m.inverse_matches if inverse else m.forward_matches)(tree, point)
    shift = m.first if isinstance(m, Sponge) else 2
    real = lambda tree: [(w, np.array(i) - shift, data) for w, i, data in matches(tree)]

    def others(key, array, alpha):
        """1 - Pi_alpha on one ideal sector; alpha is a position in the list of matches."""
        return array - list(m.split(key, array, matches(key[0])))[alpha][1]

    def step(which):
        def gram(v):
            out = {}
            for key, array in space.spread(v).items():
                if not key[0]:
                    continue
                parts = [
                    (i, match[0] if match else None, part)
                    for i, (match, part) in enumerate(m.split(key, array, real(key[0])))
                ]
                image = lambda a, w=None, adjoint=False: m.T({key: a}, w, adjoint)[key]
                if which == 1:
                    d = sum(image(p) - image(p, w) for _, w, p in parts)
                    pulled = [image(d, None, True) - image(d, w, True) for _, w, _ in parts]
                else:
                    d = sum(others(key, image(p, w), i) for i, w, p in parts)
                    pulled = [image(others(key, d, i), w, True) for i, w, _ in parts]
                out[key] = sum(list(m.split(key, a, real(key[0])))[i][1] for i, a in enumerate(pulled))
            return space.gather(out)[:n]

        return norm(n, gram)

    return [step(1), step(2), norm(n, whole)] + defects


def lemma22(label, m, t):
    """R T - T H for the second block of a string, on databases in which its parent has a given value."""
    parent, value, worst = (0,), 1, 0
    for child in m.children(parent):
        for eta in {eta for _, eta in cases(m)}:
            space = Space(
                m, (J for J in m.databases(t, lambda pairs: len(pairs) < 2) if J.get(m.point(parent, None)) == value)
            )
            H = space.matrix(lambda J: m.forward_H(J, m.point(child, value), eta))
            n = len(space.domain)

            def R(state):
                out = defaultdict(float)
                for key, array in state.items():
                    m.on_string(out, key, array, child, m.read(child, eta))
                return out

            def gram(v):
                d = combine(R(m.T(space.spread(v))), m.T(space.spread(H @ v)))
                back = lambda state: space.gather(m.T(state, adjoint=True))
                return back(R(d))[:n] - H.T @ back(d)

            worst = max(worst, norm(n, gram))
    theta = 2 ** (-m.c / 2)
    print(
        "%s c %d t %d  Lemma 22(2): norm %.3f, over theta %.3f, bound %.3f"
        % (label, m.c, t, worst, worst / theta, (5.7 + 3 * (2 * t + 2) ** 0.5) * theta),
        flush=True,
    )


def proposition20(label, m, t, everything=False):
    rows = [
        one_query(m, t, inverse, x, eta, everything)
        for inverse in ((False, True) if isinstance(m, Sponge) else (False,))
        for x, eta in cases(m)
    ]
    s1, s2, whole, *defects = np.max(rows, axis=0)
    theta = 2 ** (-m.c / 2)
    print(
        "%-34s t %d %-4s  Step 1 %.3f (2.83)  Step 2 %.3f (1.74)  whole %.3f, scaled %.3f  defects of H, T, S %s"
        % (
            label,
            t,
            "all" if everything else "near",
            s1 / theta / t**0.5,
            s2 / theta / t**0.5,
            whole,
            whole / theta / (t + 1) ** 0.5,
            " ".join("%.2f" % d for d in defects),
        ),
        flush=True,
    )


if __name__ == "__main__":
    for r, c in ((1, 2), (1, 4), (2, 3), (2, 5)):
        local_lemmas(Sponge(r, c, 2))
    for r, c, cap, t in ((1, 2, 2, 2), (1, 4, 2, 1), (2, 3, 3, 1), (1, 5, 2, 1)):
        lemma14(Sponge(r, c, cap), t)
    for r, c, cap, t, everything in (
        (1, 2, 2, 2, True),
        (1, 3, 2, 1, True),
        (1, 4, 2, 1, True),
        (2, 3, 2, 1, True),
        (1, 5, 2, 1, False),
        (1, 3, 2, 2, False),
        (1, 3, 3, 2, False),
        (1, 4, 2, 2, False),
    ):
        proposition20("sponge r %d c %d cap %d" % (r, c, cap), Sponge(r, c, cap), t, everything)
    inputs = [(1,), (0, 1), (0, 0, 0), (0, 0, 1)]
    for n, c, t, everything in (
        (2, 2, 2, True),
        (3, 3, 2, True),
        (3, 2, 2, True),
        (4, 4, 2, False),
        (5, 5, 2, False),
        (5, 4, 2, False),
        (3, 3, 3, False),
    ):
        proposition20("chain n %d c %d" % (n, c), Chain(n, c, inputs), t, everything)
    for r, c in ((1, 3), (1, 4), (2, 3)):
        lemma22("sponge r %d" % r, Sponge(r, c, 2), 2)
    for n in (4, 5):
        lemma22("chain n %d" % n, Chain(n, n, inputs), 2)
    print("controls")
    for c in (3, 4, 5):
        proposition20("chain, U' at internal strings, c %d" % c, Chain(c, c, inputs, internal_map="U'"), 2)
    for c in (2, 3):
        proposition20("sponge, no left-out value, c %d" % c, Sponge(1, c, 2, leave_out=False), 2)
    try:
        proposition20("sponge, H without L(J)", Sponge(1, 3, 2, avoid=False), 1)
    except AssertionError as failure:
        print("sponge, H without L(J):", failure)
