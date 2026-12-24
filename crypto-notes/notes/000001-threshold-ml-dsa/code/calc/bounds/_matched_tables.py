"""Tables that match moments, for section 3 of proofs/lower-bounds/hidden-directions.md (shared by hidden-directions.py and hidden-directions-read.py).

A table R has 0 <= R <= M env with env(x) = min(1, exp(B x - B^2/2)), mean 1 under the standard normal, and no Hermite coefficient
of order 1 to 2j - 2. We take R = M env outside j - 1 bands and 0 inside, and solve for the 2j - 2 ends by Newton's method, going up from a small B.
For a polynomial P of degree 2j - 2, each table has E P = E[R P] <= M E[env P+], so M >= E P / E[env P+]. The polynomial with our ends as roots
is positive off the bands and negative on them, so our table meets this bound and has the least M. hidden-directions.py checks the ratio by quadrature.
"""
from mpmath import mp, mpf, matrix, sqrt, npdf, ncdf, inf, gamma, pi, eigsy, polyroots, lu_solve, fsum

mp.dps = 80
B0 = sqrt(49 * (1280 * mpf("6.3") ** 2 / 124000 ** 2 + 1536 * mpf("1.41") ** 2 / 24500 ** 2))  # the shortest hard shift


def hermite(x, n):
    """The orthonormal Hermite polynomials h_0 to h_n at x."""
    h = [mpf(1), x]
    for m in range(1, n):
        h.append((x * h[m] - sqrt(m) * h[m - 1]) / sqrt(m + 1))
    return h[:n + 1]


def integrals(a, b, centre, n):
    """The integrals of h_m(x) phi(x - centre) over (a, b), by sqrt(m + 1) I_(m+1) = centre I_m - [h_m phi]."""
    edge = lambda x: [0] * (n + 1) if x in (inf, -inf) else [v * npdf(x - centre) for v in hermite(x, n)]
    low, high, out = edge(a), edge(b), [ncdf(b - centre) - ncdf(a - centre)]
    for m in range(n):
        out.append((centre * out[m] - high[m] + low[m]) / sqrt(m + 1))
    return out


def moments(ends, shift, n):
    """The integrals of h_m phi env outside the bands."""
    points, total = [-inf, *ends, inf], [mpf(0)] * (n + 1)
    for a, b in zip(points[::2], points[1::2]):
        for low, high, centre in ((a, min(b, shift / 2), shift), (max(a, shift / 2), b, 0)):
            if low < high:
                total = [s + t for s, t in zip(total, integrals(low, high, centre, n))]
    return total


def newton(ends, shift, n):
    for _ in range(80):
        rest = moments(ends, shift, n)[1:]
        if max(map(abs, rest)) < mpf(10) ** -50:
            return ends
        jacobian = matrix(n, n)
        for k, x in enumerate(ends):
            weight, h = (-1) ** k * npdf(x - shift if x <= shift / 2 else x), hermite(x, n)
            for m in range(n):
                jacobian[m, k] = weight * h[m + 1]
        step, part = lu_solve(jacobian, -matrix(rest)), mpf(1)
        while True:
            new = [x + part * step[k] for k, x in enumerate(ends)]
            if all(a < b for a, b in zip(new, new[1:])):
                break
            part /= 2
        ends = new
    raise ArithmeticError("no convergence")


def first_order(j):
    """Centres of the bands and their masses over B, as B falls to 0: the centres are the roots of the q that makes E[min(x, 0) q^2] / E q^2 least."""
    rows = [[mpf(1)], [mpf(0), mpf(1)]]
    for m in range(1, j):
        rows.append([(a - sqrt(m) * b) / sqrt(m + 1) for a, b in zip([0] + rows[m], rows[m - 1] + [0, 0])])
    half = [(-1) ** (i + 1) * 2 ** (mpf(i + 1) / 2) * gamma(mpf(i + 2) / 2) / (2 * sqrt(pi)) for i in range(2 * j)]  # E[min(x, 0) x^i]
    form = matrix(j, j)
    for a in range(j):
        for b in range(j):
            form[a, b] = fsum(s * t * half[i + k] for i, s in enumerate(rows[a]) for k, t in enumerate(rows[b]))
    values, vectors = eigsy(form)
    least = min(range(j), key=lambda i: values[i])
    q = [fsum(vectors[a, least] * rows[a][i] for a in range(i, j)) for i in range(j)]
    roots = sorted(r.real for r in polyroots(q[::-1], maxsteps=500, extraprec=300))
    system = matrix([[hermite(r, j)[m] for r in roots] for m in range(j - 1)])
    masses = lu_solve(system, matrix([form[m, 0] - (values[least] if m == 0 else 0) for m in range(j - 1)]))
    return roots, list(masses)


def tables(j, shifts, orders=0):
    """For each shift: M, the ends, the Hermite coefficients of R up to the given order, and the mass of the bands."""
    roots, masses = first_order(j)
    at, out = mpf("0.002"), {}
    ends = newton([x + sign * at * m / (2 * npdf(x)) for x, m in zip(roots, masses) for sign in (-1, 1)], at, 2 * j - 2)
    for shift in sorted(shifts):
        while at < shift:
            new = min(mpf(shift), at * mpf("1.4"))
            ends = [(a + b) / 2 + sign * (b - a) / 2 * new / at for a, b in zip(ends[::2], ends[1::2]) for sign in (-1, 1)]
            ends, at = newton(ends, new, 2 * j - 2), new
        with mp.workdps(140):
            m = moments(ends, at, max(orders, 2 * j))
        out[shift] = dict(M=float(1 / m[0]), ends=[float(x) for x in ends], alpha=[float(v / m[0]) for v in m],
                          bands=float(fsum(ncdf(b) - ncdf(a) for a, b in zip(ends[::2], ends[1::2]))))
    return out
