"""Learning t0 from signatures: the time of the two solvers and of the programs of Corollary 2, and the signatures that least squares needs
(proofs/low-bits.md, the paragraphs on earlier work and on time).

Run: python3 ladder-t0-time.py   (about two minutes)

Counts. A bit operation is one cell of an adder or of a schoolbook product, so p-bit numbers add in p and multiply in p^2 of them. In gates
a full adder takes 5, and a cell of a product one more. A call of Keccak takes 2^18, as in security/margins.md. The counts of signatures are
those of Table 2 of the proof. A linear program on m rows with entries 0, 1, -1 and subdeterminants up to D is solved by short steps on the
logarithmic barrier (Renegar, A Mathematical View of Interior-Point Methods in Convex Optimization, 2001, section 2.4.2): t grows by
1 + 1/(8 sqrt m), and one Newton step brings the decrement back under 1/9. There a row that is loose at some optimal point has slack at least
0.8/(m D), and any other row at most (10/9) m D/t. So the optimal face is known for large t, the point moves onto it, and the next
coordinate is minimized there. Rough: the precision is the logarithm of a bound on the condition number plus 64 bits, with no proof of the
rounding errors. A toy runs this method with the same formulas and compares it with another solver.
Least squares. Ideal: r0 is uniform and independent of c, which the limit on hints spoils, and the sum of c c* is tau times the count.
"""
import re
from math import ceil, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from mpmath import cholesky_solve, fsum, matrix, mp, mpf, qr
from scipy.optimize import linprog
from scipy.special import ndtri

from _t0_params import P

QUERIES = {44: (2.0**24, 2**31.9, 2**32.2), 65: (1e7, 2**33.2, 2**33.2), 87: (1e7, 2**33.3, 2**33.8)}  # Theorems 1, 3 and 4
UNITS = {"bit operations": (1, 1), "gates": (5, 6)}
STEP, NEAR, KECCAK, VARIABLES = 1 / 8, 1 / 9, 2.0**18, 257
checks = []


def check(what, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", what)


def after_step(step, m):
    """A bound on the decrement after t has grown and one Newton step was taken."""
    grown = (1 + step / sqrt(m)) * NEAR + step
    return (grown / (1 - grown)) ** 2


def plan(m, log_start, log_stop, log_slack, log_range, log_norm):
    """Steps and bits of precision, from the logarithms of the least slack at the start, the last t, the largest slack,
    the range of the objective and the largest eigenvalue of the sum of the rows' squares."""
    centre = log2(18 * sqrt(m)) + log_slack - log_start  # from the start to the centre
    descend = 3 + log_range + log_stop
    least = log2(1 - NEAR) - log_stop - (log_range + 1 - log_start)  # slack times multiplier is near 1/t
    return ceil((centre + descend) * log(2) / log(1 + STEP / sqrt(m))), ceil(2 * (log_slack - least) + log_norm) + 64


def face_plan(m, d, w, log_slack):
    """For rows of squared length up to w: log2 D by Hadamard's bound, log2 of the last t, steps and precision."""
    log_d = d / 2 * log2(w)
    stop = log2(10 / 9 / 0.4 * sqrt(w) * d**1.5 * m * m) + 3 * log_d
    return (log_d, stop, *plan(m, log2(0.4 / m) - log_d, stop, log_slack, log_slack, log2(w * m)))


def newton(m, w, dense, p, add, mul):
    """One step: for each row its slack, a reciprocal, a square and the sums for gradient and Hessian, then the dense products."""
    return m * (2 * mul * p * p + (2 * w + w * (w + 1) / 2) * add * 2 * p) + dense * mul * p * p


def counts(name, add, mul, fixed=False):
    s, exact, stream, d = P(name), QUERIES[name][fixed], QUERIES[name][2], VARIABLES
    w, m, product = s.tau + 1, 9 * d * d + 513, mul * 23**2 + add * 224  # three folds and one subtraction reduce modulo q
    good = d * ceil(log(512 * exact / d) / (log(2) - 2 * d / (9 * d - 1)))
    log_d, stop, steps, p = face_plan(m, d, w, 21)  # with one more row B' <= 2^20, slacks and the range of each coordinate stay under 2^21
    vertex = log_d + 27
    # 3/2 d^3 products carry the Hessian to a basis of the face and 1/6 d^3 factor it. The last term picks independent tight rows.
    program = steps * newton(m, w, 5 / 3 * d**3, p, add, mul) + 2 * m * d * d * mul * vertex**2
    scan = 256 * exact * (s.tau * add * vertex + 20 * mul * log_d + 2 * add * (good + 40)) + 40 * m * add * (good + 40)  # all rows, weights, the sample
    transform = lambda forward, back: (1024 * (forward + back) + 256 * back) * product + 2048 * (forward + back) * 69 * add
    pair = transform(s.l + 1, s.k) + 256 * s.k * (s.l + 2) * (product + 69 * add) + 2 * KECCAK
    solver = s.k * s.tau * 256 * 200 * add  # 170 fractional bits, as in the proof of Theorem 4, and 30 more
    masks = s.l * ceil(32 * s.g1.bit_length() / 136)
    attempt = transform(s.l + 1, 3 * s.k + s.l) + 256 * (s.k * s.l + 4 * s.k + s.l) * (product + 69 * add) + (masks + 14) * KECCAK
    # The last clause of F, on rows of full rank: the least b with r a >= -b on all rows, their sum at least 1 - b, |a| <= D0 and b <= 2,
    # from a = 0 and b = 3/2. It is 0 or less if a direction is uncut (an edge of the cone has cofactors up to D0), and else 1/D or more.
    rows, log_range = 2**15 + 514, log2(w) + 255 / 2 * log2(s.tau)
    few = plan(rows, -1, log2(10 / 9 * rows) + 128 * log2(w) + log2(2.0**38 + 1) / 2, 16 + log_range, log_range, log2(w * rows + 2.0**38 + 1))
    test = s.k * (few[0] * newton(rows, w, d**3 / 6 + d * d, few[1], add, mul) + 2 * rows * d * d * mul * log_d**2)
    return dict(m=m, good=good, log_d=log_d, stop=stop, steps=steps, p=p, product=product, program=program, pair=pair, attempt=attempt, few=few,
                exact=s.k * 3 * good * (d * program + scan) + exact * pair, solver=stream * solver, pairs=stream * (solver + pair),
                test=20 * exact * attempt + test, test_stream=20 * stream * attempt + stream * (solver + pair))


def instance(n, tau, count, seed):
    """The program of the exact solver on a ring of degree n: rows A (x, b') <= b."""
    rng, bound, box, rows, rhs = np.random.default_rng(seed), 6, 4, [], []
    t0 = rng.integers(-box + 1, box + 1, n)
    for _ in range(count):
        c = np.zeros(n, int)
        c[rng.choice(n, tau, replace=False)] = rng.choice([-1, 1], tau)
        times = np.array([[c[(j - i) % n] * (1 if j >= i else -1) for i in range(n)] for j in range(n)])
        u = times @ t0 + rng.integers(-bound, bound + 1, n)
        for sign in (1, -1):
            rows += [[*(sign * r), -1] for r in times]
            rhs += list(sign * u)
    unit = np.eye(n + 1, dtype=int)
    return np.array(rows + [*unit[:n], *-unit[:n], unit[n]]), np.array(rhs + [box] * (2 * n) + [32])


def follow(a, b, step=STEP, bits=None, early=False):
    """The least point in the order b', x_1, x_2, ...; the rows named tight after the first program; the most steps; the largest decrement."""
    (m, d), first, most, worst = a.shape, None, 0, 0
    log_d, stop, steps, p = face_plan(m, d, int((a * a).sum(axis=1).max()), 6)
    mp.prec = bits or p
    x, tight, grow = matrix([0] * (d - 1) + [24]), [], 1 + mpf(step) / sqrt(m)
    for goal in (d - 1, *range(d - 1)):
        free, e = [i for i in range(m) if i not in tight], []
        for i in tight:
            e += [i] * bool(np.linalg.matrix_rank(a[e + [i]]) > len(e))
        if e:
            rows = matrix(a[e].tolist())
            x -= rows.T * cholesky_solve(rows * rows.T, rows * x - matrix(b[e].tolist()))
        if len(e) == d:
            break
        z = qr(rows.T, mode="full")[0][:, len(e):] if e else mp.eye(d)
        k, az = z.cols, (matrix(a[free].tolist()) * z).tolist()
        slack = [b[i] - fsum(int(v) * x[j] for j, v in enumerate(a[i])) for i in free]
        c, start = z[goal, :].T, matrix([fsum(r[j] / s for r, s in zip(az, slack)) for j in range(k)])
        t, aim, taken = mpf(1), -start, 0
        while aim is not c or t < (m if early else mpf(2) ** stop):
            scaled = [[v / s for v in r] for r, s in zip(az, slack)]
            grad = matrix([fsum(r[j] for r in scaled) for j in range(k)])
            hess = matrix([[fsum(r[i] * r[j] for r in scaled) for j in range(k)] for i in range(k)])
            dual = lambda v: mp.sqrt((v.T * cholesky_solve(hess, v))[0])
            worst = max(worst, dual(t * aim + grad))
            if aim is not c and dual(grad) <= mpf(1) / 6:
                t, aim = 1 / (16 * max(dual(c), mpf(2) ** -40)), c
            else:
                t = t * grow if aim is c else t / grow
            move = -cholesky_solve(hess, t * aim + grad)
            x += z * move
            slack = [s - fsum(v * y for v, y in zip(r, move)) for r, s in zip(az, slack)]
            taken += 1
            if min(slack) <= 0 or taken > steps:
                return None, first, taken, float(worst)
        tight += [i for i, s in zip(free, slack) if s < 0.8 / (m * mpf(2) ** log_d)]
        first, most = first or sorted(tight), max(most, taken)
    return [float(v) for v in x], first, most, float(worst)


def other(a, b):
    """The same point and rows from HiGHS."""
    d, fixed, values = a.shape[1], [], []
    solve = lambda c: linprog(c, A_ub=a, b_ub=b, A_eq=fixed or None, b_eq=values or None, bounds=(None, None), method="highs")
    for goal in (d - 1, *range(d - 1)):
        best = solve(np.eye(d)[goal])
        fixed.append(np.eye(d)[goal])
        values.append(best.fun)
        if goal == d - 1:
            tight = [i for i in range(len(b)) if b[i] - solve(a[i]).fun < 1e-7]
    return best.x, tight


def toy(job):
    n, tau, count, seed, change = job
    a, b = instance(n, tau, count, seed)
    point, tight = other(a, b)
    try:
        x, named, steps, worst = follow(a, b, **change)
    except (ZeroDivisionError, ValueError):
        x, named, steps, worst = None, None, 0, 0
    right = x is not None and named == tight and np.allclose(x, point, atol=1e-7)
    return right, len(b), len(tight), np.linalg.matrix_rank(a[tight]), steps, face_plan(*a.shape, tau + 1, 6)[2:], worst


def squares(seed, count=2048):
    """The errors of least squares on one polynomial of ML-DSA-65."""
    s, rng, twist = P(65), np.random.default_rng(seed), np.exp(1j * np.pi * np.arange(256) / 256)
    c = np.zeros((count, 256))
    np.put_along_axis(c, np.argsort(rng.random((count, 256)))[:, :s.tau], rng.choice([-1.0, 1.0], (count, s.tau)), axis=1)
    t0, r0 = rng.integers(-4095, 4097, 256), rng.integers(-s.B, s.B + 1, (count, 256))
    fc = np.fft.fft(c * twist)
    u = np.rint((np.fft.ifft(fc * np.fft.fft(t0 * twist)) / twist).real) + r0
    return (np.fft.ifft((fc.conj() * np.fft.fft(u * twist)).sum(axis=0) / (abs(fc) ** 2).sum(axis=0)) / twist).real - t0


if __name__ == "__main__":
    e = lambda x: f"2^{log2(x):.1f}"
    for unit, cells in UNITS.items():
        print(f"{unit}: set | one program | exact solver, with random oracles and for a fixed hash | streaming solver, alone and with the forming of the pairs (c, u) | one pair")
        for name in QUERIES:
            x = counts(name, *cells)
            print(f"ML-DSA-{name} | {e(x['program'])} | {e(x['exact'])}, {e(counts(name, *cells, True)['exact'])} | {e(x['solver'])}, {e(x['pairs'])} | {e(x['pair'])}")
        x = counts(65, *cells)
        print(f"a program of Corollary 2: {e(x['test'])}, or {e(x['test_stream'])} with the streaming solver; one signing attempt {e(x['attempt'])}")
    x, here = counts(65, 1, 1), Path(__file__).parent
    print(f"ML-DSA-65, one program: {e(x['m'])} rows, D = 2^{x['log_d']:.2f}, last t 2^{x['stop']:.0f}, {e(x['steps'])} steps on {x['p']} bits; "
          f"for the last clause of F {e(x['few'][0])} steps on {x['few'][1]} bits")
    price, y = float(re.search(r"ML-DSA-44, MLWE \|.* \| ([\d.]+) \| [\d.]+ \|", (here.parent / "margins" / "tables.out").read_text()).group(1)), counts(44, 5, 6)
    print(f"ML-DSA-44, gates over the price of MLWE in margins/tables.out ({price}): exact 2^{log2(y['exact']) - price:.1f}, for a fixed hash 2^{log2(counts(44, 5, 6, True)['exact']) - price:.1f}, streaming with the pairs 2^{log2(y['pairs']) - price:.1f}")
    stored = int(re.search(r"Clarkson: (\d+) good rounds", (here / "ladder-t0-counts.out").read_text()).group(1))
    check(f"the good rounds are those of ladder-t0-counts.out ({x['good']})", x["good"] == stored)
    check(f"a product modulo q takes {e(y['product'])} gates (2^12 in security/margins.md)", abs(log2(y["product"]) - 12) < 0.1)
    check(f"a short step ends at a decrement of {after_step(STEP, 25):.3f} at most from 25 rows on, under 1/9; control, steps of 1/6: {after_step(1 / 6, x['m']):.3f}",
          after_step(STEP, 25) < NEAR < after_step(1 / 6, x["m"]))

    jobs = [(4, 2, count, seed, {}) for count in (2, 4, 8) for seed in range(3)] + [(8, 3, 3, 0, {}), (8, 3, 3, 1, {})]
    wrong = {"24 bits of precision": dict(bits=24), "a stop at t = m": dict(early=True), "steps 24 times as long": dict(step=3)}
    with Pool(4) as pool:
        runs = pool.map(toy, jobs[::-1], 1)[::-1]
        controls = {what: pool.map(toy, [(*j[:4], change) for j in jobs[:9]], 1) for what, change in wrong.items()}
        errors = np.concatenate(pool.map(squares, range(24)))
    print("toy: degree, weight, signatures, seed | rows, tight rows, their rank | most steps, of the plan | bits | largest decrement")
    for j, r in zip(jobs, runs):
        print(f"{j[0]}, {j[1]}, {j[2]}, {j[3]} | {r[1]}, {r[2]}, {r[3]} | {r[4]}, {r[5][0]} | {r[5][1]} | {r[6]:.3f}")
    check(f"{sum(r[0] for r in runs)} of {len(runs)} runs name the tight rows and the point of the other solver, at decrements under 1/9", all(r[0] and r[6] <= NEAR for r in runs))
    for what, found in controls.items():
        right, far = sum(r[0] for r in found), sum(r[6] > NEAR for r in found)
        long = f"the decrement passes 1/9 in {far} of {len(found)} runs, and " * ("long" in what)
        check(f"control, {what}: {long}{right} of {len(found)} runs find rows and point", far == len(found) if long else right < len(found))

    print("least squares, log2 of the signatures: set | failure 2^-128, 2^-192, 2^-256 by the subgaussian tail | failure 1/2 by the normal tail")
    for name in QUERIES:
        s = P(name)
        var = s.B * (s.B + 1) / 3
        tail = [8 * var * (log(2 * s.n) + bits * log(2)) / s.tau for bits in (128, 192, 256)]
        print(f"ML-DSA-{name} | " + ", ".join(f"{log2(v):.1f}" for v in tail) + f" | {log2(4 * var * ndtri((1 - 0.5 ** (1 / s.n)) / 2) ** 2 / s.tau):.1f}")
    s = P(65)
    due, seen = sqrt(s.B * (s.B + 1) / 3 / (s.tau * 2048)), errors.std()
    check(f"on 2,048 signatures the error has deviation {seen:.1f} +- {seen / sqrt(2 * len(errors)):.1f} over {len(errors)} places, by the formula {due:.1f}; "
          f"control, 39 for tau: {due * sqrt(49 / 39):.1f}", abs(seen - due) < 3.5 * seen / sqrt(2 * len(errors)) < abs(seen - due * sqrt(49 / 39)))
    raise SystemExit(not all(checks))
