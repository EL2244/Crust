"""What many challenges on one block of Graupel give: the steps that several plays share. They read messages and t.

  1. Each v is E + r - 40 <c, u> - <ac(c), Gamma> on one E + r and u. Differences give Gamma and each u by elimination.
  2. Means of the responses z, and of w - (A z - c t), give each nonce x up to the averaged dither.
  3. With u = sum_{j<5} x[j] s[j]* + 6 sum_{j>=5} x[j] s[j]*, each difference of v is one equation in s and Gamma, 2,943 unknowns in
     all. Least squares gives s2 with no need of step 1, and A s1 = t - s2 on the surest values gives s1.
recover() reads the secret for its printed line alone.
"""
from _graupel import *
from _graupel_ring import _echelon

PRIME = 2**31 - 1
KAPPA = [q * params.TUNED[k] / P4 for k in ("K1", "K2")]


def observe(co, t, v, sent):
    """For each attempt of a session: c, v and, if it signs, the noisy view of x."""
    seen = {}
    for j in v:
        k, _, _, c = co.picked[j]
        seen[j] = [c, v[j], None]
        if co.finish(j, sent):
            lock, z = co.sums(j, sent)
            z = co.unmask(j, z, decode(lock, len(co.S))) - samplers.offset(k)
            near = (times_a(co.a_hat, z) - intt_q(ntt_q(c)[None] * ntt_q(t) % q)) % q
            seen[j][2] = np.vstack([z / KAPPA[0], centred(co.w[j].reshape(6, 256) * q / W_MOD - near, q) / KAPPA[1]])
    return seen


def products(runs, J):
    """Step 1. Gives u for each attempt whose equations fix it, and Gamma, or None if the equations do not fix Gamma."""
    rows, left = {}, []
    for j in J:
        mine = [r[j] for r in runs if j in r]
        c, e = np.array([m[0] for m in mine]), np.array([block.e_of(m[0])[1:] for m in mine])
        d = np.array([int(centred(m[1] - mine[0][1], P4)) for m in mine[1:]])
        rows[j] = (-40 * (c[1:] - c[0]), -(e[1:] - e[0]), d)
        a = (np.hstack([*rows[j][:2], d[:, None]]) % PRIME).astype(np.int32)
        left.append(a[_echelon(a, PRIME, 256)[0]:, 256:])
    left = np.vstack(left).astype(np.int64)
    rank, agree, gamma = solve(left[:, :-1], left[:, -1], PRIME)
    if rank < 127 or not agree:
        return None
    u = {j: solve(c, d - e @ centred(gamma, PRIME), PRIME) for j, (c, e, d) in rows.items()}
    return {j: centred(x[2], PRIME) for j, x in u.items() if x[0] == 256}, centred(gamma, PRIME)


def joint(runs, J):
    """Steps 2 and 3, on the attempts that signed in a quarter of the runs or more. Gives their number and s, if the equations suffice."""
    twist, rows, values, count = np.exp(1j * np.pi * np.arange(256) / 256), [], [], 0
    for j in J:
        mine = [r[j] for r in runs if j in r]
        views = [m[2] for m in mine if m[2] is not None]
        if 4 * len(views) < len(runs):
            continue
        x = np.fft.fft(np.mean(views, axis=0) * twist) * np.array([1] * 5 + [6] * 6)[:, None]
        c = np.fft.fft(np.array([m[0] - mine[0][0] for m in mine[1:]]) * twist).conj()
        on_s = (np.fft.ifft(c[:, None, :] * x[None]) / twist).real.reshape(len(c), -1)
        on_gamma = np.array([block.e_of(m[0])[1:] - block.e_of(mine[0][0])[1:] for m in mine[1:]])
        rows.append(np.hstack([-40 * on_s, -2.0**20 * on_gamma]))
        values += [int(centred(m[1] - mine[0][1], P4)) for m in mine[1:]]
        count += 1
    if len(values) <= 2943:
        return count, None
    rows = np.vstack(rows) / 2**20
    fit = np.linalg.solve(rows.T @ rows, rows.T @ (np.array(values) / 2**20))
    return count, fit[:2816].reshape(11, 256)


def recover(deal, runs, J):
    """Fits on more and more runs, from the first count that gives enough equations, until s2 and t give a forgery. Gives that count."""
    for n in range(2943 // len(J), len(runs) + 1):
        count, s = joint(runs[:n], J)
        if s is None:
            continue
        won = forges(deal.pk, s1_from_surest(deal.pk, deal.t, s[5:]))
        print(f"{n} runs, {sum(len(r) for r in runs[:n])} attempts, {count} nonces: error on s2 before rounding "
              f"{np.std(s[5:] - deal.secret['s'][5:]):.2f}, wrong values {(np.rint(s[5:]) != deal.secret['s'][5:]).sum()}", flush=True)
        if won:
            return n
