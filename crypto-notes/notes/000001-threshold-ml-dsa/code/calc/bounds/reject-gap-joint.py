"""Numbers for proofs/lower-bounds/reject-gap.md, a joint term under local tests: how much a jointly secret summand that no
test reads can lower the count of attempts for key-free proofs.

Run:  python3 reject-gap-joint.py              prints the table and checks each printed figure
      python3 reject-gap-joint.py --controls   drops the damping by the joint term and raises the error to 2^-56; each check
                                               must then fail

Gaussian model of reject-gauss.md, equal pieces, local tests, a simulator that draws the centred Gaussian. A jointly secret
Gaussian summand holds the share 1 - phi of the variance of the nonce on both blocks, and the T pieces share the rest. A
party's accepted piece is then seen through extra noise, which damps the Hermite coefficient of order j of its acceptance
ratio R by rho^(j/2) with rho = (phi/T) / (phi/T + 1 - phi), and its shift grows to nu = b0 sqrt(T / phi) deviations of the
piece. For any polynomial q, E q(Z)^2 R(Z) <= M E q(Z + nu)^2, and Cauchy and Schwarz bound E q^2 (R - 1) by the damped error.
So 1/p >= (E q^2 - sqrt(D) S) / E q(Z + nu)^2 for each party, with S^2 the sum over j >= 1 of rho^(-j) times the squared
coefficient j of q^2. We read the error 2^-64 in squared Hellinger distance as D = 2^-62 in chi squared, which is a
heuristic step. The bound then holds for this simulator alone, and at phi = 1 it lies under the proved rows of the first
file (66, 1,500 and 60,000 attempts).
"""
import sys
import numpy as np
from scipy.optimize import minimize
from scipy.special import gammaln

CONTROLS = "--controls" in sys.argv
B0, LD = 0.02028, (-54 if CONTROLS else -62) * np.log(2)
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def table(J):
    """c[j, a, b]: coefficient j of h_a h_b in the orthonormal Hermite basis."""
    c = np.zeros((2 * J + 1, J + 1, J + 1))
    for j in range(2 * J + 1):
        for a in range(J + 1):
            for b in range(J + 1):
                t = a + b + j
                if t % 2 == 0 and min(t // 2 - a, t // 2 - b, t // 2 - j) >= 0:
                    s = t // 2
                    c[j, a, b] = np.exp(0.5 * (gammaln(a + 1) + gammaln(b + 1) + gammaln(j + 1))
                                        - gammaln(s - a + 1) - gammaln(s - b + 1) - gammaln(s - j + 1))
    return c


TABLES = {}


def ln_p(nu, rho, J):
    """The least ln p of one party over polynomials q of degree J, by a local search from several starts."""
    c = TABLES.setdefault(J, table(J))
    j = np.arange(2 * J + 1)
    shift = (-1.0) ** j * np.exp(j * np.log(nu) - 0.5 * gammaln(j + 1))  # E h_j(Z + nu) = nu^j / sqrt(j!), signs by h_j(-x)
    weight = np.exp(-j * np.log(1.0 if CONTROLS else rho))
    weight[0] = 0
    root_d = np.exp(LD / 2)

    def f(a):
        a = np.clip(a, -300, 30)
        q = np.exp(a - a.max())
        cq = c @ q
        sq = cq @ q  # coefficients of q^2
        dsq = 2 * cq * q[None, :]
        num = shift @ sq
        s = np.sqrt(weight @ (sq * sq))
        den = sq[0] - root_d * s
        if den <= 1e-12 * sq[0] or num <= 0:
            return 10 + np.log(root_d * s / sq[0]), ((weight * sq) @ dsq) / (s * s) - dsq[0] / sq[0]
        return np.log(num) - np.log(den), (shift @ dsq) / num - (dsq[0] - root_d * ((weight * sq) @ dsq) / s) / den

    best, k = 0.0, np.arange(J + 1)
    for theta in (0.3, 1, 2, 4, 6):
        for damp in (0.0, 0.05, 0.2):
            r = minimize(f, k * np.log(theta / 2) - 0.5 * gammaln(k + 1) - damp * k * k, jac=True, method="L-BFGS-B",
                         options=dict(maxiter=3000))
            best = min(best, r.fun)
    return best


print("Attempts for one pass by this dual, for local shares phi of the variance (estimate)")
PHIS = (1.0, 0.8, 0.7, 0.65, 0.6, 0.55, 0.5, 0.4)
rows = {}
for t in (9, 13, 17):
    rows[t] = {}
    for phi in PHIS:
        rho = (phi / t) / (phi / t + 1 - phi)
        rows[t][phi] = float(np.exp(-t * ln_p(B0 * np.sqrt(t / phi), rho, 36 if rho > 0.45 else 22)))
    print(f"   T = {t}: " + ", ".join(f"{phi}: {rows[t][phi]:.3g}" for phi in PHIS), flush=True)
least = {t: min(rows[t].values()) for t in rows}
print("   least over phi: " + ", ".join(f"{least[t]:.3g}" for t in least) + " at T = 9, 13, 17")
print("   phi = 1: " + ", ".join(f"{rows[t][1.0]:.1f}" for t in rows))
check("the least over phi is about 19, 120 and 900 at T = 9, 13, 17", 18.5 <= least[9] < 19.5 and 115 <= least[13] < 125 and 850 <= least[17] < 950)
check("it lies between phi = 0.55 and 0.65 in each case", all(0.55 <= min(rows[t], key=rows[t].get) <= 0.65 for t in rows))
check("with no joint term (phi = 1) the dual gives about 53, 1,000 and 34,000, under the proved 66, 1,500 and 60,000",
      52.5 <= rows[9][1.0] < 54 and 1000 <= rows[13][1.0] < 1050 and 34000 <= rows[17][1.0] < 34500)
check("ln of the least grows as about T^1.3 from T = 9 to 17",
      round(np.log(np.log(least[17]) / np.log(least[9])) / np.log(17 / 9), 2) == 1.32)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
