#!/usr/bin/env python3
"""What nine corrupt signers learn of the key of Glaze on a ramp for 17 of 25 with f = 8.

Run: python3 glaze_ramp_one_more.py   (about two minutes)

The hidden sum is D + R, where R sums the eight honest rests and D is the weighted estimates of honest groups, which the coalition does not hold. A released honest sum is
z = y + c (D + R), and given what the coalition knows of the honest total score its mean is c (D + u R). With the exponential read, u follows the score of the release.
With the test switched off u is 1, and with the exponential hidden and the test on it is 0. The table is the posterior deviation of D + R on the second part, for a normal
prior and one signer set, coefficient by coefficient (each release weighs 49 over the variance of the honest noise). The moments of u are sampled on the row.
The last line draws one polynomial of D and R and 10^6 sums from the mean above, and regresses on c and u c with no prior. It tests the formula and runs no protocol.
Controls: with eight corrupt signers the hidden sum keeps a hard key given D, and with the test on the deviation stays near a hard key's.
"""
from math import sqrt

from scipy.optimize import brentq

from _glaze_ramp import *

R = ROWS[-1]
HONEST, NOISE = R.t - 9, R.dev2 ** 2 / R.t  # the variance that one honest signer adds to a coefficient of the second part, with the rounding of its cell
PRIOR, ONES = parts(R.t, R.n, R.f, 9), np.ones(2)
left = lambda prior, seen: float(ONES @ np.linalg.inv(np.linalg.inv(prior) + seen) @ ONES)
deviation = lambda moments, n: RHO[1] * sqrt(left(PRIOR, moments * n * TAU * RHO[1] ** 2 / (HONEST * NOISE)))

rng, v = np.random.default_rng(5), HONEST * R.b ** 2
score = rng.normal(-v / 2, sqrt(v), 12000000)
total = score + rng.exponential(size=len(score)) + rng.normal(-9 * R.b ** 2 / 2, 3 * R.b, len(score))
u = (v / 2 - score[(total >= R.level) & (total < R.level + WINDOW)]) / v
rules = {"the exponential read": np.array([[1, u.mean()], [u.mean(), (u * u).mean()]]), "the test switched off": np.ones((2, 2)), "the exponential hidden, the test on": np.diag([1.0, 0.0])}
eight = left(parts(R.t, R.n, R.f, 8), np.diag([1e12, 0]))
print(f"variances beside nine corrupt signers, in hard keys: the hidden sum {PRIOR.sum():.2f}, D {PRIOR[0, 0]:.2f}, R {PRIOR[1, 1]:.2f}; the sum given D {left(PRIOR, np.diag([1e12, 0])):.3f}")
print(f"control: beside eight the sum given D keeps {eight:.3f}, at least 1; on {len(u):,} releases u has the mean {u.mean():.3f} +- {u.std() / sqrt(len(u)):.3f} and the mean square {(u * u).mean():.1f}")
COUNTS = (1e5, 1e6, 3.7e6, 1e7, 3.6e7, 1e8)
print(f"deviation left on the second part of the hidden sum (a hard key: {RHO[1]:.2f}), after " + ", ".join(f"{n:.2g}" for n in COUNTS) + " releases | releases until it is 1 and a third")
for name, m in rules.items():
    until = [f"{10 ** brentq(lambda x: deviation(m, 10 ** x) - y, 3, 12):.2g}" for y in (1, 1 / 3) if deviation(m, 1e12) < y]
    print(f"{name}: " + ", ".join(f"{deviation(m, n):.2f}" for n in COUNTS) + " | " + (", ".join(until) or "never"))

twist = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * twist)), (lambda x: (np.fft.ifft(x) / twist).real)
secret = np.linalg.cholesky(PRIOR) @ rng.normal(size=(2, 256)) * RHO[1]
d, r = fft(secret)
gram, seen, count = np.zeros((256, 2, 2)), np.zeros((256, 2), complex), 10 ** 6
for at in range(0, count, 25000):
    c = np.zeros((25000, 256))
    np.put_along_axis(c, np.argsort(rng.random(c.shape), 1)[:, :TAU], rng.choice([-1., 1.], (len(c), TAU)), 1)
    c, x = fft(c), np.stack([np.ones(len(c)), u[at:at + len(c)]], 1)
    z = c * (d + x[:, 1:] * r) + fft(rng.normal(size=c.shape) * sqrt(HONEST * NOISE))
    gram += np.einsum("kf,ka,kb->fab", abs(c) ** 2, x, x)
    seen += np.einsum("kf,ka->fa", c.conj() * z, x)
found = np.linalg.solve(gram.astype(complex), seen[..., None])[..., 0]
error = [(ifft(a) - b).std() for a, b in ((found[:, 1], secret[1]), (found[:, 0], secret[0]), (found.sum(1), secret.sum(0)))]
formula = sqrt(ONES @ np.linalg.inv(rules["the exponential read"]) @ ONES * HONEST * NOISE / TAU / count)
print(f"a regression on 10^6 sums drawn from this model, the exponential read, no prior: error on R {error[0]:.2f}, on D {error[1]:.2f}, on the sum {error[2]:.2f} +- {error[2] / sqrt(512):.2f} (formula {formula:.2f})")
ok = eight >= 1 and abs(error[2] - formula) < 3 * formula / sqrt(512) and deviation(rules["the exponential hidden, the test on"], 1e8) > 0.9 * RHO[1] > 5 * deviation(rules["the test switched off"], 1e8)
print("all checks hold" if ok else "A CHECK FAILED")
