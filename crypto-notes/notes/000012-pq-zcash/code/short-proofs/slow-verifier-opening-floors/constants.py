# The numerical steps of the lower bound, and the size at which the bound takes effect.
from math import log, exp, e, log2, floor


# Lemma 4. xi = max(1 - 1/chi, -1), against the integrand of the divergence.
def d(x):
    return x * log(x) - x + 1


x = exp(-2 / 1.26)  # minimizes the convex function 1.26 d(chi) - (1 - 2 chi)
slack = 1.26 * d(x) - (1 - 2 * x)
second = 0.5 / d(0.5)  # chi xi^2 / d(chi) peaks at chi = 1/2
moment = 1.26 + (e - 2) * 3.26
assert slack > 0 and second <= 3.26 and moment <= 3.61
print('Lemma 4: slack in the mean %.4f, second moment %.4f, log-moment %.4f' % (slack, second, moment))

# Theorem 1. In Lemma 3 the terms other than the drop add up to at most m (1/4096 + 1/200) lambda.
print(
    'Theorem 1: tau*Phi in units of lambda/700 %.4f; exponent of the forgery per lambda at lambda=2000 %.4f'
    % (8.1 / 2**13 * 700, (4.61 / 700 + 2 / 200) / 0.1 + (2 * log2(10) + 3) / 2000)
)
print(
    'Theorem 1: learner stopped %.5f; streams with a shared point %.4f; entropy drop per lambda %.4f'
    % (1 / (50 * log2(e)), 1 - 0.23 - exp(-4) - 0.014, 0.73 / 2 * 0.44 - 1 / 4096 - 1 / 200)
)

# Section 4, with N = n and S = lambda.
steps = floor(8 * (0.79 + 2)) + 1
lg_n = 19
while True:
    lam = 1.79 * 2000 * (lg_n + 1) + 2  # puts the second term above 0.79 lambda
    if lg_n - log2(2 * lam) >= steps * log2(2**13 * 3.79):
        break
    lg_n += 1
print('Theorem 1 passes 0.79 lambda at n = 2^%d, S = lambda = %.1e' % (lg_n, lam))
