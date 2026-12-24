# The term eps_hit of Theorem 10.6 of the recursive wallet: the chance that accidental matches move a session's quota.
# Then the sizes at which other terms of Theorems 10.4 and 10.6 reach 1, and the number of plans that multiplies Claim 11.2.
from math import exp,factorial,log2
from lookup_cost import mb
from light_wallet_reads import bits
pois=lambda m,k:exp(-m)*m**k/factorial(k)
def moved(true,false,quota):
    "the true hits fit the quota, and true and false hits together do not"
    return sum(pois(true,t)*(1-sum(pois(false,f) for f in range(quota-t+1))) for t in range(quota+1))
S=3*365                                       # sessions a year
FIRST=.2/3                                    # true first contacts a session: one payment received a day, one in five a first contact
for extra in(0,4,8):
    mu=.1/2**extra; e=moved(FIRST,mu,2); more=3*(bits(10,0,4096,mu,76800)-bits(10,0,4096,.1,76800))
    print('labels, %d more bits: %.4f false hits a session, eps 2^%.1f, %.3f a year, sum reaches 1 after %.0f months, %s MB more a day'%(extra,mu,log2(e),S*e,12/(S*e),mb(more)))
mu=128*128/2**28; e=moved(2/3,mu,4)           # 128 names, buckets of up to 128 prints of at least 28 bits; two rows a day, one received and one sent
print('tags and nullifiers: at most %.6f false hits a session, eps 2^%.1f, %.5f a year'%(mu,log2(e),S*e))
for b in(69,55): print('J^2 2^-%d reaches 1 at J = 2^%.1f'%(b,b/2))
print('No^2 2^-65 reaches 1 at No = 2^%.1f' % (65 / 2))
plans = 10 * 365 * 86400  # a year of the chain at ten payments a second; a first contact adds a channel and an address
print('a year of the chain: 2^%.1f plans, J = 2^%.1f' % (log2(plans), log2(2 * 0.2 * plans)))
WORST = -169  # log2 of the estimated failure rate of ML-KEM-1024 at the worst message
for j in (10, 27):  # the failure term of Theorem 10.4: 4 J^2 times (16 + 16 * 2^2) q^2 times that rate
    print('4 J^2 80 q^2 2^%d reaches 1 at q = 2^%.1f for J = 2^%d' % (WORST, (-WORST - log2(4 * 80) - 2 * j) / 2, j))
