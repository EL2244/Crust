# Core-SVP block sizes of the ten secrets in Section 11, at the moduli that eval.c prints.
import os, re, sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', '..', 'shared'))
from lattice_size import core_svp, lwe_block

moduli = [*map(int, re.search(r"under each secret: (.*)", open(os.path.join(here, "eval.out")).read())[1].split())]
# The first nine secrets are ternary, and their errors of deviation 3.2 are taken to be as narrow.
shapes = [(9472, (2 / 3) ** 0.5)] * 8 + [(2368, (2 / 3) ** 0.5), (888, 1.1)]
for j, (log_q, (n, sigma)) in enumerate(zip(moduli, shapes), 1):
    b = lwe_block(n, 4 * n, 2**log_q, sigma)
    print(
        f"s_{j}: dimension {n}, modulus 2^{log_q}, deviation {sigma:.2f}: block size {b}, core-SVP {core_svp(b):.0f} classical, {core_svp(b, True):.0f} quantum"
    )
# More than four samples a coefficient: all that a key publishes (s_4 covers s_2 and s_3), and eight for s_1.
for j, r in ((1, 8), (4, 9), (9, 28), (10, 16)):
    n, sigma = shapes[j - 1]
    print(f"s_{j} with up to {r} samples a coefficient: block size {lwe_block(n, r * n, 2 ** moduli[j - 1], sigma)}")
