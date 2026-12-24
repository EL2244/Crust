# Core-SVP block sizes of the lattice instances in Section G, by the formulas of code/shared/lattice_size.py.
# Ring structure is ignored, and unequal scales of secret and noise are divided out of the modulus.
# Where samples are plentiful, the estimate may use up to twice the secret's dimension, or six times for the prehash.
import contextlib, io, os, sys
from math import ceil, log, log2, pi, sqrt
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../shared"))
from lattice_size import lwe_block, sis_block_l2
import fold_shape, lane_shapes

with contextlib.redirect_stdout(io.StringIO()):
    lanes, folds = lane_shapes.shapes(), fold_shape.shape()

def lwe(name, n, m, q, sigma): print(name, "->", lwe_block(n, m, q, sigma), flush=True)

def prehash(name, Q, norm2):
    """Two levels, n_1 = 4096 and n_2 = 512, with the noise of Lemma C2. The dual attack needs a kernel vector of norm about 10 beta."""
    digits = 4096*ceil(log2(Q)/3)
    for level, n, beta in ((1, 4096, sqrt(norm2)), (2, 512, sqrt(digits*11//2))):
        sigma = Q*sqrt(log(2))/(2*pi*beta)
        print("%s: prehash level %d, norm 2^%.1f, noise 2^%.1f -> primal %d, dual %d"
              % (name, level, log2(beta), log2(sigma), lwe_block(n, 6*n, Q, sigma), sis_block_l2(n, 8*n, Q, 10*beta)), flush=True)

# Lanes: ternary trapdoors of variance 1/2; hiding at width sqrt(2) eta.
hiding = sqrt(2)*5.39/sqrt(2*pi)
for s in lanes:
    e, name = s["l"] - 1, "lanes " + s["name"]
    lwe(name + ": planted wire key", s["n"], s["m0"], s["Q"]/s["d"], sqrt(1/2))
    lwe(name + ": planted ring key", e*s["n2"], 2*e*s["n2"], s["Q"]/s["d2"], sqrt(1/2))
    lwe(name + ": hiding of the wires", s["m0"], 2*s["m0"], s["Q"]/s["d1"], hiding)
prehash("lanes " + lanes[0]["name"], lanes[0]["Q"], lanes[0]["bh"])

# Scalar folds: degree 1018, three key rows and the encryption row.
N, q = 1018, fold_shape.q
lwe("scalar folds: encryption row", 3*N, 6*N, q, sqrt(3/2))
lwe("scalar folds: hiding", 4*N, 4*N, q, sqrt(2/3))
print("scalar folds: Module-SIS, norm 2^%.1f ->" % log2(folds["rho"]), sis_block_l2(3*N, 12*N, q, folds["rho"]))
prehash("scalar folds", q, folds["bh"])
