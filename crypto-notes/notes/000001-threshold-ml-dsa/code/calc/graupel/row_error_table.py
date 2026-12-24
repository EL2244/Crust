"""The table of a row's error in key generation (specs/graupel-keygen.md section 3): the discrete Gaussian of
variance 25.92, cut at 60, built as the signing specification builds Gauss's table (section 10). It prints the tails
as Rust literals, and the check values that code/graupel/keygen's test meets. Use: python3 row_error_table.py"""
from mpmath import mp, mpf, exp, floor

mp.prec = 400
TOP, VARIANCE = 60, mpf('25.92')
g = [exp(-mpf(k) ** 2 / (2 * VARIANCE)) for k in range(TOP + 1)]
total = 1 + 2 * sum(g[1:])
mass = [int(floor(mpf(2) ** 128 * g[k] / total)) for k in range(TOP + 1)]
tails = [sum(mass[i] for i in range(k + 1, TOP + 1)) for k in range(TOP)]
for k in range(0, TOP, 3):
    print("    " + ", ".join("0x%032x" % t for t in tails[k:k + 3]) + ",")
print("tail_0 =", hex(tails[0]), "tail_59 =", tails[59])
