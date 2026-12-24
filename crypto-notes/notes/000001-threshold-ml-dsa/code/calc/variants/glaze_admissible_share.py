#!/usr/bin/env python3
"""Run: python3 glaze_admissible_share.py   (needs cc, numpy, scipy and mpmath; about eight core-minutes)

The share p of admissible values of the commitment hash, for Lemma N2 (d) and the bound 64 p in section 3 of
proofs/glaze-centred.md. The values are the numbers from 0 to 2 10^7 - 1, in 48 or 64 bytes. Each goes through
SampleInBall of FIPS 204, on SHAKE256, and the test in integers of specs/glaze.md, section 8. The errors take SHAKE256 as
ideal. The reference in Python must give the same verdicts on the first 300 values. The control takes the bound of the
other format.
"""
import ctypes
import hashlib
import subprocess
import sys
import tempfile
from importlib import import_module
from math import sqrt
from multiprocessing import Pool
from pathlib import Path

from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs/reference"))
C = import_module("glaze_centred")
DRAWS, PART, BYTES = 2 * 10**7, 10**5, 136
SOURCE = """
/* For each string of 136 bytes: sum u_i^2 - tau^2 for u = c c*, or -1 if SampleInBall needs more bytes. */
void spreads(const unsigned char *b, long count, int tau, int *out)
{
    for (long n = 0; n < count; n++, b += 136) {
        int c[256] = {0}, u[256] = {0}, place[64], m = 0, at = 8, sum = -tau * tau;
        for (int i = 256 - tau; i < 256 && at < 136; i++) {
            while (at < 136 && b[at] > i) at++;
            if (at == 136) break;
            int j = b[at++], bit = i - 256 + tau;
            c[i] = c[j];
            c[j] = 1 - 2 * (b[bit / 8] >> bit % 8 & 1);
        }
        for (int i = 0; i < 256; i++) if (c[i]) place[m++] = i;
        for (int i = 0; i < m; i++)
            for (int j = 0; j < m; j++) {
                int d = place[i] - place[j], s = c[place[i]] * c[place[j]];
                if (d >= 0) u[d] += s; else u[d + 256] -= s;
            }
        for (int i = 0; i < 256; i++) sum += u[i] * u[i];
        out[n] = m == tau ? sum : -1;
    }
}
"""
FOLDER = tempfile.TemporaryDirectory()
subprocess.run(["cc", "-O2", "-shared", "-fPIC", "-o", f"{FOLDER.name}/spreads.so", "-x", "c", "-"], input=SOURCE, text=True, check=True)
LIBRARY = ctypes.CDLL(f"{FOLDER.name}/spreads.so")


def spreads(form, start, count):
    tau, size, out = C.FM[form][2], C.FM[form][5], (ctypes.c_int * count)()
    strings = b"".join(hashlib.shake_256(n.to_bytes(size, "little")).digest(BYTES) for n in range(start, start + count))
    LIBRARY.spreads(strings, ctypes.c_long(count), tau, out)
    assert min(out) >= 0
    return out


def part(job):
    """The counts of values under the bound of each format."""
    out = spreads(*job, PART)
    return [sum(10**4 * v <= C.FM[form][6] ** 2 for v in out) for form in (65, 87)]


def least(p):
    """The least mass of a pick, in units of 2^-kappa_c."""
    return (1 - (1 - p) ** 64) / (16 * p)


if __name__ == "__main__":
    print(f"the least mass of a pick is 0.3 at p = {brentq(lambda p: least(p) - 0.3, 0.1, 0.9):.4f}")
    for at, form in enumerate((65, 87)):
        tau, size, bound = C.FM[form][2], C.FM[form][5], C.FM[form][6]
        balls = (C.ball(n.to_bytes(size, "little"), tau) for n in range(300))
        assert [sum(v * v for v in C.mul(c, C.adjoint(c))) - tau * tau for c in balls] == list(spreads(form, 0, 300))
        with Pool() as pool:
            counts = [sum(column) for column in zip(*pool.map(part, [(form, start) for start in range(0, DRAWS, PART)]))]
        p, other = counts[at] / DRAWS, counts[1 - at] / DRAWS
        error = sqrt(p * (1 - p) / DRAWS)
        print(f"ML-DSA-{form}, weight {tau}, bound {bound / 100:.2f}: {counts[at]:,} of {DRAWS:,}, p = {p:.5f}, standard error {error:.5f};"
              f" at three errors more, least mass {least(p + 3 * error):.3f} and 64 p = {64 * (p + 3 * error):.2f}")
        print(f"control, the other bound: p = {other:.5f}, least mass {least(other):.3f}, a void pick has chance {(1 - other) ** 64:.3f}")
