"""The four Module-LWE sets, read as plain LWE, and published costs of lattice reduction. All costs are base-2 logarithms.

  [AS22]    Albrecht, Shen, ePrint 2022/656, section 6: the cost models CC, CN, C0, GE19, QN and Q0;
  [CMST]    Carrier, Meyer-Hilfiger, Shen, Tillich, ePrint 2022/1750, Lemma 2.7: reduction, then one sieve;
  [AGPS20]  Albrecht, Gheorghiu, Postlethwaite, Schanck, ePrint 2019/1161: the cost of a sieve, here by the lines
            2^(a s + b) that the lattice estimator fits to it with the improvement of MATZOV, 2022, section 6 (sieve.out).
"""
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SUITES = json.load(open(HERE + "/../../suites.json"))["suites"]
LINES = {name.split("-")[1]: (float(a), float(b)) for name, a, b in (x.split(" | ") for x in open(HERE + "/sieve.out").read().splitlines()[1:])}
# degree, rank, modulus, ring samples; secret and error are centred binomial with eta = 2
SETS = {s["name"]: (s["deg"], s["n"], int(s["q"]), s["n"] + s["m"]) for s in SUITES}
ETA = 2
SIEVE_OUTPUT = 0.2075  # a sieve in dimension s returns 2^(0.2075 s) vectors
add = np.logaddexp2


def lwe(name):
    """(unknowns, samples, modulus, eta)."""
    degree, rank, q, samples = SETS[name]
    return degree * rank, degree * samples, q, ETA


def log_delta(b):
    """log2 of the root Hermite factor of BKZ-b ([CMST], equation 2.13)."""
    return (np.log2(np.pi * b) / b + np.log2(b / (2 * np.pi * np.e))) / (2 * (b - 1))


class Core:
    """One call of a sieve in dimension b reduces the basis and returns the vectors."""

    def __init__(self, a):
        self.a = a

    def run(self, b, d):
        """(cost of a reduction with its sieve, dimension of the sieve)."""
        return self.a * b + 0 * d, b + 0 * d


class Gates:
    """Progressive BKZ with dimensions for free, then a sieve in the dimension that costs as much ([CMST], Lemma 2.7)."""

    LOOP = -np.log2(1 - 2 ** -0.292)  # C_prog

    def __init__(self, a, b):
        self.a, self.b = a, b

    def run(self, b, d):
        free = b * np.log(4 / 3) / np.log(b / (2 * np.pi * np.e))
        calls = self.LOOP + np.log2(d - b)
        sieve = np.floor(b - np.floor(free) + calls / self.a)
        return self.LOOP + self.b + add(calls + self.a * (b - free), self.a * sieve), sieve


MODELS = {
    "CC": Gates(*LINES["classical"]),  # classical gates
    "CN": Gates(*LINES["naive_classical"]),  # classical queries
    "C0": Core(0.292),
    "G": Gates(*LINES["g"]),  # quantum sieve, in logical gates
    "GE19": Gates(*LINES["ge19"]),  # quantum sieve with error correction
    "QN": Gates(*LINES["naive_quantum"]),  # quantum queries
    "Q0": Core(0.257),
}
