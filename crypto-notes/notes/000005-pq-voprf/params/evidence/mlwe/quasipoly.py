#!/usr/bin/env python3
"""Evaluates the hypotheses and bounds of Theorem 9.1, Theorem C(a) and Remark 23.9 of 'Galactic quasi-polynomial quantum algorithms
for integral and module lattices' on the suites, ML-KEM and ML-DSA. The paper's notation: n ring degree, d rank, m samples, k = d + m.
All logarithms printed are log2. usage: quasipoly.py > quasipoly.out"""
import json, os
from math import log, log2, sqrt

# name, n, d, max samples, q, sigma_s, sigma_e, B (|x| <= B sigma)
S = json.load(open(os.path.dirname(os.path.abspath(__file__)) + "/../../suites.json"))["suites"]
SETS = [*((s["name"], s["deg"], s["n"], s["n"] + s["m"], int(s["q"]), 1, 1, 2) for s in S),
        ("ML-KEM-512", 256, 2, 2, 3329, sqrt(1.5), sqrt(1.5), 3 / sqrt(1.5)),
        ("ML-KEM-768", 256, 3, 3, 3329, 1, 1, 2),
        ("ML-KEM-1024", 256, 4, 4, 3329, 1, 1, 2),
        ("ML-DSA-65 (t0 known)", 256, 5, 6, 8380417, sqrt(20 / 3), sqrt(20 / 3), 4 / sqrt(20 / 3))]

def v(J): return (J + 1) ** ((J + 1) / (2 * J)) / sqrt(J)
def Jof(g):
    J = 1
    while v(J) >= g: J += 1
    return J

for name, n, d, mm, q, ss, se, B in SETS:
    t0, lq = 10 * (log(n) + 2), log2(q)
    print(f"== {name}: n={n} d={d} log q={lq:.2f}")
    for m in range(1, mm + 1):
        k = d + m
        large = lq * d * m / k - (1 + k * log2(t0))          # theta_q <= 2; >= 0 means it holds
        ratio = se * sqrt(k * n) / q ** (m / k)               # sigma sqrt(kn) / q^(m/k)
        t91 = large >= 0 and 3 * ratio <= 1
        f91 = log2(13 * 1.5 ** k * log(2 * q)) - n / (10 * B ** 4) / log(2)
        # Theorem C(a), unique output (gamma0 > 2): largest eta <= 1 with 2^eta * 2 * ratio < 1
        eta = min(1.0, log2(1 / (2 * ratio))) if ratio < 0.5 else None
        if eta:
            a = log2(12 * 1.5 ** k * log(2 * q)) - eta * n / 5 / log(2)
            b = -eta ** 2 * k * n / B ** 4 / log(2)
            fC = f"{max(a, b):7.1f}"
        else:
            fC = "      -"
        ks = "-" if ratio >= 1 else max(k + 1, 2 * Jof(1 / ratio) - 1)   # eta -> 0
        print(f"  m={m:2d} k+1={k+1:2d} large-modulus slack {large:7.1f}  ratio {ratio:9.3g}  Thm9.1 ineqs {str(t91):5}"
              f"  9.1 failure bound 2^{f91:5.1f}  C(a) unique failure 2^{fC}  k*(eta->0) {ks}"
              f"  sampler rank > 2^{52 * (k + 1) ** 2 * log2(n):.0f}")
    k = d + mm
    print(f"  noise that leaves (Small ratio) for all m <= {mm}: sigma >= {q ** (mm / k) / sqrt(k * n):.4g};"
          f" for m = d: sigma >= {sqrt(q / (2 * d * n)):.4g}; at sigma = 1, m = d: d n >= q/2 = 2^{lq - 1:.1f}")
    print(f"  Theorem 9.1 failure bound < 1 needs n > {10 * B ** 4 * log(13 * 1.5 ** (d + 1) * log(2 * q)):.0f} already at m = 1")
