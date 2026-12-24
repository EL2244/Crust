#!/usr/bin/env python3
"""The errors of Glaze's fixed point against exact reals (mpmath, 256 bits), on the file that tests/precision.rs writes.
Run: python3 precision.py FILE

The normal values and the radius are read as drawn (vectors/exact.txt tests their samplers). Each line gives log2 of
the largest error seen beside the bound that specs/glaze.md, section 2, asks for; vectors are measured in Euclidean norm.
The control rounds the direction to 64 bits and must miss its bounds. The errors of kappa^-1 and of Gamma phi at the roots
(Close in lean/ties/Refine/Glaze/Statement/Parts/Errors.lean) must lie under 2^-71 on all keys but the last, a short rest that
passes the check. There the larger error must lie between 3 * 2^-72, at which the bound of Centres in that file reaches 2^-44,
and the proved 75,100 units of 2^-81. Exit 0: all bounds hold, the table of the specification prints these bounds and errors,
and the control fails.
"""
import json
import re
import sys
from pathlib import Path

from mpmath import fdot, log, mp, mpc, mpf, sqrt

mp.prec = 256
N = 256
ROOT = [mp.expjpi(mpf(e) / N) for e in range(2 * N)]
UNIT = log(2) / (3 * 2**37)
ASKED = {"direction": -75.8, "O a^ at the computed a^": -69.5, "g": -64.9, "score at the computed g, nats": -77.9,
         "score, nats": -65.6, "score plus dither, units": -56, "centres": -44.1}


def fft(a, step):
    """The sums over i of a_i ROOT[step i k], for k below len(a)."""
    if len(a) == 1:
        return a
    even, odd = fft(a[0::2], 2 * step), fft(a[1::2], 2 * step)
    odd = [ROOT[step * k % (2 * N)] * v for k, v in enumerate(odd)]
    return [e + o for e, o in zip(even, odd)] + [e - o for e, o in zip(even, odd)]


def values(a):
    return fft([ROOT[i] * x for i, x in enumerate(a)], 2)


def coefficients(v):
    return [(x * ROOT[-i % (2 * N)]).real / N for i, x in enumerate(fft(v, -2))]


def real(v, bits):
    return [mpf(x) / 2**bits for x in v]


def gap(a, b):
    return sqrt(mp.fsum((x - y) ** 2 for x, y in zip(a, b, strict=True)))


def turn(reflections, y):
    z = [-x if v[0] > 0 else x for x, v in zip(y, reflections)]
    for t in reversed(range(len(y))):
        v = reflections[t]
        alpha = 2 * fdot(v, z[t:]) / sum(x * x for x in v)
        z[t:] = [x - alpha * e for x, e in zip(z[t:], v)]
    return z


def scale(case):
    return 9**6 * 6 / (case["m0"] * log(2))


def score(case, kc, g):
    s, b = scale(case), case["b"]
    return -(fdot(kc, g[:N]) + sqrt(b * b - sum(x * x for x in kc)) * g[N]) / s - (b / s) ** 2 / 2


def centres(case, g):
    """The exact centres at g, the least value of kappa, and the errors of the stages."""
    var = [mpf(a) / b for a, b in case["var"]]
    var = [var[0]] * 5 + [var[1]] * 6
    kappa = [v.real for v in values([k / scale(case) for k in case["kappa"]])]
    x = [[v / case["scale"] for v in values(p)] for p in case["x"]]
    n0 = [values(p) for p in case["n0"]]
    gamma = [sum(abs(p[k]) ** 2 / s for p, s in zip(x, var)) for k in range(N)]
    phi = [1 / (k * k * (1 + sqrt(1 - c / (k * k)))) for k, c in zip(kappa, gamma)]
    w = [sum(p[k].conjugate() * n[k] / s for p, n, s in zip(x, n0, var)) for k in range(N)]
    h = [v / k - f * u for v, k, f, u in zip(values(g[:N]), kappa, phi, w)]
    exact = [n + y for p, q in zip(x, case["n0"]) for n, y in zip(q, coefficients([a * b for a, b in zip(p, h)]))]
    kept = lambda name: [v * case["scale"] for v in values(real(case[name], 96))]
    stages = (max(abs(a * k - 1) for a, k in zip(kept("inverse"), kappa)),
              max(c * abs(a - f) for a, f, c in zip(kept("phi"), phi, gamma)), gap(real(case["w"], 96), coefficients(w)))
    return exact, min(kappa), stages


def lg(x):
    return float(log(x, 2))


data = json.load(open(sys.argv[1]))
seen, control, close = {name: mpf(0) for name in ASKED}, {}, []
for case in data["cases"]:
    for place, lat in enumerate(case["latents"]):
        normals, computed, rho = real(lat["normals"], 80), real(lat["direction"], 80), mpf(lat["rho"]) / 2**64
        direction = [x / sqrt(fdot(normals, normals)) for x in normals]
        assert lat["a"] == [int(mp.nint(x * 2**12)) for x in direction]
        g = [rho * x for x in turn(case["reflections"], direction)]
        dither = mpf(lat["z"]) / 2**94 - mpf(2) ** -29
        sent = mpf(lat["units"]) / 2**56 * UNIT - dither
        errors = {"direction": gap(computed, direction),
                  "O a^ at the computed a^": gap(real(lat["turned"], 80), turn(case["reflections"], computed)),
                  "g": gap(real(lat["g"], 80), g),
                  "score at the computed g, nats": abs(sent - score(case, lat["kc"], real(lat["g"], 80))),
                  "score, nats": abs(sent - score(case, lat["kc"], g))}
        if place == 0:
            exact, least, stages = centres(case, g)
            got = real([c for p in case["centres"] for c in p], 64)
            errors["centres"] = gap(got, exact)
            close.append(max(stages[:2]))
            print("%-24s radius %.2f, least kappa 2^%.2f: kappa^-1 (relative) 2^%.1f, Gamma phi 2^%.1f, w 2^%.1f; centres 2^%.1f, largest entry 2^%.1f"
                  % (case["name"], rho, lg(least), *map(lg, stages), lg(errors["centres"]), lg(max(abs(a - b) for a, b in zip(got, exact)))))
        if not control:
            coarse = real([(x + 2**15) >> 16 for x in lat["direction"]], 64)
            rough = [rho * x for x in turn(case["reflections"], coarse)]
            control = {"direction": gap(coarse, direction), "g": gap(rough, g), "centres": gap(centres(case, rough)[0], exact)}
        for name, e in errors.items():
            seen[name] = max(seen[name], e)
seen["score plus dither, units"] = max(abs(mpf(u) / 2**56 - (mpf(t) / 2**80 + mpf(z) / 2**94 - mpf(2) ** -29) / UNIT)
                                       for t, z, u in data["sums"])
for name, bound in ASKED.items():
    print("%-32s 2^%.1f against 2^%.1f: %s" % (name, lg(seen[name]), bound, "holds" if lg(seen[name]) <= bound else "FAILS"))
missed = all(lg(e) > ASKED[name] for name, e in control.items())
print("control, a direction of 64 bits: " + ", ".join("%s 2^%.1f" % (n, lg(e)) for n, e in control.items()) + (": fails" if missed else ": NOT SEEN"))
split = max(close[:-1]) <= mpf(2) ** -71 and mpf(3) / 2**72 < close[-1] <= mpf(75100) / 2**81
print("kappa^-1 and Gamma phi: 2^%.1f on the short rest, at most 2^%.1f on the others: %s"
      % (lg(close[-1]), lg(max(close[:-1])), "holds" if split else "FAILS"))
table = re.findall(r"^\|.*2\^\{(-[0-9.]+)\}\S+ \| \S+2\^\{(-[0-9.]+)\}\S+ \|$", (Path(__file__).resolve().parents[4] / "specs/glaze.md").read_text(), re.M)
printed = [(float(a), b) for a, b in table] == [(bound, "%.1f" % lg(seen[name])) for name, bound in ASKED.items()]
print("the table of the specification " + ("prints these figures" if printed else "DIFFERS"))
sys.exit(0 if missed and split and printed and all(lg(seen[name]) <= bound for name, bound in ASKED.items()) else 1)
