"""Rows with estimates, and the widths of Lemmas E1 and E2 over several generations."""
from math import comb, exp, log, pi, sqrt

from _mldsa import SETS
from _renyi import Row

PS = SETS[65]
# Name, generations, runs that the row is sized for, and the line: T N vp1 vp2 K V hid lnMZ nom tilt off nb ve1 ve2 wout win.
ROWS = [
    ("suite 7", 1, 1, "3 5 47899 1990 10 150200000 21618 172340000000 456400000 34 -41025384416 9 213 144 133067 50051"),
    ("suite 7", 1, 1, "4 7 44065 1852 25 123700000 22741 679210000000 2078000000 32 -38770903018 10 440 296 163119 48241"),
    ("renewal", 2, 1, "3 5 95520 4037 18 165600000 22662 263680000000 911600000 28 -34403000000 9 426 286 133618 50043"),
    ("renewal", 4, 1, "3 5 195607 8222 47 174600000 23250 396780000000 1858000000 28 -34403000000 10 867 583 133672 50042"),
    ("renewal", 2, 1, "4 7 87703 3678 76 133900000 23621 1043900000000 4452000000 30 -34893000000 10 882 594 162889 48320"),
    ("one matrix", 1, 32, "3 5 62340 2621 12 160800000 22342 210420000000 639500000 30 -34390000000 9 279 188 133349 50047"),
    ("one matrix", 1, 1024, "3 5 85607 3597 17 164600000 22595 250270000000 875700000 30 -34564000000 9 382 257 133455 50046"),
    ("one matrix", 1, 32, "4 7 57265 2403 39 129500000 23245 825930000000 2927000000 28 -32177000000 10 577 389 162833 48340"),
]


def parse(line):
    v = [int(x) for x in line.split()]
    row = Row(PS, v[0], v[1], (v[2] / 256, v[3] / 256), *v[4:12])
    row.noise, row.w_out, row.w_in = v[12:14], v[14], v[15]
    return row


def theta(v): return 2 * sum(exp(-2 * pi * pi * v * k * k) for k in range(1, 200))


def widths(row, seen, part, gap_scale=1.0, noises=1):
    """For a hidden piece seen through this many generations: its posterior variance, the gap, sigma_0 and the
    logarithm of the factor of Lemma E2, for one coefficient of this part. noises counts the noises on each sum."""
    prior, scale = row.dist[part], (1, 4)[part]
    noise = [(scale, row.noise[part])] * (comb(row.n - row.t + 1, 2) * seen * noises)
    given = noise + [(1, prior)] * (seen - 1)  # the noises first, then the differences of hidden pieces
    post = 1 / (1 / prior + sum(g * g / v for g, v in given))
    gap = max((scale * post / row.noise[part]) ** 2, 2**-10) * gap_scale**2
    total, acc = 0.0, gap
    for c, v in [(g * post / v, v) for g, v in given] + [(1 - post / prior, prior)]:
        total += log(1 + theta(1 / (1 / v + c * c / acc)))
        acc += c * c * v
    base = post - gap
    total += log(1 + theta(acc)) + log(1 + theta(4096 * base)) - log(1 - theta(post)) - log(1 - theta(4096 * base * gap / post))
    return post, sqrt(gap), sqrt(base), total


def grid_cost(row, seen, gap_scale=1.0):
    return PS.n1 * widths(row, seen, 0, gap_scale)[3] + PS.n2 * widths(row, seen, 1, gap_scale)[3]

