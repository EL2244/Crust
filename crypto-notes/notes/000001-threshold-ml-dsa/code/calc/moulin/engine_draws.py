#!/usr/bin/env python3
"""Constants in the proofs of Lemmas 10, 13 and 14 of proofs/moulin-unaided-engine.md: the finite sampler, the lattice commitment's term and the lanes.

Run: python3 engine_draws.py           prints each figure and whether its condition holds
     python3 engine_draws.py --plant   changes one constant at a time; each change must fail a condition
It needs mpmath. Logarithms are base 2.
"""
import sys
import mpmath as mp

mp.mp.prec = 400
L2 = lambda x: mp.log(mp.mpf(x), 2)
two = mp.mpf(2)


def sm(s):
    return 2 * mp.nsum(lambda j: mp.e ** (-2 * mp.pi**2 * s**2 * j**2), [1, mp.inf])


def distance(sigma, c0, c1):
    """Statistical distance of two discrete Gaussians of one width, summed directly."""
    js = range(int(-40 * sigma) - 2, int(40 * sigma) + 3)
    w0, w1 = ([mp.e ** (-(j - c) ** 2 / (2 * sigma**2)) for j in js] for c in (c0, c1))
    z0, z1 = sum(w0), sum(w1)
    return sum(abs(a / z0 - b / z1) for a, b in zip(w0, w1)) / 2


def figures(rounds=2**14, bits=512, window=64, grid=640, row=150, given=480, rows=176, pb1=17 * 2**127, keys=2**22 + 1):
    out = []
    hold = lambda name, value, bound: out.append((name, value, bound, value < bound))
    # Lemma 10. The window has N integers, N a power of 2 with window * sigma <= N < 2 * window * sigma, and sigma >= 1.
    reach = mp.mpf(window) / 2 - 1  # it holds every integer within reach * sigma of the centre
    total = mp.sqrt(2 * mp.pi) * (1 - sm(1))  # least total weight over sigma
    outside = 2 * mp.e ** (-reach**2 / 2) * (1 + 1 / reach) / total
    hold("log2 mass outside the window", L2(outside), -693)
    accept = total * (1 - outside) / (2 * window)
    hold("minus the chance that a round accepts", -accept, mp.mpf("-0.01958"))
    none = (1 - accept) ** rounds
    hold("log2 chance that no round accepts", L2(none), mp.mpf("-467.4"))
    compare = rounds * two ** (1 - bits)
    hold("log2 chance that a comparison differs from the exact one", L2(compare), mp.mpf("-496.9"))
    draw = none + compare + outside
    hold("log2 error of one draw", L2(draw), -467)
    rounding = 2 / (mp.sqrt(2 * mp.pi) * two**grid) + two ** (-10 * grid)  # the last term bounds sm(2^grid)
    hold("log2 distance of a rounded normal from the discrete Gaussian", L2(rounding), -640)
    hold("log2 failure of one finite normal", L2(draw + rounding), -466)
    f = (1 + sm(1)) / (1 - sm(1))
    second = 2 * (f * mp.e ** mp.mpf("0.5") - 1)
    hold("second moment about the centre over sigma^2", second, mp.mpf("1.3"))
    hold("cost of a unit shift", mp.sqrt(second) / 2, mp.mpf("0.58"))
    worst = max(distance(s, c, c + y) / y for s in (mp.mpf(1), mp.mpf("1.5"), mp.mpf(4)) for c in (mp.mpf(k) / 8 for k in range(8)) for y in (two**-20, mp.mpf("0.25")))
    hold("cost of a unit shift, summed at 48 points", worst, mp.sqrt(second) / 2)
    shift = two ** (row + 12 - grid - 1) + two ** (24 - given) * window
    hold("log2 move of a centre", L2(shift), mp.mpf("-449.9"))
    hold("log2 cost of a draw with its own normals charged to it", L2(2**24 * two**-466 + two**-466 + mp.mpf("1.29") * shift), -400)
    # After Lemma 13.
    hold("log2 384 (Q_c + 1) 2^-257", L2(384 * (keys + 1) * two**-257), -226)
    # Lemma 14, the lanes.
    P, n, bdi = 240 * 8380417 * 2**13 + 1, 16384, 254892
    first = mp.sqrt(rows * n) * P / 2
    r = 5 * bdi * 128 * mp.sqrt(pb1) / 5  # lr_1 exceeds len_1
    hold("log2 length of the row on the noises", L2(first), mp.mpf("53.7"))
    hold("minus log2 r", -L2(r), mp.mpf("-90.5"))
    hold("log2 of their ratio", L2(first / r), -36)
    hold("sum of the 24 squares over r^2", 21 + 3 * (1 + first / r) ** 2, mp.mpf("24.03"))
    return out


def report(out, show=True):
    if show:
        for name, v, b, ok in out:
            print(("pass " if ok else "FAIL ") + name, mp.nstr(v, 10), "against", mp.nstr(b, 10))
    return [x for x in out if not x[3]]


if __name__ == "__main__":
    if "--plant" in sys.argv:
        if report(figures(), show=False): sys.exit("a check fails with no plant")
        missed = 0
        for k, v in dict(rounds=2**13, bits=470, window=32, grid=600, row=260, given=420, rows=2**10, pb1=2**60, keys=2**23).items():
            bad = report(figures(**{k: v}), show=False)
            print("plant", k, "->", "fails " + bad[0][0] if bad else "MISSED")
            missed += not bad
        sys.exit(1 if missed else 0)
    bad = report(figures())
    print("all conditions hold" if not bad else "%d conditions fail" % len(bad))
    sys.exit(1 if bad else 0)
