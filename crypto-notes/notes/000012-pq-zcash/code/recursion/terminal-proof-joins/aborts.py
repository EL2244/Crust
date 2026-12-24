#!/usr/bin/env python3
"""Section 7: the probability that the terminal's honest prover finds no nonce or meets a refused challenge.

Hash values are taken as uniform. The limits are those of short-proofs/recursive-backend-block-proof,
and the rounds are those that bounds/round_errors.py lists there for each shape. The event Good of the mask and
the failures inside a sorted tree (short-proofs/terminal-proof-dials/bounds.py) are left out.
"""
import contextlib, io, random, runpy, sys
from functools import lru_cache
from math import comb, exp, log1p, log2
from multiprocessing import Pool
from pathlib import Path
import numpy as np

TERMINAL = Path(__file__).resolve().parents[2] / "short-proofs/recursive-backend-block-proof"
numbers = lambda s: [int(v) for v, _, k in (t.partition("x") for t in s.split(",")) for _ in range(int(k or 1))]
miss = lambda p, tries: exp(tries * log1p(-p))  # no success in that many tries


def rounds(shape):
    """The global parameters, the layers, and (name, threshold) for each round."""
    sys.argv = ["round_errors.py", str(shape)]
    with contextlib.redirect_stdout(io.StringIO()):
        v = runpy.run_path(str(TERMINAL / "bounds/round_errors.py"))
    return v["g"], v["ly"], [(name, thr) for name, _, thr in v["R"]]


@lru_cache(None)
def within_cap(arity, height, trees, q, cap):
    """The probability that q distinct uniform leaves have at most cap inner nodes above them."""
    n, need = trees * arity**height, q * height - cap  # the paths must share at least need nodes
    if need <= 0:
        return 1

    def power(a, k):  # a[j][c]: weight of the ways to take j leaves whose paths share c < need nodes
        r = a
        for _ in range(k - 1):
            r = [sum(np.convolve(r[i], a[j - i])[:need] for i in range(j + 1)) for j in range(q + 1)]
        return r

    a = [np.zeros(need) for _ in range(q + 1)]
    a[0][0], a[1][0] = 1, 1 / n
    for _ in range(height):
        a = power(a, arity)
        a = [np.concatenate((np.zeros(max(j - 1, 0)), x))[:need] for j, x in enumerate(a)]
    return 1 - power(a, trees)[q].sum() / (comb(n, q) / n**q)


def sorted_levels(p):
    """For each height above the positional ones: nodes, zero bits, low bits sent raw, Golomb parameter."""
    dep, jb, gv, gw = numbers(p["dep"]), int(p["jb"]), int(p["gv"]), int(p["gw"])
    n, out = len(dep) << dep[0], []
    for h in range(jb, dep[0] + 1):
        count = n >> h
        zero = max(0, min(gv, gw - ((count - 1) | 1).bit_length())) if h > jb else 0
        raw = 186 + 64 - count.bit_length() - zero
        out.append((count, zero, raw, (693 << (256 - zero - raw)) // 1000 // (count + 1)))
    return n, out


@lru_cache(None)
def sorted_rate(dep, jb, gv, gw, q, cap, trials=4000):
    """Simulated share of the draws of positions whose coded paths fit the cap."""
    n, levels = sorted_levels(dict(dep=dep, jb=jb, gv=gv, gw=gw))
    rng, good = random.Random(1), 0
    for _ in range(trials):
        c, length = sorted(rng.sample(range(n), q)), 0
        for _ in range(int(jb)):
            up = sorted({x >> 1 for x in c})
            length += 256 * (2 * len(up) - len(c))
            c = up
        for count, zero, raw, m in levels[:-1]:
            units, c = 2 ** (256 - zero - raw), sorted(rng.sample(range(count), len(c)))
            k, i, up = (m - 1).bit_length(), 0, 0
            while i < len(c):
                if i + 1 < len(c) and (c[i + 1] - c[i]) * units < 58 * m * (count + 1):
                    length += 1  # the flag that says whether the next node is the sibling
                if i + 1 < len(c) and c[i + 1] == c[i] ^ 1:
                    i += 1
                else:
                    gap = int(units * (1 - rng.random() ** (1 / count)))
                    length += 2 + gap // m + k - (gap % m < 2**k - m) + raw
                i, up = i + 1, up + 1
            c = range(up)
        length += (levels[-1][0] - len(c)) * (256 - levels[-1][1])
        good += length <= cap
    return good / trials


def cap_rate(p, first_level, last):
    """The probability that a draw of positions meets the layer's cap."""
    if first_level:
        dep, q, cap = numbers(p["jdep"]), int(p["jq"]), int(p["jnodes"])
    elif not last:
        dep, q, cap = numbers(p["dep"]), int(p["q"]), int(p["nodes"])
    elif "gst" in p:
        return sorted_rate(p["dep"], p["jb"], p["gv"], p["gw"], int(p["q"]), int(p["maxpath"]))
    else:  # digests sent = inner nodes + trees - q
        dep, q = numbers(p["dep"]), int(p["q"])
        return within_cap(2, dep[0], len(dep), q, int(p["maxpath"]) // 256 + q - len(dep))
    return within_cap(5, dep[0], len(dep), q, cap)


def aborts(shape):
    """Rounds, least rate of a cap, and the probabilities of finding no nonce and of a refused challenge."""
    g, layers, R = rounds(shape)
    window, nonce, least = 2 ** int(g["V"]), 0, 1
    for name, thr in R:
        if not thr:
            continue
        layer, kind = int(name[1]), name[3:]
        p, mean = layers[layer], 2**64 // thr
        if mean <= window // 2:  # the nonce is not sent, and the verifier searches a fixed range
            nonce += miss(thr / 2**64, (64 * mean + 64) & ~15)
            continue
        rate, gx = 1, 1  # the window's number is sent in a Golomb code whose quotient is at most 400
        if kind in ("query", "jquery"):
            rate = cap_rate(p, kind == "jquery", layer == len(layers) - 1)
            gx, least = int(p.get("jgx" if kind == "jquery" else "gx", 1)), min(least, rate)
        m = max(1, (mean * gx * 693 // 1000 + window // 2) // window)
        nonce += miss(rate * (1 - miss(thr / 2**64, window)), 401 * m)
    # ground digests have 24-bit nonces, and so do the suffix rounds, with g = 18
    nonce += sum(len(R) * miss(2.0 ** -int(p["dz"]), 2**24) for p in layers if "dz" in p)
    suffix = {"tower": 0, "cycle": 7}.get(shape.stem.split("-")[0], 8)
    nonce += suffix * miss(2**-18, 2**24)
    if suffix == 8:  # the weights of the claims and the sumcheck, with 16-bit nonces
        nonce += miss(2**-7, 2**16) + 50 * miss(2**-5, 2**16)
    # a round refuses at most 16 values; a probe must avoid GF(2^32) and the other probes
    field = min(min(int(p["s"]), int(p["L"]) * int(p["D"])) for p in layers)
    probes = int(layers[0].get("jnp", 0))
    refused = 16 * len(R) * 2.0**-field + probes * 2.0**-96 + probes**2 * 2.0**-128
    return len(R), least, nonce, refused


if __name__ == "__main__":
    shapes = sorted((TERMINAL / "shapes").glob("*.txt"))
    with Pool(8) as pool:
        results = pool.map(aborts, shapes, 1)
    print("shape: rounds, least rate of a cap; log2 of: no nonce, refused challenge, total")
    for shape, (n, least, nonce, refused) in zip(shapes, results):
        print("  %s: %d, %.3f; %.1f, %.1f, %.1f" % (shape.stem, n, least, log2(nonce), log2(refused), log2(nonce + refused)))
    print("largest total: 2^%.1f" % log2(max(r[2] + r[3] for r in results)))
