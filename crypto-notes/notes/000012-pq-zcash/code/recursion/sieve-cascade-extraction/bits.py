#!/usr/bin/env python3
"""Block totals, the extractor's time, the bits that Theorem 2 guarantees, and estimates of time.

Reads first_layer.out, sieve.out, tower.out, tower_errors.out and the seal's least_blocks.out.
"""

import re
from math import floor, log2, sqrt

ALLOWANCE = 350
UNIT = 30e-9  # seconds per unit of work in the seal's cost model
read = lambda name: open(name).read()
first = {
    m[0]: dict(bytes=int(m[1]), sigma=float(m[2]), work=int(m[3]))
    for m in re.findall(
        r"^(\w, [^:]+):.*?published (\d+).*?Sigma ([\d.]+).*?work (\d+)", read("first_layer.out"), re.M | re.S
    )
}
sieve = {
    m[0]: dict(bytes=int(m[1]), hits=int(m[2]), checks=int(m[3]), gb=float(m[4]), queries=float(m[5]), ext=float(m[6]))
    for m in re.findall(
        r"^(\w sieve \d): .*? bytes (\d+) tail \d+ hits (\d+) Vq (\d+) encGB (\S+) lg queries (\S+) lg extraction (\S+) OK",
        read("sieve.out"),
        re.M,
    )
}
tower = {}
for log_w, budget, tag, size, rest in re.findall(
    r"^(\S+) (\w) ([a-z]+\d*)\S* (\d+) B\n((?: .*\n)+)", read("tower.out"), re.M
):
    tower.setdefault(
        (budget, tag), dict(bytes=int(size), bits=2 ** float(log_w) + sum(map(int, re.findall(r"'W', (\d+)", rest))))
    )
errors = re.findall(r"^\S+ (\w) \S+ (\w+) lgn (\S+) .* ext (\S+)", read("tower_errors.out"), re.M)
flat = dict(re.findall(r"^base 7500 (\d+) .* K1 ([\d.]+)", read("../flat-block-seal/least_blocks.out"), re.M))


def bits(sigma, success, theta, extra=0.0, ledger=0):
    """log2 T at which the bound reaches 1/2, with Q = T and T+ = theta T + extra; ledger = 1 adds T+ / 2^128."""
    lo, hi = 10, 200
    for _ in range(80):
        b = (lo + hi) / 2
        T = 2.0**b
        Tp = theta * T + extra
        k = (
            2 * T / 2.0**128
            + 1.5 * T * T / 2.0**256
            + 2 * T * T / 2.0**384
            + sqrt(T * sigma * success(2 * Tp))
            + ledger * Tp / 2.0**128
        )
        lo, hi = (b, hi) if k < 0.5 else (lo, b)
    return floor(lo * 10) / 10


ROWS = (
    ("512, t/2^255", lambda t: t / 2.0**255),
    ("384, t^2/2^384", lambda t: t * t / 2.0**384),
    ("384, t/2^191", lambda t: t / 2.0**191),
    ("256, t^2/2^256", lambda t: t * t / 2.0**256),
    ("256, t/2^127", lambda t: t / 2.0**127),
)
for b, seal_budget, upper_budget, g_upper in (("S", "35", 32, 27), ("M", "38", 38, 33)):
    sv = [sieve[f"{b} sieve {i}"] for i in (1, 2, 3)]
    sieves = sum(x["bytes"] for x in sv)
    print(f"Budget {b}")
    print(
        "  bytes: layer 1",
        first[f"{b}, 512-bit digests"]["bytes"],
        "sieves",
        [x["bytes"] for x in sv],
        "=",
        sieves,
        "layers 2 to 4",
        tower[b, "d512"]["bytes"],
        "allowance",
        ALLOWANCE,
    )
    total = {
        name: first[f"{b}, {name}"]["bytes"] + s + tower[b, tag]["bytes"] + ALLOWANCE
        for name, tag, s in (
            ("512-bit digests", "d512", sieves),
            ("384-bit digests", "d384", sieves),
            ("heuristic tower", "plain", 0),
        )
    }
    print("  totals", total, "flat proof, kB", flat[seal_budget])
    saved = float(flat[seal_budget]) * 1e3 - total["512-bit digests"]
    print(
        f"  saved on the flat proof {saved / 1e3:.0f} kB, {100 * saved / (7500 * 342):.1f}% of 7,500 bodies of 342 bytes"
    )
    # Sigma: layer 1, the trees of layers 2 and 3, and forty short rounds of those layers with 10 bits each
    nodes = [float(x[2]) + 1 for x in errors if x[0] == b and x[1] == "hidden"]
    sigma = first[f"{b}, 512-bit digests"]["sigma"] + sum(2 ** (x - g_upper) for x in nodes) + 40 / 1024
    top = next(float(x[3]) for x in errors if x[0] == b and x[1] == "top")
    # the last term tests 7,500 wallet proofs at 4 ms
    t_e = 2**top + sum(2 ** x["ext"] for x in sv) + 7500 * 0.004 / UNIT
    print(
        f"  log2 nodes of layers 2 and 3 {[round(x, 1) for x in nodes]}, Sigma {sigma:.2f}; log2 t_E {log2(t_e):.1f}, top layer {top}"
    )
    for name, f in ROWS:
        print(
            f"    {name}: T+ = 3T {bits(sigma, f, 3)}, 128T {bits(sigma, f, 128)}; with the ledger {bits(sigma, f, 3, 0, 1)};"
            f" after 2^24 and 2^32 proofs {[bits(sigma, f, 3, t_e * 2.0**n) for n in (24, 32)]}"
        )
    # Sieves: the seal's price of 0.035 log2 k units per encoded symbol, at log2 k = 23.7, and two units per query
    work = [
        first[f"{b}, 512-bit digests"]["work"],
        UNIT * sum(x["gb"] * 1e9 / 16 * 0.035 * 23.7 + 2 * 2 ** x["queries"] for x in sv),
        UNIT * 2**upper_budget,
    ]
    print(
        f"  prover, core-seconds: layer 1, sieves, hashing in layers 2 to 4 {[round(x) for x in work]} = {sum(work):.0f};"
        f" sieves encode {sum(x['gb'] for x in sv):.0f} GB, log2 queries {log2(sum(2 ** x['queries'] for x in sv)):.1f}"
    )
    # The proxy towers of keccak-layer-tower (summary.out): witness bits of all layers, and seconds to verify
    rates = [s / w for w, s in ((2**25 + 406 * 12800 + 204 * 3200, 0.86), (2**26.5 + 612 * 12800 + 232 * 3200, 1.95))]
    w = tower[b, "d512"]["bits"]
    print(
        f"  verifier: {sum(x['checks'] for x in sv)} sieve queries, {(sv[0]['hits'] + 1) * (7680 + 6928)} products for the claims of sieve 1,"
        f" {w / 1e6:.0f} Mbit in layers 2 to 4, {min(rates) * w:.1f} to {max(rates) * w:.1f} s at {min(rates) * 1e9:.0f} to {max(rates) * 1e9:.0f} ns per bit,"
        f" break-even {8 * saved / (max(rates) * w) / 1e6:.1f} to {8 * saved / (min(rates) * w) / 1e6:.1f} Mbit per second"
    )
print("stubs: bytes each", 10 * (64 + 1.4) + 16, "for 7,500, MB", 7500 * 670 / 1e6)
