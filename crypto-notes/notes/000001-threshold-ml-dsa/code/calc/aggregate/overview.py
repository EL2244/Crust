#!/usr/bin/env python3
"""Computed figures of the notes on aggregation (ideas/aggregate/aggregate.md, extractable-digest.md, moraine-two-layer.md,
and proofs/aggregate-flat-forms.md).

Run: python3 overview.py
It prints each figure, whether the conditions hold, and whether each planted change of a constant fails a condition.
It needs the standard library alone. Logarithms are base 2. Measured sizes enter as inputs and are named so, and times come from benchmarks/rows.
A list's check is read on the line through its rows at 683 and 4,032 signers. A check of two layers on one message is read at the time of its
system's row for any count of signers, as the rows at 17, 67 and 171 signers show for the least class.
"""
import json
import sys
from itertools import combinations
from math import comb, exp, floor, lgamma, log, log2, sqrt
from pathlib import Path

Q, SIG, W1, TAU, D, GAMMA1, GAMMA2, BETA = 8380417, 3309, 768, 49, 13, 2**19, (8380417 - 1) // 32, 196
GATES, DEPTH = 19.2, 8  # log2 of the gates and of the depth of one quantum hash call (our cost model)
BASE = dict(q2=8257537, values=1655, low=1654, high=1022, rest=4195894, err=6, rank=16, keys=4096, kept=24,
            toy_key=7, ring_rest=25590, ring_rest2=67084670, ring_w=22064235545, ring_l1=2671, kappa=142)
ROWS = Path(__file__).resolve().parents[3] / "benchmarks" / "rows"
MS = {r["id"]: r["value"] for f in ("list-certificate", "moraine-two-layer") for r in map(json.loads, (ROWS / f"{f}.jsonl").read_text().splitlines())}
LIST = {t: MS[f"list-certificate#verify-time-t{t}-n{n}-f{t - 1}-library-mldsa-keys-cached"] for t, n in ((683, 1024), (4032, 4032))}
TWO = {n: MS[f"moraine-two-layer#verify-time-t{t}-n{n}-f{t - 1}-form-module-threads8-messages-one-set-small-build-portable"] for t, n in ((683, 1024), (4032, 4032), (10923, 16128))}


def sizes(say):
    for t in (17, 67, 683, 4096, 10923):
        say(f"list of {t} signatures, kB", t * SIG / 1e3)
    bits = 6140.0  # min-entropy of w1, from the lower bound on black-box aggregates
    say("black-box lower bound, bytes a signer", bits / 8)
    say("the same at 683 signers, kB", 683 * bits / 8e3)
    say("half-aggregate above that bound, bits a signer", 8 * W1 - bits)
    measured = dict(tree=48.9, two=60.9, big=77.9, two3=138.6, flat=93.6, fd=118.5, fd3=232.0, reg=211.6, reg3=356.0)
    for k in ("tree", "two", "big"):
        say(f"measured {measured[k]} kB over BLS's 96 bytes", measured[k] * 1e3 / 96)
    say("measured 48.9 kB over BLS's 96 bytes with a bitmap of 1,024 keys", measured["tree"] * 1e3 / (96 + 128))
    say("the three sizes over the short variant's 48 bytes", tuple(measured[k] * 1e3 / 48 for k in ("tree", "two", "big")))
    say("measured 48.9 kB over 48 bytes with the bitmap", measured["tree"] * 1e3 / (48 + 128))
    each = (LIST[4032] - LIST[683]) / (4032 - 683)
    say("portable checks up to 1,024 keys, ms: a list of 960, the most that one inner proof holds there, and two layers", (LIST[683] + (960 - 683) * each, TWO[1024]))
    for name, n in (("one inner proof", 4032), ("four inner proofs", 16128)):
        say(f"above 1,024 keys, {name}: ms of the portable check of two layers; signers at which a portable list takes as long, on the line and at the rate of either row",
            (TWO[n], *(round(x) for x in (683 + (TWO[n] - LIST[683]) / each, TWO[n] * 4032 / LIST[4032], TWO[n] * 683 / LIST[683]))))
    shown = measured["two3"] + (82176 - 16512) / 1e3
    say("two layers at category 3 with a shown module digest in place of 16,512 bytes: kB, and over category 1", (shown, shown / measured["two"]))
    say("bytes a signature at 10,923 signers", measured["big"] * 1e3 / 10923)
    say("a public digest adds, kB", measured["fd"] - measured["flat"])
    say("flat, with the module digest in place of the built one of 15,360 bytes, at least kB", measured["fd"] + (82176 - 15360) / 1e3)
    for a, b in (("fd3", "fd"), ("reg3", "reg"), ("two3", "two")):
        say(f"category 3 over category 1, {measured[a]} / {measured[b]}", measured[a] / measured[b])
    say("log2 of the words committed for 1,024 slots of 8,064", log2(1024 * 8064))


def toy(c, say):
    g, e, x, star = (412, 835, 209), (1, -1, 1), (3, 8, 9), 1
    g2 = [(7 * a + b + 100 * (j == star)) % 1000 for j, (a, b) in enumerate(zip(g, e))]
    d, d2 = sum(a * v for a, v in zip(g, x)) % 1000, sum(a * v for a, v in zip(g2, x)) % 1000
    phase = (d2 - c["toy_key"] * d) % 1000
    say("toy: pairs, digest, phase", (list(zip(g, g2)), (d, d2), phase))
    return (phase + 50) // 100 == x[star]


def digest(c, say):
    p = Q * c["q2"]
    step = p // c["values"]
    say("modulus P, bits", log2(p))
    say("step", step)
    exact = c["low"] + 1024 * c["high"] == 2 * (GAMMA1 - BETA - 1)
    say("digits span exactly FIPS 204's range of z", exact)
    half = lambda b: (b + 1) // 2
    noise = lambda keys: keys * 256 * c["err"] * (half(c["low"]) + half(c["high"])) + (c["rank"] * 256 + 1) * half(c["rest"])
    say("worst-case noise, centred", noise(c["keys"]))
    say("the same over the step", noise(c["keys"]) / step)
    say("log2 of the range that digits span", log2(c["keys"] * 256 * c["err"] * (c["low"] + c["high"])))
    say("log2 of the range that remainders span", log2((c["rank"] * 256 + 1) * c["rest"]))
    wide = c["keys"] * 256 * c["err"] * (c["low"] + c["high"]) + (c["rank"] * 256 + 1) * c["rest"]
    say("bits of a modulus with no centring (two widths a step)", log2(c["values"] * 2 * wide))
    say("most keys that decode", max(k for k in range(1, 20000) if noise(k) < step // 2) if noise(1) < step // 2 else 0)
    digits = sqrt(c["keys"] * 256 * c["err"] / 2 * (1024**2 / 12 + 631**2 / 4 + 512**2 / 12 + 511**2 / 4))
    rests = sqrt((c["rank"] * 256 / 2 + 1) * 2**44 / 12)
    say("log2 of the standard deviation from honest digits", log2(digits))
    say("eight deviations of all honest noise, over the step", 8 * sqrt(digits**2 + rests**2) / step)
    for cols in (1, 2, 11):
        say(f"{cols} columns: polynomials in the digest, and for a key", (c["rank"] * -(-11 // cols) + 11, (c["rank"] + cols) * cols))
    size = 107 * 256 * c["kept"] // 8
    say("module digest, bytes; in signatures", (size, size / SIG))
    say("ring digest, bytes", (4096 * 32 + 2816 * 20) // 8)
    say("keys whose signatures hold more free bits (25,590 each) than the digest", -(-8 * size // 25590))
    # A column of the digest reads its own column of digits alone. The low digit of z_m lies in column m and the high one in column (5 + m) mod 6. Hints and c are not free.
    free = lambda cols: sum((0, log2(c["low"] + 1), log2(c["high"] + 1), 25590 / 1280)[(m in cols) + 2 * ((5 + m) % 6 in cols)] for m in range(5))
    need = lambda cols: floor(sum(c["rank"] + 2 - (g == 5) for g in cols) * c["kept"] / free(cols)) + 1
    say("the same for the last column alone, and the most over all sets of columns", (need((5,)), max(need(s) for k in range(1, 7) for s in combinations(range(6), k))))
    say("log2 of the tries for two keys with one 64-bit address, half the time", log2(sqrt(2 * log(2) * 2**64)))
    say("ML-DSA-65's ratio q / (256 E|e|), and signers with binary digits", (Q / (256 * 20 / 9), Q / (256 * 20 / 9) / 2))
    return exact and noise(c["keys"]) < step // 2 and c["values"] * step <= p and c["low"] < c["values"]


def ring_tail(c, say):
    """The ring form: a Chernoff bound with a union over all sets of 4,096 among 2^64 addresses.

    The eleven digit polynomials are interleaved, so the bound of coefficient i depends on i mod 16 alone. At output
    coefficient t an error at index e meets the bound of class (t - e) mod 16. The width therefore depends on t mod 16
    alone, and the union runs over the 11 classes that are kept."""
    mass = [comb(12, 6 + v) / 2**12 * (1 if v == 0 else 2) for v in range(7)]
    mgf = lambda s: log(sum(m * exp(s * v) for v, m in enumerate(mass)))
    sets = (4096 * 64 * log(2) - lgamma(4097)) / log(2)
    best = min((-chi * c["ring_w"] + 256 * 4096 * (5 * mgf(chi * 1654) + 5 * mgf(chi * 1022) + mgf(chi * 255))) / log(2)
               for chi in (i * 1e-7 for i in range(900, 1300))) + sets + log2(11)
    tail = log2(sum(comb(4096, k) for k in range(c["ring_l1"] + 1, 4097))) - 4096
    width = c["ring_w"] + c["ring_rest"] * c["ring_l1"] + c["ring_rest2"]
    step = Q * c["q2"] // c["values"]
    say("ring form: log2 failure of the errors' part, and of the secret's", (best, tail))
    say("ring form: width over the step", width / step)
    return max(best, tail) + 1 <= -276 and width < step


def levels(c, say):
    say("classical calls at which Q^2 2^-257 reaches one half, log2", 128)
    g, depth = GATES, DEPTH
    ok = True
    for maxdepth in (40, 64):
        gates = 157 - maxdepth  # NIST's cost of AES-128 key search
        calls, layers = gates - g, maxdepth - depth
        luck, clash = 1 + layers + calls - c["kappa"], layers + 2 * calls - 256
        say(f"depth 2^{maxdepth}, at the cost of AES-128 key search: log2 of 2 d Q kappa, and of d Q^2 2^-256", (luck, clash))
        ok = ok and luck < -2 and clash < -2
    return ok


def standard(say):
    say("log2 of the challenge set", log2(comb(256, TAU)) + TAU)
    say("SelfTargetMSIS bound of a relaxed entry", 2 * GAMMA2 + 1 + TAU * 2 ** (D - 1))


def short(v):
    if isinstance(v, float):
        return f"{v:.4f}" if abs(v) < 1 else f"{v:.2f}"
    return "(" + ", ".join(map(short, v)) + ")" if isinstance(v, (tuple, list)) else str(v)


def run(c, show):
    say = (lambda k, v: print(f"{k}: {short(v)}")) if show else (lambda k, v: None)
    sizes(say)
    standard(say)
    return dict(toy=toy(c, say), digest=digest(c, say), ring=ring_tail(c, say), levels=levels(c, say))


if __name__ == "__main__":
    verdict = run(BASE, True)
    print("conditions hold:", verdict)
    plants = dict(toy_key=8, keys=6000, high=1023, rest=2 * 4195894, err=9, ring_w=22000000000, ring_rest2=2**35, kappa=128)
    seen = {k: not all(run({**BASE, k: v}, False).values()) for k, v in plants.items()}
    print("planted changes fail:", seen)
    sys.exit(0 if all(verdict.values()) and all(seen.values()) else 1)
