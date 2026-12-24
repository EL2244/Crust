#!/usr/bin/env python3
"""The whole game of unaided Moulin (lean/MoulinUnaided/Statement/Whole.lean): the solvers' counts, and K-PKE of ML-KEM-1024 on its paths.

Run: python3 moulin_whole.py   prints each figure beside the one on its page, and whether it is met
The counts are read from the Lean statements, and the prices are those of security/margins.md. Logarithms are base 2.
The paths take one stream for all inputs of XOF and leave the values of PRF free. The second part runs K-PKE of FIPS 203 on such values.
"""
import random
import re
import sys
from hashlib import sha3_512, shake_256
from math import log2
from pathlib import Path

LEAN = Path(__file__).resolve().parents[3] / "lean" / "MoulinUnaided"
met = []


def show(label, values, page):
    met.append([round(v, 1) for v in values] == page)
    print(f"{'pass' if met[-1] else 'FAIL'}  {label}: {', '.join(f'{v:.1f}' for v in values)}; page {', '.join(map(str, page))}")


def read(name, pattern):
    return map(int, re.search(pattern, (LEAN / name).read_text()).groups())


def counts():
    fixed, per_call, times = read("Proof/Whole/Committees/OneRowSpec.lean", r"work .* := (\d+) \+ (\d+) \* k.c \+ (\d+) \* making k")
    (signer,) = read("Whole/Solvers.lean", r"let w := (\d+) \+ work k")
    keys, made, c = read("Whole/Parts/Caps.lean", r"G.R ≤ 2 \^ (\d+)(?s:.*)Slot k.N\) ≤ 2 \^ (\d+) ∧ k.c ≤ (\d+)")
    work = lambda n: fixed + per_call * c + times * c * n
    steps = 2 ** 76 + 2
    term = lambda y, places: log2(places) + keys + log2(1.02) + (log2(1.04) + y * 511 / 512) * 4095 / 4096
    gates, sieve = 203.8 - 18, 191.8 - 18  # levels in classical calls of the solver
    cap = log2((signer + work(2 ** made)) * steps)
    once = log2((signer + work(0)) * steps + times * c * 2 ** made)
    show("calls for a message, largest", [log2(2 * work(2 ** made))], [72.3])
    show("calls at 2^76 messages: signer's solvers, largest", [cap, log2(2 * work(2 ** made) * steps)], [147.3, 148.3])
    show("signer's term with no oracle call, gates, 1 and 127 places", [term(cap - gates, n) for n in (1, 127)], [-15.3, -8.4])
    show("with the quantum sieve, places from which it passes 1", [next(n for n in range(1, 128) if term(cap - sieve, n) >= 0)], [11])
    show("keys and ciphertexts made once: calls, term at 1 and 127 places", [once] + [term(once - gates, n) for n in (1, 127)], [110.8, -51.8, -44.8])
    show("void from, classical calls of the adversary, 1 and 127 places", [next(t / 10 for t in range(1480, 1800) if term(log2(2 ** cap + 2 ** (t / 10)) - gates, n) >= 0) for n in (1, 127)], [162.7, 155.7])
    show("first term, 1 and 127 places", [log2(n * 0.83) - 64 for n in (1, 127)], [-64.3, -57.3])


Q, K = 3329, 4
reverse = [int(f"{i:07b}"[::-1], 2) for i in range(128)]
gammas = [pow(17, 2 * r + 1, Q) for r in reverse]
powers = [[pow(g, j, Q) for j in range(128)] for g in gammas]


def ntt(f):
    """The remainders of f modulo X^2 - gamma."""
    return [sum(a * p for a, p in zip(f[b::2], row)) % Q for row in powers for b in (0, 1)]


def intt(f):
    return [3303 * sum(f[2 * i + b] * powers[i][-j % 128] * (-1 if j else 1) for i in range(128)) % Q for j in range(128) for b in (0, 1)]


def dot(us, vs):
    out = [0] * 256
    for u, v in zip(us, vs):
        for i, g in enumerate(gammas):
            out[2 * i] += u[2 * i] * v[2 * i] + u[2 * i + 1] * v[2 * i + 1] * g
            out[2 * i + 1] += u[2 * i] * v[2 * i + 1] + u[2 * i + 1] * v[2 * i]
    return [x % Q for x in out]


def add(*fs):
    return [sum(x) % Q for x in zip(*fs)]


def sample_ntt(stream):
    """SampleNTT on 448 triples, filled with zeros."""
    pairs = ((a + 256 * (b % 16), b // 16 + 16 * c) for a, b, c in zip(stream[::3], stream[1::3], stream[2::3]))
    return ([d for p in pairs for d in p if d < Q] + [0] * 256)[:256]


def cbd(prf, seed, n):
    bits = [b >> j & 1 for b in prf(seed + bytes([n])) for j in range(8)]
    return [(bits[i] + bits[i + 1] - bits[i + 2] - bits[i + 3]) % Q for i in range(0, 1024, 4)]


def rounded(f, d):
    """Compress, then Decompress."""
    return [((((x << d + 1) + Q) // (2 * Q) % (1 << d)) * Q * 2 + (1 << d)) >> d + 1 for x in f]


def run(prf, stream, rng, own=1):
    """Whether a key is blank, and whether a message under it decrypts with the secret times own."""
    a = sample_ntt(stream)
    sigma, coins = sha3_512(rng.randbytes(32) + bytes([K])).digest()[32:], rng.randbytes(32)
    s, y = ([ntt(cbd(prf, seed, n)) for n in range(K)] for seed in (sigma, coins))
    t = [add(dot([a] * K, s), ntt(cbd(prf, sigma, K + n))) for n in range(K)]
    m = [rng.randrange(2) for _ in range(256)]
    u = [rounded(add(intt(dot([a] * K, y)), cbd(prf, coins, K + n)), 11) for n in range(K)]
    v = rounded(add(intt(dot(t, y)), cbd(prf, coins, 2 * K), [1665 * b for b in m]), 5)
    w = [(x - own * z) % Q for x, z in zip(v, intt(dot(s, [ntt(f) for f in u])))]
    return any(not any(f[i:i + 32]) for f in t for i in range(0, 256, 32)), [int(832 < x < 2497) for x in w] == m


def paths():
    rng = random.Random(1)
    f = [rng.randrange(Q) for _ in range(256)]
    assert intt(ntt(f)) == f and intt(dot([ntt([0] * 255 + [1])], [ntt([0, 1] + [0] * 254)])) == [Q - 1] + [0] * 255
    q = 8380417  # the proof's stream spells the NTT of FIPS 204 of 1 + X + ... + X^255, here over a filler of zeros
    ones = [-2 * pow(pow(1753, 2 * int(f"{i:08b}"[::-1], 2) + 1, q) - 1, -1, q) % q for i in range(256)]
    spelt = b"".join(v.to_bytes(3, "little") for v in ones) + bytes(576)
    streams = [spelt, bytes(1344), bytes([255]) * 1344, bytes([1, 0, 0]) * 448] + [rng.randbytes(1344) for _ in range(4)]
    shake = lambda x: shake_256(x).digest(128)
    unit = lambda x: bytes([x[32] >= K]) + bytes(127)  # s = y = 0 and each error is 1, so the matrix plays no part
    for label, prf, page in (("PRF = SHAKE256", shake, [0, 8]), ("s = 0 and e = 1", unit, [0, 8]), ("control, PRF = 0", lambda x: bytes(128), [8, 8])):
        runs = [run(prf, stream, rng) for stream in streams]
        show(f"{label}: blank keys and right decryptions on 8 streams", [sum(r[0] for r in runs), sum(r[1] for r in runs)], page)
    show("control, no secret: right decryptions on the 4 random streams", [sum(run(shake, stream, rng, 0)[1] for stream in streams[4:])], [0])
    text = (LEAN / "Witness/WholePaths.lean").read_text() + (LEAN / "Whole/Wins/Statement.lean").read_text()
    show("statements on paths that hold for each H", [len(re.findall(r"def (?:Stored|Signs|Wins) : Prop := ∃ u, ∀ H, ∃ t, Holds t H u ∧", text))], [3])


counts()
paths()
print("all figures are met" if all(met) else "a check failed")
sys.exit(0 if all(met) else 1)
