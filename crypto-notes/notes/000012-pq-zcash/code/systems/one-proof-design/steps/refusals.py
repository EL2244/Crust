#!/usr/bin/env python3
"""refusals.py DIR: the events on challenges at which an honest prover of a registry's format cannot go on, and the sum
of their probabilities for one attempt, for uniform challenges. A step then starts again under a salt.

Nonce fields: a round with g ground bits has 2 bytes for g <= 10, 3 for g <= 18 and 4 above, and fails if no nonce fits.
Packed layers (blake3_batch.c), four of them: z in GF(2^64); the weight of the value left out is zero (degree at most 12);
in the top layer, t in GF(2^64); in the three lower ones, a coordinate 0 or 1, and a test that the 128 elements t^i and
s t^i, i < 64, are a basis. It fails if s is a fraction of two polynomials in t of degree below 64. These fractions are
distinct and fill half of the field, and the prover takes the next nonce, so that round has half as many nonces.
Plain layers, claims, constraints and the commitment divide by no challenge.
Batch (keccak-batch/layers.c, 24 layers): z and t in GF(2^64); a zero challenge in a cross round or among those inverted."""
import os, random, subprocess, sys
from math import exp, log2
from program import Program
from registry import HERE, TREE
import atexit, shutil, tempfile
TMP = tempfile.mkdtemp(); atexit.register(shutil.rmtree, TMP)
q = 2.0 ** 128


def grinding(path):
    P = Program(path)
    return [(P.big('coef', p[3]) >> 64, p[2]) for _, p in P.ops() if p[0] == 1 and p[2] < 16]


def basis_rate(n):
    r, ok = random.Random(1), 0
    def mul(a, b):
        x = 0
        for i in range(128):
            x ^= a * (b >> i & 1)
            a = a << 1 ^ (a >> 127) * (1 << 128 | 0x87)
        return x
    for _ in range(n):
        t, s, rows, x = r.getrandbits(128), r.getrandbits(128), {}, 1
        for i in range(64):
            for v in x, mul(x, s):
                while v and v.bit_length() in rows:
                    v ^= rows[v.bit_length()]
                rows[v.bit_length()] = v
            x = mul(x, t)
        ok += 0 not in rows
    return ok


os.chdir(sys.argv[1])
print(f'the basis test passes in {basis_rate(400)} of 400 trials')
for n in ['small', 'large', *TREE]:
    if n in TREE:
        rounds, plain = grinding(n + '.check'), int(open(n + '.fm').read().split()[4]) >> 4 & 1
    else:
        subprocess.run([HERE + '/bin/compile', 'v', TMP + '/refusals.pg', n + '.kf'], capture_output=True, check=True)
        rounds = grinding(TMP + '/refusals.pg')
    nonce = sum(exp(-2.0 ** (8 * z - g)) for g, z in rounds)
    short = sum(8 * z - g < 8 for g, z in rounds)
    if n not in TREE:
        sub, other, retry = 48 * 2.0 ** -64, len(rounds) / q, 0
    else:
        sub, other, retry = (0, 0, 0) if plain else (5 * 2.0 ** -64, (4 * 12 + 3 * 2) / q, 3 * exp(-2 ** 6 / 2))
    lg = lambda x: f'2^{log2(x):.1f}' if x else '0'
    print(f'{n}: {len(rounds)} rounds with nonces, {short} with fewer than 2^(g+8); no nonce {lg(nonce)}, subfield {lg(sub)}, '
          f'zero {lg(other)}, basis test {lg(retry)}; in all {lg(nonce + sub + other + retry)}')
