#!/usr/bin/env python3
"""The toy prover of Section 1 on SHA-256: four one-byte challenges, and a stop if one is zero."""

from hashlib import sha256


def stops(x, salt):
    state = sha256(b'%d|%d' % (x, salt)).digest()
    for n in range(4):
        out = sha256(state + b'%d|%d' % (n, x)).digest()
        state = out[:24]
        if out[24] == 0:
            return True
    return False


alpha, salts, inputs = 1 - (255 / 256) ** 4, 2048, 400
shares = [sum(stops(x, s) for s in range(salts)) / salts for x in range(inputs)]
print(
    f'alpha {alpha:.4f}; share of {salts} salts that stop an input, over {inputs} inputs: '
    f'mean {sum(shares) / inputs:.4f}, largest {max(shares):.4f}'
)
for tries in (1, 2):
    x, runs, spent = 10**6, 400, 0
    for _ in range(runs):
        while True:
            x, spent = x + 1, spent + 1
            if all(stops(x, i) for i in range(tries)):
                break
    print(
        f'{tries} numbered tries: mean search {spent / runs:.0f} inputs over {runs} runs, 1/alpha^{tries} = {alpha ** -tries:.0f}'
    )
