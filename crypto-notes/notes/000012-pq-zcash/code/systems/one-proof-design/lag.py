"""Toy S1 of Appendix C with deeper wires: a cheater whose uncommitted wires are 4 calls deep, against lags 1 to 5."""
import hashlib
import random

DEPTH, TRIALS = 4, 2000


def oracle(cv, block):            # a random function: 256 bits of chaining value and a 128-bit challenge, apart
    y = hashlib.shake_128(cv + block).digest(48)
    return y[:32], int.from_bytes(y[32:], "little")


def chain(cv, block, calls):      # the challenges of c_i, c_(i+1), ..., where the later blocks are empty
    out = []
    for j in range(calls):
        cv, rho = oracle(cv, block if j == 0 else b"")
        out.append(rho)
    return out


def accepts(cv, gate, y, e1, lag):
    """Block i commits to (gate, y, e1). Wires follow the transcript for gate <= DEPTH calls, and E_0 is the last
    call's challenge plus y. The constraint's error is the bit e1. The test is E_0 + rho E_1 = 0 at c_(i+lag)."""
    block = bytes([gate, e1]) + y.to_bytes(16, "little")
    e0 = chain(cv, block, gate)[-1] ^ y
    rho = chain(cv, block, lag + 1)[-1]
    return e0 ^ (rho if e1 else 0) == 0


rng = random.Random(1)
for lag in range(1, 6):
    wins = 0
    for _ in range(TRIALS):       # the false constraint e1 = 1, with y = 0 and every depth that the wires reach
        cv = rng.randbytes(32)
        wins += any(accepts(cv, gate, 0, 1, lag) for gate in range(1, DEPTH + 1))
    print(f"depth {DEPTH}, lag {lag}: the cheater wins {wins} of {TRIALS}")
