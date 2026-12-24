#!/usr/bin/env python3
"""sample.py depth id count circuit witnesses: the circuit of ../flat-proof/sample_circuit.py with 34 words a block, and witnesses
in which every block holds the output of its call. Depth 625 gives 2,512 blocks, the shape of V."""
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'flat-proof'))
import sample_circuit as s

s.NW = 34


def witness(depth, ident, rng):
    w = s.witness(depth, ident, 0, rng)
    iv, s.IV = s.IV, [0] * 8  # block 0 holds the statement; its call runs without the IV
    w[s.OUT - s.T:s.X - s.T] = type(w)('Q', s.compress(w[s.K - s.T:s.CUR - s.T], w[s.M - s.T:s.K - s.T], 0))
    s.IV = iv
    return w


if __name__ == '__main__':
    depth, ident, count = map(int, sys.argv[1:4])
    rng = random.Random(1)
    open(sys.argv[4], 'wb').write(s.circuit(depth, ident).tobytes())
    open(sys.argv[5], 'wb').write(b''.join(witness(depth, ident, rng).tobytes() for _ in range(count)))
