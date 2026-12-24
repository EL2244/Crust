#!/usr/bin/env python3
# Sizes of set W for payments with n inputs and n outputs: the upload, and the bytes on chain at 910 payments a block.
# The circuit has 13 + nK/64 blocks of rows, and we allow one more for the key when n > 2. The monomials of Section S14
# keep the round errors.
# The block proof is that of the size model, at a coding time in proportion to the table, scaled to the measured proof
# for two inputs.
import os, sys
from math import ceil, log2

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(here, '../../shared', p) for p in ('flat-counts', 'flat-oracles', 'ledger-readings')]
import figures
from block_bytes import job

k, m, t, nodes, MEMO = 13312, 1679, 62, 10, 1168
# Section S7's, with the signature key's digest in place of the key
KEY_PORTS = {2: 664, 4: 1144, 8: 2104, 16: 4024}


def body(n, K):
    "Bytes, and the 64-bit lanes that the block proof commits to."
    rows = 13 + n * K // 64 + (n > 2)
    domain = 2 ** ceil(log2(4 * rows + 1))
    messages = [
        17216 + 160 * n + KEY_PORTS[n],
        4 * (k + m + 1) + 8,
        5056,
        2496,
        16 * (5 * domain - 4),
        16 * (1664 + 93 + domain),
        2 * (k + 1024),
    ]
    calls = ceil((messages[0] + 64 * t + 8) / 136) + sum(ceil((v + 72) / 136) for v in messages[1:]) + 2 * n + 13
    return (
        sum(messages) + 28 + t * (128 * rows + 80 + 64 * nodes),
        25 * (calls + t * (rows + 1)) - 12 * t + 16 * nodes * t,
    )


def transaction(n):
    return 28 + 60 * n + 7 + 32 * (1 + n * (1 + 4607 / 32768)) + 7 * 59  # with its stub


if __name__ == '__main__':
    print('upload in kB at K = 128, 256, 512')
    for n in KEY_PORTS:
        print(n, *(round(body(n, K)[0] / 1e3) for K in (128, 256, 512)))
    two = body(2, 256)[1]
    model = lambda lanes: job(('J', 0, 32, 1, lanes, 1024, 134, 32, lanes / two))[1]
    scale = figures.block('W', 910)['bytes'] / model(two)
    print('at K = 256: block proof in kB; bytes on chain without memos, and with one for each output but the change')
    for n in (2, 4, 8):
        proof = scale * model(body(n, 256)[1])
        kept = transaction(n) + proof / 910
        print(n, round(proof / 1e3), round(kept), round(kept + (n - 1) * MEMO), flush=True)
