#!/usr/bin/env python3
# On-chain bytes a payment, without its memo: in blocks of 910 and of 75, and if the number of payments in a block is geometric with mean 910.
# A list holds at most 1,024 payments. Block-proof sizes come from block_proof_sizes.json. Between them we interpolate
# on a log scale or, for the second figure, take the next larger size.
import os, sys
from math import log2, ceil
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/flat-oracles'))
import figures

def varying(name, up=False, mean=910):
    table = {v['slots']: v['bytes'] for v in figures.blocks(name).values()}
    def size(n):
        s = 16 if n <= 16 else 32 if n <= 32 else 64 if n <= 64 else 128 * ceil(n / 128)
        if s in table: return table[s]
        lo, hi = max(k for k in table if k < s), min(k for k in table if k > s)
        return table[hi] if up else table[lo] + (table[hi] - table[lo]) * log2(s / lo) / log2(hi / lo)
    p = 1 / (mean + 1); proofs = payments = 0
    for n in range(30000):
        w = p * (1 - p)**n
        proofs += w * (n // 1024 * size(1024) + (size(n % 1024) if n % 1024 else 0)); payments += w * n
    return round(figures.WALLET['on_chain'][name] + proofs / payments)

for name in ('base', 'middle', 'W'): print(name, 'at 910 and 75 a block:', *(round(figures.on_chain(name, n)) for n in (910, 75)))
print('W at 910, K = 128 and 512:', *(round(figures.on_chain('W', 910, K=K)) for K in (128, 512)))
print('W at 75, shorter code:', round(figures.on_chain('W', 75, variant='short-code')))
wider = 6 * (59 - 52) + 2 * (60 - 57)      # six digests and two note commitments
print("middle at W's widths: upload", figures.wallet('middle')['body'] + figures.WALLET['key_ports']['whole key'], 'on chain', *(round(figures.on_chain('middle', n) + wider) for n in (910, 75)))
print('varying blocks, base set:', varying('base'), varying('base', True))
print('varying blocks, set W:', varying('W'), varying('W', True))
