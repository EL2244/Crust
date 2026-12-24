#!/usr/bin/env python3
# The hash calls and bytes that pins and the searched key add to the flat ledger (Section S7).
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
from math import ceil
import classical

def calls(size):
    "Calls of the permutation for an input of this many bytes: 17 lanes a call, with one lane for the tag and padding"
    return ceil((ceil(size / 8) + 1) / 17)

SIGNATURE, TOP_NODES = 17088, 128 * 64   # the encrypted signature among the ports; the top nodes in the first message

def flat(n):
    "Calls in the relation, bytes of ports, calls of Tie"
    return 50 * n + (2 * n + 131), 64 * (2 * n + 1) + 32 * (n + 1) + SIGNATURE, 2 * n + 1

def pins(n):
    plan, note = 72 + 24 + 64 * n, 208 + 72 + 8   # the port B; the ports ow, tv and vx
    ports = 128 * n + plan + note * n + 32 * (n + 1) + SIGNATURE
    return 53 * n + (3 * n // 2 + 129), ports, 2 * n + n * calls(208 + 72 + 64) + calls(plan + 208 + 72 + 64)

def key_bytes(n):
    return 184 + 240 * n + 64   # the encrypted short witness and the hash of the key

def first_message(ports):
    return calls(32 + ports + TOP_NODES)

def pins_check(n):
    return first_message(pins(n)[1]) - first_message(flat(n)[1]) + pins(n)[2] - flat(n)[2]

N = (2, 4, 8, 16)
for label, f in (('Inputs', lambda n: n),
                 ('Flat ledger: calls in the relation', lambda n: flat(n)[0]),
                 ('Pins: the same', lambda n: pins(n)[0]),
                 ('Pins: extra calls in Check and Tie', pins_check),
                 ('Pins: extra bytes of ports', lambda n: pins(n)[1] - flat(n)[1]),
                 ('Pins: lanes of the word', lambda n: 4 * (3 * n + 1)),
                 ('Key: extra calls in the relation', lambda n: ceil(key_bytes(n) / 136)),
                 ('Key: extra calls in Check', lambda n: first_message(flat(n)[1] + key_bytes(n)) - first_message(flat(n)[1])),
                 ('Key: extra bytes of ports', key_bytes)):
    print('%-40s' % label + ''.join('%7d' % f(n) for n in N))

# Each further call of Check or Tie adds 25 lanes to a payment's slot in the block proof.
print('\nTwo inputs, K = 256, base set: body; lanes in the block proof; block proof and on-chain bytes at 910, then at 75')
S = classical.SETS['112']
wallet = classical.leaf(S['t'], S['s'])
for label, ports, more in (('flat ledger', 0, 0), ('key', key_bytes(2), ceil(key_bytes(2) / 136)), ('pins', pins(2)[1] - flat(2)[1], pins_check(2))):
    lanes = wallet['lanes'] + 25 * more
    line = [wallet['body'] + ports, lanes]
    for slots, payments in ((1024, 910), (128, 75)):
        proof = classical.seal('U', lanes, slots, S['lam'], S['nb'])[0]
        line += [round(proof), round(classical.form(S) + 6 * S['d'] + proof / payments, 1)]
    print('%-12s' % label, *line)
middle = classical.leaf(151, 8)['body']
print('middle set, body: with the key', middle + key_bytes(2), 'with pins', middle + pins(2)[1] - flat(2)[1])
