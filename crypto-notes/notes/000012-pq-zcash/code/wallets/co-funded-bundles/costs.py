#!/usr/bin/env python3
"""Sizes, times and device work of co-funded bundles and draws in the recursive design.

The formats are those of Appendix A of the design's specification: the wire format (section 17),
the default memo, and the hash H of section 0. Times are read from the outputs of the design's prover and firmware."""

import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + '/../../shared/tachyon-sizes')
import tachyon_sizes as tachyon

WORD, SLOTS = 32, 4
TEXT, CIPHERTEXT = 2, 49  # words of text and of an ML-KEM-1024 ciphertext or key


def body(groups):  # with an expiry; devices sign full groups only
    return 60 + 4 + 32 * groups + 64 * SLOTS * groups


def memo(groups):
    return WORD * (3 + (6 + TEXT + CIPHERTEXT) * groups)


print('Bytes on chain, without the proof: body; body and memo')
for c in 1, 2, 3:
    print(f'  groups {c}: {body(c):,}; {body(c) + memo(c):,}')
print(f'  each further group: {body(2) - body(1):,}; {body(2) + memo(2) - body(1) - memo(1):,}')
print(f'  a draw of one group, with id and transparent digest: {body(1) + memo(1) + 2 * WORD:,}')
print(f"  Tachyon, two inputs, payee, two changes and a fee note: body {tachyon.body(5):,}")


def step(variant, name):  # measured seconds, the mean of two series
    t = [
        float(l.split()[-1])
        for l in open(f'{HERE}/../../systems/build-timings/{variant}.out')
        if l.startswith(name + ':')
    ]
    return sum(t) / len(t)


STEPS = {
    name: [step(variant, s) for s in ('before approval', 'after approval', 'merge')]
    for name, variant in (('128 kB', 'cube-root'), ('81 kB', 'seeded'))
}
firmware = open(HERE + '/../../systems/recursive-design-specification/firmware.out').read().splitlines()
APPROVAL = [l.split() for l in firmware if l.startswith('our tree, 2 passes')][0]
DEVICE = tuple(map(float, APPROVAL[7:9]))  # fast and slow flash
print(f'Two payers: seconds to prove (six steps); with two approvals in turn, of {DEVICE[0]} or {DEVICE[1]} s each')
for name, (action, authorization, merge) in STEPS.items():
    t = 2 * (action + authorization) + merge
    print(f'  {name} variant: {t:.1f}; {t + 2 * DEVICE[0]:.0f} to {t + 2 * DEVICE[1]:.0f}')


def H(words):  # BLAKE3 compressions for a two-word header and this many words
    blocks = 1 + -(-words // 2)
    return blocks + -(-blocks // 16) - 1  # one more for each parent node


WORK = {
    "each group of another account (rule 1)": dict(gamma=H(3), rk=H(5), rest=H(3), descriptor=H(2)),
    "each guest tile: the marks of eight accounts (rule 3)": dict(marks=8 * H(3)),
    "once: the viewing secrets of the seven other accounts (rule 3)": dict(secrets=7 * 2 * H(3)),
    "each common output shown to a guest (rule 4)": dict(
        B=H(5),
        action=H(2),
        cm=H(3),
        owner=H(2),
        rcm=H(2),
        seed=H(5),
        text=H(TEXT),
        key=H(CIPHERTEXT),
        hr=H(3),
        fingerprint=H(4),
        ciphertext=H(CIPHERTEXT),
        k=H(4),
        pads=H(2) + 2 * H(3) + (1 + TEXT) * H(3),
    ),
}
print('Hash calls on the device')
for name, terms in WORK.items():
    print(f'  {name}: {sum(terms.values())}', terms)

encapsulation = float([l.split('encapsulation ')[1].split()[0] for l in firmware if 'one encapsulation' in l][0])
cycles = float(APPROVAL[5])
print(
    f'One encapsulation for each common output shown to a guest: {encapsulation} of {cycles} million cycles, '
    f'{100 * encapsulation / cycles:.1f}%'
)

LIMIT = 65279  # bytes in a request to the firmware (shared/device-shell)
solo = int(firmware[0].split('request ')[1].split()[0])
# a memo entry, a descriptor, and its opening: four ak, B, rho, zeta; sigma, e_max, p, lo and hi
other = memo(2) - memo(1) + WORD + 7 * WORD + 8 + 8 + 1 + 4
# a common output: payee with its address, action, the four words under B; a guest has no fee note
guest = solo - 80 + 1792 + 137 + SLOTS * WORD
print(
    f"A guest's request: {guest:,} bytes with one common output, {other:,} for each group of another account; "
    f'{1 + (LIMIT - guest) // other} groups in all fit {LIMIT:,}'
)
