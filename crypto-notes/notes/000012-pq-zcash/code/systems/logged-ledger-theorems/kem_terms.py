"""The KEM's terms in Theorems A and B of logged-ledger-theorems.md and in Theorem S7.5 of its supplement on pruning,
and the other terms that A(b) adds to eps_0.

All figures are base-2 logarithms."""

from math import log2

COR = {'ML-KEM-512': -138.8, 'ML-KEM-768': -164.8, 'ML-KEM-1024': -174.8}  # FIPS 203
KEYS, PARTS = 33, 40  # honest KEM key pairs; honest parts and rebuilds

print('Theorem B: three advantages T/2^lambda, each times 2^73, reach 1/2 at lg T')
offset = 73 + log2(3) + 1
print(f'  lambda - {offset:.1f}')
for label, lam in (('AES-128', 128), ('AES-192', 192), ('AES-256', 256), ('core-SVP, block size 625', 0.292 * 625)):
    print(f'  {label}: lambda {lam:.1f}, lg T {lam - offset:.1f}')
print(f'  the term in sm at sm = 2^-256: {112 - 256}')

print('\nTheorem S7.5, reading (Lt): lg of the queries or time at which a term reaches 1/2')
HIDDEN, SCANS = KEYS + 39, 83  # hidden keys: each KEM key tries 2^39 parts; steps of scans
seed = (256 - 1 - 73 - 1 - 2) / 2
print(f'  8 Q^2 C_k 2^-256 at lg C_k = {HIDDEN}: {(256 - 1 - 3 - HIDDEN) / 2:.1f}')
print(f'  cca and wano, each 4 t^2 2^-256, times 2^73: {seed:.1f}')
print(f'  the same at T/2^lambda, quantum core-SVP at 625: lambda {0.265 * 625:.1f}, {0.265 * 625 - 73 - 1 - 1:.1f}')
print(f'  way (a), Q (T + Q) within 2^{seed} at lg T = {SCANS}: lg Q at most {seed - SCANS:.1f}')
# each of cca and wano is at most twice SPR, which has the term 2 q sqrt(q^2 2^-256) of Lemma X(c)
print(f'  through Lemma X(c), 4 times 2^73 times 2 q^2 2^-128: {(128 - 1 - 2 - 73 - 1) / 2:.1f}')

print('\nTheorem A(b): miss')
for name, cor in COR.items():
    shared = ', '.join(f'{2 * t + cor:.1f}' for t in (68, 78, 83))
    print(f'  {name}: T^2 cor at lg T = 68, 78, 83: {shared}; Q_k Q_e cor on honest queries: {KEYS + PARTS + cor:.1f}')
    solo, both = -1 - cor - KEYS, (-1 - cor) / 2
    for label, own, t in (('solo', 0, solo), ('shared', 1, both)):
        # the attacker's T queries are added to the honest ones
        at = log2(2.0**KEYS + own * 2.0**t) + log2(2.0**PARTS + 2.0**t) + cor
        print(f'    {label}: 1/2 at lg T = {t:.1f}, where the form that counts queries gives {at:.3f}')

print('\nTheorem A(b): the terms beside eps_0 and miss, at the largest figures of the table for A(b), rounded up')
U, D, WD = 2.0**30, 60, 2.0**240
for label, c, at in (('ideal', 1, (119.3, 105.0)), ('bridged', 4, (118.3, 104.2))):
    for t, target in zip(at, (-1, -20)):
        T = 2.0**t
        prf, prp = c * T**2 * 2.0**-256, c * T * 2.0**-255
        rest = 4 * prf + U * (prp + 2.0**-119) + c * T / WD + T**2 * (2.0 ** (2 - 8 * D) + 2.0**-254)
        shift = -log2(1 - rest / 2.0**target)  # for a bound that grows at least as T
        print(f'  {label}, lg T = {t}: {log2(rest):.1f}; shift of the figure for 2^{target}: {shift:.5f}')
