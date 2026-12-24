# kem.py: the KEM's terms at 2^64 approvals or plans that tables.py leaves out. All figures are base-2 logarithms.
from math import log2 as lg, sqrt

COR = {'ML-KEM-512': -138.8, 'ML-KEM-768': -164.8, 'ML-KEM-1024': -174.8}  # failure rates of FIPS 203
# strengths: the key searches that define the categories, and the core-SVP estimate for ML-KEM-768
LAMBDA = (('AES-128', 128), ('AES-192', 192), ('AES-256', 256), ('core-SVP, block size 625', 0.292 * 625))
# honest key pairs; a full chain's parts and rebuilds
KEYS, PARTS, N, U = 2.0**33, 2.0**40, 2.0**64, 2.0**30

print('Theorem A(b), the failure term as Q_k Q_e cor, with one encapsulation for each output but the change')
for n in (3, 4095):
    enc = PARTS + N * (n - 1)
    print(f'  requests of {n} actions: Q_e {lg(enc):.1f}')
    for name, cor in COR.items():
        # shared accounts: (KEYS + A)(enc + A) cor = 1/2
        b, c = KEYS + enc, KEYS * enc - 2.0 ** (-1 - cor)
        own = (sqrt(b * b - 4 * c) - b) / 2
        print(f'    {name}: floor {lg(KEYS * enc) + cor:.1f}; bits, shared {lg(own):.2f}')

factor = lg(8 * U * 2.0**66)
print(f'\nTheorem B at N_c = 2^66: factor 8 U N_c {factor:.0f}')
for name, cor in COR.items():
    print(f'  {name}: failure term {factor + cor:.1f}; times T, it reaches 1/2 at lg T {-1 - factor - cor:.1f}')
offset = factor + lg(3) + 1
print(f'  three advantages T/2^lambda reach 1/2 at lg T = lambda - {offset:.1f}; with N_c = T/16 in parentheses')
for label, lam in LAMBDA:
    print(f'    {label}: {lam - offset:.1f} ({(lam - 1 - lg(3 * 8 * U / 16)) / 2:.1f})')
