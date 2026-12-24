#!/usr/bin/env python3
"""stock.py LIB.so STOCK N: keys, signatures and verdicts on N keys against OpenSSL, Go and Bouncy Castle (the drivers in STOCK) and Python's cryptography."""
import collections, glob
from impl import *
from malformed import variants
from cryptography.hazmat.primitives.asymmetric import mldsa
I, S, N = load(sys.argv[1]), sys.argv[2], int(sys.argv[3]); R = Rng('stock'); n = collections.Counter(); bad = []
O = {os.path.basename(p): Lines(p) for p in sorted(glob.glob(S + '/openssl-*'))}; A = O | {k: Lines(f'{S}/{k}') for k in ('go', 'bc') if os.path.exists(f'{S}/{k}')}
def same(lib, what, a, b):
    n[lib, what if what in ('keys', 'verdicts') else 'signatures'] += 1
    if a != b: bad.append((lib, what))
def crypt(pk, ctx, m, s):
    try: getattr(mldsa, f'MLDSA{SET}PublicKey').from_public_bytes(pk).verify(s, m, ctx); return True
    except Exception: return False
for i in range(N):
    xi = R(32); pk, sk = keygen(I, xi); Z = bytes(32); rnd = R(32)
    for k, L in A.items(): same(k, 'keys', L.ask('keygen', xi), [hx(pk), hx(sk)])
    K = getattr(mldsa, f'MLDSA{SET}PrivateKey').from_seed_bytes(xi); same('cryptography', 'keys', K.public_key().public_bytes_raw(), pk)
    ctx = R((0, 1, 255, R.below(256))[i % 4]); m = R((0, 1, 2, 62, 64, 70, 71, 72, 207, 208, 702, 766, 1886, 5000)[i % 14]); M = fmt(ctx, m); raw = R(1 + i % 70); u = R(64)
    for e in ('sign', 'quick'):
        h, d, r, x = sign(I, sk, M, rnd, e), sign(I, sk, M, Z, e), sign(I, sk, raw, rnd, e), sign(I, sk, u, rnd, e + '_mu')
        for k, L in A.items():
            same(k, 'hedged', L.ask('pure', xi, ctx, m, rnd), [hx(h)]); same(k, 'deterministic', L.ask('det', xi, ctx, m), [hx(d)])
            if k != 'bc': same(k, 'external mu', L.ask('signmu', xi, u, rnd), [hx(x)])
        for k, L in O.items(): same(k, "raw M'", L.ask('sign', xi, raw, rnd), [hx(r)]); same(k, 'imported sk', L.ask('signsk', sk, raw, rnd), [hx(r)])
        same('self', "mu of M'", sign(I, sk, mu(pk, M), rnd, e + '_mu'), h)
    same('cryptography', 'their signature', verify(I, pk, M, K.sign(m, ctx)), True)
    for p, s in [(pk, h)] + variants(pk, h, R):
        v = verify(I, p, M, s)
        for k, L in A.items(): same(k, 'verdicts', L.ask('vpure', p, ctx, m, s), [str(int(v))])
        same('cryptography', 'verdicts', crypt(p, ctx, m, s), v)
for k in sorted({k for k, _ in n}): print(SET, os.path.basename(sys.argv[1]), k, *[f'{n[k, w]} {w},' for w in ('keys', 'signatures', 'verdicts') if n[k, w]], 'differ:', *{w for x, w in bad if x == k} or ['none'])
sys.exit(len(bad) > 0)
