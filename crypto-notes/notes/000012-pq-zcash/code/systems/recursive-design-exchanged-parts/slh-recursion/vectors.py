#!/usr/bin/env python3
"""Compares the signer with slh-counts/slh.py, byte for byte, and has OpenSSL (3.5 or later) verify its signatures."""
import os, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '../slh-counts'))
from slh import S
s, ctx, equal, accepted, refused = S('SHA2', '128f'), b'pq-slh', 0, 0, 0
for n in range(1, 6):
    pk, m, sig = map(bytes.fromhex, subprocess.check_output([here + '/target/release/vector', str(n)], text=True).split())
    sk, prf, seed = (bytes([n + i]) * 16 for i in range(3))
    equal += pk == s.keygen(sk, prf, seed) and sig == s.sign(sk, prf, pk, bytes([0, len(ctx)]) + ctx + m, seed)
    with tempfile.TemporaryDirectory() as d:
        for name, x in ('k', bytes.fromhex('3030300b0609608648016503040315032100') + pk), ('s', sig), ('m', m), ('x', m[::-1] + b'x'):
            open(f'{d}/{name}', 'wb').write(x)
        ok = lambda f: subprocess.run([os.environ.get('OPENSSL', 'openssl'), 'pkeyutl', '-verify', '-pubin', '-keyform', 'DER', '-inkey', d + '/k', '-rawin',
                                       '-in', f'{d}/{f}', '-sigfile', d + '/s', '-pkeyopt', 'context-string:' + ctx.decode()], capture_output=True).returncode == 0
        accepted, refused = accepted + ok('m'), refused + (not ok('x'))
print(f'of 5 keys and signatures, {equal} equal the reference; OpenSSL accepts {accepted}, and refuses {refused} on another message')
