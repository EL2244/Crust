# ML-DSA keys, signatures and verification by OpenSSL 3.5, the independent implementation that the tests compare with.
import os, subprocess as sp, tempfile
def call(cmd, **files):
  with tempfile.TemporaryDirectory() as d:
    for n, b in files.items(): open(d + '/' + n, 'wb').write(b)
    r = sp.run(cmd.replace('openssl', os.environ.get('OPENSSL', 'openssl')), shell=True, cwd=d, stdout=sp.PIPE, stderr=sp.DEVNULL); return r.returncode, r.stdout
def sign(n, xi, m, ctx, rnd):
  """The public key and the signature."""
  c = ' -pkeyopt hexcontext-string:' + ctx.hex() if ctx else ''
  status, o = call('openssl genpkey -algorithm ML-DSA-%d -pkeyopt hexseed:%s -out k && openssl pkey -in k -pubout -outform DER && openssl pkeyutl -sign -rawin -inkey k -in m -pkeyopt hextest-entropy:%s%s' % (n, xi.hex(), rnd.hex(), c), m=m)
  assert status == 0, 'needs OpenSSL 3.5'; o = o[22:]
  return o[:32 + 320 * (n // 10)], o[32 + 320 * (n // 10):]
def verify(n, pk, m, ctx, sig):
  b = len(pk) + 1; der = b'\x30\x82' + (b + 17).to_bytes(2, 'big') + bytes.fromhex('300b06096086480165030403') + bytes([{44: 17, 65: 18, 87: 19}[n]]) + b'\x03\x82' + b.to_bytes(2, 'big') + b'\0' + pk
  c = ' -pkeyopt hexcontext-string:' + ctx.hex() if ctx else ''
  return call('openssl pkeyutl -verify -rawin -pubin -keyform DER -inkey p -in m -sigfile s' + c, p=der, m=m, s=sig)[0] == 0
