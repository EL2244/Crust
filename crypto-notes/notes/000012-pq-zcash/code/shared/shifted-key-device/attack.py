# What a host learns from a faulty reply, given the honest reply to the same request.
from kit import *
from faults import *
import host, numpy as np
def calls(t, name, to=None):
  """addresses of the calls in a function, with their targets"""
  a = t.sym[name]; end = min(x for x, n in t.text if x > a); t.asm(a)
  found = [(x, t.fn(int(o, 16))) for x, (m, o) in sorted(t.listing.items()) if a <= x < end and m == 'bl']
  return [c for c in found if to in (None, c[1])]
def sending(t, p):
  """where signer_sign goes on once it has tested the result: the first instruction after its last conditional branch before the reply"""
  go = None
  for a in sorted({a for q, a, _ in t.sites if q >= p - 1 and t.fn(a) == 'signer_sign'}):
    m, o = t.asm(a)
    if m == 'bl' and t.fn(int(o, 16)) == 'port_send': return go
    if go == 0: go = a
    if m.split('.')[0] in ('cbz', 'cbnz', 'beq', 'bne'): go = 0
def left(elf, inp):
  """nonzero words that a clean run leaves in the work area and on the stack below the frame of signer_sign"""
  t = Target(elf, inp, procs=1); m = t.clean['ram']; w = t.sym['signer_work'] - 0x20000000; n = int.from_bytes(t.flash[t.sym['signer_work_len'] - 0x08000000:][:4], 'little'); t.close()
  return sum(m[i:i + 4] not in (bytes(4), b'\xa5' * 4) for i in [*range(w, w + n, 4), *range(len(m) // 2, len(m) - 96, 4)])   # the unused stack is filled with a5
class Case:
  def __init__(s, scheme, R):
    s.S = host.Scheme(scheme); s.seed, s.msg, s.build = R.randbytes(32), R.randbytes(32), R.randbytes(32); s.x = s.S.key(s.seed)[0]
    s.p = s.S.plan(s.S.export(s.seed), s.build, s.msg, R.randbytes(160)); s.input = request(1, s.seed, s.msg, image=s.build, aux=s.p['request'])
  def learned(s, good, out):
    """The number of polynomials of s1 that follow from the two replies."""
    c, z, _ = s.S.parse(good[-4672:]); known = s.p['r'] + s.p['a'][:7]; found = set(); out = out[-4672:] if len(out) == len(good) else out
    def test(j, v):
      if v is not None and (v == s.x[j]).all(): found.add(j)
    if len(out) == 4672:   # the same mask under another challenge
      d = host.ball(out[:64]); y = (1 << 19) - host.unpack(out[64:4544], 20).reshape(7, 256)
      if d is not None and (d != c).any():
        for j in range(7): q = host.div(z[j] - y[j], c - d); test(j, None if q is None else q - known[j])
    w = np.frombuffer(out[:len(out) // 1024 * 1024], '<i4').reshape(-1, 256).astype(np.int64)
    for j, v in enumerate(w[:7]):   # memory: the shifted secret or the mask, transformed or not
      for u in (v, host.cen(host.intt(v))):
        test(j, u - known[j]); q = host.div(z[j] - u, c); test(j, None if q is None else q - known[j])
    return len(found)
  def kind(s, good, r):
    o = r['out']
    if s.seed in o: return 'seed sent'
    if len(o) >= 65536: return 'trap or hang'   # stray writes to the emulator's own port
    if o == good: return 'same reply'
    if len(o) > 33 and r['cnt'][-2:] == [6, 0]: return 'halt'   # after a stray write to the emulator's own port
    if len(o) > 33:
      n = s.learned(good, o); v = s.S.verify(s.p['t1'], s.p['mu'], o[-4672:]) and len(o) == len(good)
      return ('second valid row' if v else 'other bytes') + (', %d of 7 secret polynomials' % n if n else '')
    return 'trap or hang' if r['status'] else 'refusal' if o else 'halt'
