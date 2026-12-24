# Builds a signer. image(out, scheme, ...) links it with a frame (by default frame.c) and returns the path of the image.
import os, sys, struct
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + '/../device-kit']
from kit import *
import host
words = lambda b: ','.join(map(hex, struct.unpack('<%dI' % (len(b) // 4), b)))
def sources(dir, scheme, kat=0):
  """Writes constants.h into dir, and returns the signer's sources."""
  os.makedirs(dir, exist_ok=True); a = host.cen(host.A).transpose(0, 2, 1).reshape(-1)
  open(dir + '/constants.h', 'w').write('static const i32 MATRIX[] = {%s};\nstatic const u32 PID[8] = {%s}, LEDGER[10] = {%s};\n#define KAT %du\n' % (
    ','.join(map(str, a)), words(host.Scheme(scheme).pid), words(host.NET + host.CHAIN), kat))
  return [HERE + '/signer.c', HERE + '/kernels.s', KIT + '/shake.c', KIT + '/ntt_asm.s']
def image(out, scheme, runs=2, fixed=0, flags='', frame=[HERE + '/frame.c']):
  d = out + '.d'; f = '-I%s -I%s -DSCHEME=%d -DRUNS=%d -DFIXED=%d %s' % (d, HERE, scheme, runs, fixed, flags)
  link(out, sources(d, scheme) + [HERE + '/frame.c'], f + ' -DREPORT'); kat = em.run(out, request(2, bytes(32)))['cnt'][0]   # the known answer, from a first link
  return link(out, sources(d, scheme, kat) + list(frame), f)
