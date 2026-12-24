# The SHA-2 signers in the wallet shell: millions of cycles for one approval, the mean of 16 default payments, with the shell's self-tests.
from sets import *; os.chdir(HERE); sys.path.insert(0, HERE + '/../device-shell'); import shell, wallet as w
def wallet(name, plain=False):
  """The image, and aux as a function of the device's seed."""
  s, f = sources(name, plain); e = shell.build('build/w%s%d.elf' % (name, plain), s, f + ' -O2 -DPASSES=2 -DMEASURE', lane=shell.LANE_SLH)
  return e, lambda seed, i=0: (lambda pk: pk[len(pk) // 2:])(reference(name, signing_seed(seed, i), b'', sign=False))
def signing_seed(seed, i=0): return w.H(31, w.H(208, w.T(303, seed), 0, i), 5, 1)
if __name__ == '__main__':
  os.environ['WS'] = '1'; seed = bytes(range(32))
  for name in ('SHA2-128f', 'SHA2-192f'):
    e, aux = wallet(name); y = shell.symbols(e); d = shell.Device(e, seed); P = [d.payment(i, aux=aux(seed)) for i in range(16)]; R = [shell.run(e, q, seed) for q, m in P]; r = R[0]; t = {k: sum(x['at'][k] for x in R) / 16 for k in (72, 99)}
    print('%s equal %s, reply %d | %.1f, before the screen %.1f | slow flash x%.2f | flash %d, RAM while signing %d | serving a host that has just started %.0f' % (name, all(x['reply'] == reference(name, signing_seed(seed), m)[1] for x, (q, m) in zip(R, P)),
          len(r['reply']), t[99] / 1e6, t[72] / 1e6, r['waits'][1], r['flash'], y['_bss_end'] - y['_ram'] + r['cnt'][2], shell.restore(e, seed) / 1e6), flush=True)
