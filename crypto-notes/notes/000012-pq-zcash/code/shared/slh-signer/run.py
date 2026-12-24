# run.py [SET..]: each signer on the emulator against OpenSSL. Millions of cycles for the key, for one pass, for two passes and for the known-answer test.
# A name ending in /c is built without assembly. The work does not depend on the message, apart from a few cycles.
from sets import *; import random
os.chdir(HERE); M = lambda u, a=0, b=98: (dict(u['marks'])[b] - dict(u['marks'])[a]) / 1e6
for arg in sys.argv[1:] or ['SHA2-128f', 'SHA2-128f/c', 'SHA2-192f', 'SHA2-192f/c', 'SHAKE-128f', 'SHA2-128s', 'SHA2-128s/c', 'SHAKE-128s']:
  name, plain = arg.split('/')[0], '/' in arg; R = random.Random(arg); e, e1 = image(name, 2, plain), image(name, 1, plain); runs = 1 if name[-1] == 's' else 3; same = 0
  for i in range(runs):
    seed, m = R.randbytes(32), R.randbytes(32); pk, g = reference(name, seed, m); root = pk[len(pk) // 2:]
    k = em.run(e, request(0, seed)); u = em.run(e, request(1, seed, m, aux=root)); same += k['out'][:len(pk)] == pk and u['out'][:len(g)] == g and u['cnt'] == [0, len(g)]
  o = em.run(e1, request(1, seed, m, aux=root)); t = em.run(e, request(2, seed, m)); f = em.run(e, request(1, seed, m, aux=bytes([root[0] ^ 1]) + root[1:]))
  print('%-12s %5d bytes, equal %d of %d, one pass equal %s | key %.1f, one pass %.1f, two passes %.1f, test %.1f (%s) | flash %d, RAM %d | false root: code %d, %d bytes sent' %
        (arg, len(g), same, runs, o['out'][:len(g)] == g, M(k), M(o), M(u), M(t), 'passes' if t['cnt'][0] == 1 else 'fails', u['flash'], u['ram'] + u['stack'], *f['cnt']), flush=True)
if not sys.argv[1:] or 'SHA2-128f' in sys.argv:
  s, f = sources('SHA2-128f'); e = link('build/lane.elf', s + ['lane_test.c'], f + ' -O2 -DPASSES=2 -DLANE -I.'); q = random.Random(0).randbytes(104); u = em.run(e, q)
  pk, g = reference('SHA2-128f', 0, q[56:88], seeds=q[:48], options='hexcontext-string:%s hextest-entropy:%s' % (q[48:56].hex(), q[88:].hex()))
  print('lane.h, SHA2-128f with a context and opt_rand: equal', u['out'][:32 + len(g)] == pk + g, '| two passes %.1f, RAM %d' % (M(u, 1, 99), u['ram'] + u['stack']))
