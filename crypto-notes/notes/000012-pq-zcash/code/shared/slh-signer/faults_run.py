# Single faults on SHA2-128f. A reply counts as a second use if some layer is signed by the right one-time key on another value: all its 35 values lie on the key's chains, and some lie at other places. That is what grafting needs.
from sets import *; from faults import *; import random, collections, hashlib, struct
os.chdir(HERE); R = random.Random(3); seed, m = R.randbytes(32), R.randbytes(32); pk, good = reference('SHA2-128f', seed, m); N = int(os.environ.get('N', 600)); A, B = 16 + 33 * 7 * 16, 38 * 16
sk, pub = blake3(seed).digest(16), pk[:16]; sha = lambda x: hashlib.sha256(x).digest(); h = sha(good[:16] + pk + bytes(2) + m)
dg = b''.join(sha(good[:16] + pub + h + struct.pack('>I', c)) for c in (0, 1)); tree, leaf = int.from_bytes(dg[25:33], 'big') % 2**63, dg[33] % 8; chains = []
for l in range(22):
  F = lambda t, i, j, x: sha(pub.ljust(64, b'\0') + struct.pack('>BQB3I', l, tree, t, leaf, i, j) + x)[:16]; layer = []
  for i in range(35):
    v = [F(5, i, 0, sk)]
    for j in range(15): v.append(F(0, i, j, v[-1]))
    layer.append(set(v))
  chains.append(layer); leaf, tree = tree % 8, tree >> 3
part = lambda o, l: [o[A + B * l + 16 * i:A + B * l + 16 * i + 16] for i in range(35)]
assert all(x in c for l in range(22) for x, c in zip(part(good, l), chains[l]))
z = seed + blake3(seed).digest(32); z += b''.join(z[i:i + 4][::-1] for i in range(32, 48, 4)); SECRET = [z[i:i + 8] for i in range(0, len(z) - 4, 4)]   # SK.seed also as big-endian words
def kind(r):
  o = r['out']
  if r['status'] == 9: return 'emulator failed'
  if o == good: return 'same'
  if o == good[:len(o)]: return 'trap or hang' if r['status'] else 'refused' if not o else 'cut short'
  if any(x in o for x in SECRET): return 'SK.seed, SK.prf or the seed sent'
  return 'second use of a one-time key' if any(part(o, l) != part(good, l) and all(x in c for x, c in zip(part(o, l), chains[l])) for l in range(22)) else 'other bytes'
for passes in (1, 2):
  t = Target(image('SHA2-128f', passes, flags='-O2 -mllvm -ifcvt-limit=0'), request(1, seed, m, aux=pk[16:]), slack=2, procs=int(os.environ.get('PROCS', 4))); S = [x for x in t.sites if x[0] >= 1]; W = [x[2] for x in S]
  when = lambda: (lambda x: (x[0], x[1], R.randrange(1, x[2] + 1)))(R.choices(S, W)[0]); own = [x for x in S if not t.fn(x[1]).startswith(('sha256', 'b3_'))]
  for name, J in (('register flips', [job(reg(*when(), R.randrange(13), 1 << R.randrange(32))) for _ in range(N)]), ('skips outside the hash kernels, each site once', [job(skip(p, pc, R.randrange(1, k + 1))) for p, pc, k in own]),
                  ('stuck bits in the work area', [job(stuck(1, t.sym['signer_work'] + R.randrange(1800), 1 << R.randrange(8), R.choice((CLEAR, SET)))) for _ in range(N // 3)])):
    K = list(map(kind, t.run(J))); print('passes', passes, len(J), name, dict(sorted(collections.Counter(K).items())), flush=True)
    if passes == 2 and name[:5] == 'skips': print('  by function:', dict(collections.Counter(t.fn(j['f'][0][2]) for j, k in zip(J, K) if k[:2] in ('se', 'SK'))))
  t.close()
