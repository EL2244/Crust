# The time of a signer is a line in the number of attempts. attempts(set) gives their mean and 99th percentile over 20,000 signatures of mldsa.py
# (python3 fit.py > attempts.out writes them), and fit(samples, set) the line's values there.
import os, random, numpy as np; from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
def count(a):
  from mldsa import Set
  s = Set(a[0]); r = random.Random(str(a)); sk = s.keygen(r.randbytes(32))[1]; return [s.sign(sk, r.randbytes(32), b'', r.randbytes(32))[1] for _ in range(20)]
def attempts(n): return next(tuple(map(float, l.split()[3::2])) for l in open(HERE + '/attempts.out') if l.startswith('ML-DSA-%d' % n))
def fit(samples, n):
  """samples: (attempts, cycles). Millions of cycles at the mean and at the 99th percentile, and for one more attempt."""
  x, y = np.array(samples, float).T; b, a = np.polyfit(x, y / 1e6, 1); m, p = attempts(n); return a + b * m, a + b * p, b
if __name__ == '__main__':
  with Pool(int(os.environ.get('PROCS', 4))) as P:
    for n in (44, 65, 87): v = np.array(sum(P.map(count, [(n, i) for i in range(1000)]), [])); print('ML-DSA-%d attempts: mean %.3f p99 %d' % (n, v.mean(), np.quantile(v, .99, method='higher')), flush=True)
