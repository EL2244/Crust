"""Appendix B: the reference dealer's draws; section 12.1: the group key and the stored record."""
import numpy as np
from params import *
from hashes import G, Hash, num
import mldsa
from block import key_test, key_a
from table import *
from samplers import Chain
GAMMA0_64 = 78047541269218047953
def centre(a, k): return GAMMA0_64 * (49 * int(a[0]) if k == 0 else 2 * int(a[k]))
def Round(st, a, k):
    c = centre(a, k)
    while True:
        x = int(Chain(st, *CHAIN['gamma'], c % 2**64)[0])
        if -26 <= x <= 27: return (c >> 64) + x
def bounded(st, kind, n):
    while True:
        e = Chain(st, *CHAIN[kind], 0, n)
        if float((e * e).sum())**.5 <= BOUND[kind]: return e.reshape(-1, 256)
def secrets(seed):
    D = lambda purpose, n=0: G('dealer', seed, purpose, n); sec = dict(xis=[]); st = D('signing key')
    while True:
        xi = st.read(32); sec['xis'].append(xi); key = mldsa.keygen_internal(xi); s = np.concatenate([key['s1'], key['s2']])
        if key_test(s): break
    by = lambda st, n: np.frombuffer(st.read(n), dtype=np.uint8).astype(np.int64)
    st = D('main key')
    while True:
        x = by(st, 61440) % 32; sk = np.where(x == 0, 1, np.where(x == 1, -1, 0)).reshape(240, 256); e = embed_abs(sk)
        if e.max() <= 643.8 and (e**2).sum(axis=3).max() <= 2255000 and (e**2).sum() / 2 <= 230680000: break
    tr = lambda x: (x & 1) - ((x >> 1) & 1); st = D('opening key')
    while True:
        ok = tr(by(st, 15360)).reshape(60, 256)
        if embed_abs(ok).max() <= 902.5: break
    st = D('lock keys')
    while True:
        g = tr(by(st, 4800)).reshape(5, 960)
        if (g * g).sum(axis=1).max() <= 27**2: break
    st = D('gamma'); a = key_a(s)
    sec.update(key=key, s=s, sk=sk, ok=ok, g=g, Gamma=[Round(st, a, k) for k in range(128)],
               e_seed=np.array([bounded(D('seed row', b), 'seed', 61440) for b in range(3)]), tseed=D('table').read(SEED_BYTES), D=D)
    return sec
def row_err(sec, name, r): return sec['e_seed'][r] if name == 'seed' else bounded(sec['D']('error ' + name, r), 'error', entries_of(name))
def small_rows(sec): return sec['tseed'] + b''.join(row_bytes(nm, make_row(sec['tseed'], nm, r, sec, row_err(sec, nm, r))) for nm in SMALL for r in range(KIND[nm][1]))
def shares(sec, T, N, table):
    D = sec['D']; th = table_hash(table); group = th + bytes([T, N]) + sec['key']['pk'] + th; coef = []
    for d in range(1, T): st = D('sharing', d); coef.append(np.array([uniform_np(st, p, 15360).reshape(60, 256) for p in QS[:6]]))
    mods = np.array(QS[:6]).reshape(6, 1, 1); keys = {}
    for i in range(1, N + 1):
        sh = np.zeros((6, 60, 256), dtype=np.int64)
        for c in reversed(coef): sh = (sh + c) * i % mods
        keys[i] = dict(group=group, i=i, share=pack_modQ((sh + sec['ok'][None]) % mods), ck=D('coin key', i).read(32),
                       pair=[bytes(32) if j == i else D('pair key', 256 * min(i, j) + max(i, j)).read(32) for j in range(1, N + 1)])
    return group, keys
