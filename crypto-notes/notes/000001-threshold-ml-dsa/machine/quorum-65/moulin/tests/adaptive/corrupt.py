"""A world that logs the public acts of each party, and corrupts parties adaptively: what is taken is the secret; stored shares and stores are formed again from it."""
import sys, os
M = os.environ['MOULIN']; sys.path[:0] = [M + '/tests', M + '/ref']
from world import *; from hand import *; import mldsa as fips
res = []
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, flush=True); print('    ', note, file=sys.stderr, flush=True)
def end(): print('%d of %d plays as expected' % (sum(res), len(res))); sys.exit(not all(res))
mark = lambda p: [hashlib.blake2b(x).digest() for x in p.store]
class Late(World):
    """acts[p]: ('start', e, inp, msg, coins), ('call', j, e, inp, msg), ('copy', j), each with the hashes of the store after it if p is watched"""
    def __init__(s, out, seed, watch=()): super().__init__(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=seed); s.acts, s.own, s.watch = {}, {}, set(watch)
    def note(s, P, a): s.acts.setdefault(P.who, []).append((a, P.who in s.watch and mark(P)))
    def start(s, p, e, other, inp, coins=None):
        coins = coins or s.rnd(64) + struct.pack('<Q', 1); P, m = super().start(p, e, other, inp, coins); fl = next((x[0] for x in s.files.get(p, []) if x[0][:64] == inp[:64]), b'')
        add = {'keygen': bytes([p[1]]) + s.description(p[0]), 'batch': fl, 'leave': fl + s.description(other), 'join': bytes([p[1]]) + s.description(p[0]) + s.description(other)}[e]
        s.own.setdefault(p, []).append(P); s.note(P, ('start', e, inp, s.ek[p] + add, coins)); return P, m
    def call(s, P, e, inp, msg=b''):
        o = super().call(P, e, inp, msg); l = s.own.get(P.who, [])
        if any(P is x for x in l): s.note(P, ('call', [P is x for x in l].index(True), e, inp, msg))
        return o
    def copy(s, P): c = P.copy(); l = s.own[P.who]; j = [P is x for x in l].index(True); l.append(c); s.note(c, ('copy', j)); return c
    def replay(s, p, secret, acts, stop=None):
        """processes, stored shares, and the number of acts after which both parts of the store are as logged; stop(act) ends the replay before an act"""
        l, files, same = [], [], 0
        for a, h in acts:
            if stop and stop(a): break
            if a[0] == 'start':
                P = s.b.proc(); P.who = p; x = next((x[1] for x in files if x[0][:64] == a[2][:64]), b'') if a[1] in ('batch', 'leave') else b''
                P.start(a[1], a[2], a[3], secret + x, a[4]); l.append(P)
            elif a[0] == 'copy': P = l[a[1]].copy(); l.append(P)
            else:
                P = l[a[1]]; o, x = P.call(*a[2:])
                if x: files.insert(0, (o[:6637], x))
            same += h == mark(P) if h else 0
        return l, files, same
    def corrupt(s, p):
        """True if the replay gives all logged stores, the present stores and the stored shares; the party then runs on the replay, and its own memory is wiped"""
        l, files, same = s.replay(p, s.sk[p], s.acts[p]); ok = same == len(s.acts[p]) and [mark(x) for x in l] == [mark(x) for x in s.own[p]] and files == s.files.get(p, [])
        for P, x in zip(s.own[p], l): [a.fill(0) for a in P.store]; P.store = x.store
        s.files[p] = files; s.watch.discard(p); return ok, '%d acts, %d processes, %d stored shares' % (same, len(l), len(files))
cen = lambda x, m=P: x - m if x > m // 2 else x
def key(shares):
    """the value at 0 through the shares {party: secret part of a stored share}, if it is short"""
    s = [cen(x) for x in at({i + 1: dec(x, 2816) for i, x in shares.items()}, 0)]; return s if max(map(abs, s)) <= 4 else None
def forge(pk, s, msg=b'\0\0never asked'):
    """a signature from s_1 alone; True if the stock verifier accepts it"""
    s1 = np.array(s[:1280], np.int64); g = np.random.default_rng(1); mu = fips.H(fips.H(pk, 64) + msg, 64)
    for _ in range(100):
        y = g.integers(1 - (1 << 19), 1 << 19, 1280); w1 = fips.decompose(fips.mul_a(pk[:32], y))[0]; ct = fips.H(mu + fips.pack(4, w1), 48)
        x = fips.assemble(pk, ct, 0, w1, y + fips.mul_c(fips.sample_in_ball(ct), s1) - fips.offset(0))
        if x: return verify(pk, msg, x)
    return False
def opened(m, th, N):
    """the texts of the messages m = {place: message} of one round that open under a sum of tags in m"""
    r = {}
    for i in m:
        got = [m[j][64 * (i - (i > j)):][:64] for j in m if j != i]; c = m[i][64 * (N - 1):]
        for n in range(len(got) + 1):
            for u in itertools.combinations(got, n):
                k = bytes(64)
                for x in u: k = xor(k, x)
                if c[:64] == cs(82, k + th + bytes([i, 0]), 64): r[i] = xor(c, cs(82, k + th + bytes([i, 0]), len(c)))[64:]
    return r
thOf = lambda p: bytes(p.store[0][7104:7168])
