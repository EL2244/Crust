"""The capped window: attacks on weakened rules. A dither that reads the hidden one, reports from a restarted process, and the premise on disks.

Run: python3 window_attacks.py
"""
import random
import sys

import numpy as np

from _fips204 import G2, K, L, Q, centre, challenge, expand_a, intt, mat, ntt, sample_in_ball

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
rng = np.random.default_rng(5)
G = 2*G2
def ball(n):
    c = np.zeros((n,256), np.int8); idx = np.argsort(rng.random((n,256)),1)[:,:49]
    np.put_along_axis(c, idx, rng.choice(np.array([-1,1],np.int8),(n,49)),1); return c
times = lambda ch,x: centre(intt(ch*ntt(x)%Q))
# part 1
A = expand_a(rng.bytes(32)); s2 = rng.integers(-4,5,(K,256))
def arm(name, rng):
    """The attacker reads the wrap from w1 + psi' modulo 16, at the offset that serves it best."""
    refused, hits = 0, np.zeros(16, np.int64)
    for it in range(300):
        y = np.rint(rng.normal(0,120000*0.6**.5,(L,256))).astype(np.int64); yp = np.rint(rng.normal(0,600*3**.5,(K,256))).astype(np.int64)
        u = rng.integers(0,16,(K,256)) * (name != "no hidden dither"); U = 15-u if name == "the corrupt dither reads u" else 7
        X = (16*((intt(mat(A,ntt(y)))+yp)%Q)+u+U+8*G)%(16*Q)
        w1, x = X//Q, X%Q                      # the rule is b = 0
        c = sample_in_ball(challenge(rng.bytes(64), w1)); e = times(ntt(c), s2)
        psi = (x-16*e)%Q
        if psi.min()>=259+16*196 and psi.max()<Q-3-16*196: continue
        refused += 1
        true = ((psi-(x-16*e))//Q)
        edge = (psi<16*60)|(psi>=Q-16*60)
        hits += np.bincount(((w1+psi-true)%16)[edge], minlength=16)
    print(name, "| refused attempts", refused, "of 300 | places near the cut", hits.sum(), "| wrap read correctly at the best offset", hits.max(), flush=True)
    return int(hits.max()), int(hits.sum())
read = [arm("the corrupt dither reads u", rng), arm("the corrupt dither is fixed", rng), arm("no hidden dither", np.random.default_rng(6))]
# part 2: each place near the cut gives an exact half-space on s2
s = s2[0].astype(float)
got = []
for lg in (16, 18):
    n = int(2**lg*256*2*16*45/Q)              # places with depth under 45 in one polynomial, over attempts of all kinds; each lies in a refused one
    V = ball(n).astype(np.float32); D = rng.integers(-45,46,n)   # a signed rotation of c* is distributed as c; both edges give [<v,s> >= D] for D of either sign
    yb = np.where(V@s>=D,1.,-1.).astype(np.float32); th = (D-0.5).astype(np.float32)
    x = np.zeros(256,np.float32)
    for T in (8.,4.,2.,1.,0.5):                # logistic fit with a falling temperature, Newton steps
        for _ in range(6):
            z = yb*(V@x-th)/T; p = 1/(1+np.exp(np.clip(z,-30,30)))
            g = -(V.T@(yb*p))/T; w = p*(1-p)/T**2
            H = (V*w[:,None]).T@V + 1e-3*np.eye(256)
            x = np.clip(x-np.linalg.solve(H,g).astype(np.float32),-4.5,4.5)
    r = np.clip(np.rint(x),-4,4)
    got.append(int((r==s).sum())); print("2^%d attempts, %d half-spaces: %d of 256 coefficients right" % (lg, n, got[-1]), flush=True)

# the ledger at one root, with processes, disks that are set back, and live attempts
P = 640
class World:
    def __init__(s, honest, corrupt, limit, U0=0):
        s.H, s.C, s.limit, s.t = honest, corrupt, limit, 0
        s.states = {i: [dict(U=U0, O=frozenset(), parent=None, dealt=None)] for i in honest}   # all states ever written; parent = state written over
        s.disk = {i: 0 for i in honest}
        s.procs, s.reqs, s.att, s.reports = [], {}, {}, {}
        s.base = U0; s.peak = 0; s.each_time = True; s.late = 0
    def tick(s):
        s.t += 1
        s.peak = max(s.peak, s.live()); s.each_time &= s.premise()
    def start(s, i): p = dict(i=i, at=s.disk[i], nonce=None, mem={}, dead=False); s.procs.append(p); return p
    def setdisk(s, i, k): s.disk[i] = k
    def led(s, p): return s.states[p['i']][p['at']]
    def write(s, p, U, O, dealt=None):
        i = p['i']
        if s.disk[i] != p['at']: p['dead'] = True; p['nonce'] = None; return False     # memory is lost: attempts are never answered, and never closed in view of the game
        s.states[i].append(dict(U=U, O=O, parent=p['at'], dealt=dealt)); p['at'] = s.disk[i] = len(s.states[i]) - 1; return True
    def hello(s, p):
        if p['dead']: return
        s.t += 1; p['nonce'] = s.t; return s.t
    def request(s, procs, S, K, U, O):
        rid = len(s.reqs); s.reqs[rid] = dict(n={p['i']: p['nonce'] for p in procs}, S=S, K=K, U=U, O=O, age=max(p['nonce'] for p in procs), by={}); return rid
    def deal(s, p, rid):
        r = s.reqs[rid]; L = s.led(p)
        if p['dead'] or p['nonce'] is None or r['n'][p['i']] != p['nonce'] or r['U'] < L['U'] or not r['O'] >= L['O'] or r['K'] < 0 or not all(x[2] >= 0 for x in r['O']): return False
        p['nonce'] = None
        if r['U'] + P * (sum(x[2] for x in r['O']) + r['K']) > s.limit: return False
        if not s.write(p, r['U'], r['O'] | {(rid, r['S'], r['K'])}, rid): return False
        r['by'][p['i']] = p
        if p['i'] in r['S']: p['mem'][rid] = dict(rep=0, st={k: 'new' for k in range(r['K'])})
        s.tick(); return True
    def dealt(s, rid): return len(s.reqs[rid]['by']) == len(s.H)
    def signers(s, rid): return [s.reqs[rid]['by'][i] for i in s.reqs[rid]['S'] if i in s.H]
    def top(s, p, rid, k, c):
        if p['dead'] or rid not in p['mem'] or p['mem'][rid]['st'][k] != 'new' or not all(j in s.reqs[rid]['by'] for j in s.H if j not in s.reqs[rid]['S']): return False
        p['mem'][rid]['st'][k] = 'top'; a = s.att.setdefault((rid, k), dict(called=set(), closed=False, c=c, ans=set())); a['called'].add(p['i'])
        if s.settled(rid, k) and a['closed']: s.late += 1
        s.tick(); return True
    def settled(s, rid, k): return (rid, k) in s.att and all(i in s.att[rid, k]['called'] for i in s.reqs[rid]['S'] if i in s.H)
    def release(s, p, rid, k):
        if p['dead'] or rid not in p['mem'] or p['mem'][rid]['st'][k] != 'top' or not s.settled(rid, k): return False
        p['mem'][rid]['st'][k] = 'done'; p['mem'][rid]['rep'] += s.att[rid, k]['c']; s.att[rid, k]['ans'].add(p['i']); s.tick(); return True
    def close(s, p, rid):
        if p['dead'] or rid not in p['mem']: return False
        m = p['mem'].pop(rid)
        for k, st in m['st'].items():
            if st != 'done': s.att.setdefault((rid, k), dict(called=set(), closed=False, c=0, ans=set()))['closed'] = True
        s.reports[rid, p['i']] = m['rep']; s.tick(); return True
    def settle(s, p, tr, f, use=True):
        L = s.led(p)
        if p['dead'] or tr not in L['O']: return False
        rid, S, K = tr; have = [0 for i in s.C if i in S] + sorted(s.reports[rid, i] for i in S if (rid, i) in s.reports)
        add = min(max(have[:f + 1]), K * P) if use and len(have) >= f + 1 else K * P
        ok = s.write(p, L['U'] + add, L['O'] - {tr}); s.tick(); return ok
    def live(s): return s.base + sum(a['c'] for (rid, k), a in s.att.items() if s.settled(rid, k) and not a['closed'])
    def complete(s): return s.base + sum(a['c'] for (rid, k), a in s.att.items() if all(i in a['ans'] for i in s.reqs[rid]['S'] if i in s.H))
    def premise(s):
        d = sorted((r['age'], rid) for rid, r in s.reqs.items() if s.dealt(rid))
        def online(a, b):
            for i in s.H:
                for k, st in enumerate(s.states[i]):
                    if st['dealt'] == b:
                        x = st['parent']
                        while x is not None:
                            if s.states[i][x]['dealt'] == a: return True
                            x = s.states[i][x]['parent']
            return False
        return all(online(a, b) for (_, a), (_, b) in zip(d, d[1:]))

def directed(r, K=32, c=49):
    """N = 3, f = 1. r batches of K attempts are live side by side on a budget with room for one. Bridges of size 1 mend the premise at the end."""
    room = (K + 1) * P; U0 = 10 ** 6; w = World([1, 2], [3], U0 + room, U0); S = (1, 2, 3)
    two = w.start(2); O = frozenset(); pend = []
    for j in range(r):
        w.setdisk(1, 0); one = w.start(1); w.hello(one); w.hello(two)
        a = w.request([one, two], S, K, U0, O); assert w.deal(one, a) and w.deal(two, a)
        for k in range(K): assert w.top(one, a, k, c) and w.top(two, a, k, c)
        if j == r - 1: break
        w.hello(one); w.setdisk(2, 0); nxt = w.start(2); w.hello(nxt)
        b = w.request([one, nxt], (2, 3), 1, U0, frozenset()); assert w.deal(nxt, b)      # the bridge: party 2 deals it now, party 1 much later
        pend.append((one, a, b, O)); two = nxt; O = frozenset({(b, (2, 3), 1)})
    peak = w.live()
    for one, a, b, O in pend:
        w.close(w.reqs[b]['by'][2], b)
    for one, a, b, O in pend:
        assert w.close(one, a); w.setdisk(1, one['at'])
        for tr in list(w.led(one)['O']): assert w.settle(one, tr, 1)
        assert w.deal(one, b)
    return (peak - U0) / room, (w.complete() - U0) / room, w.premise(), w.each_time

def late_settle():
    """Signer 1 calls Top, closes and reports. All drop the triple at zero. Signer 2 then calls Top, and the attempt is settled."""
    w = World([1, 2], [3], 640 * 4); a, b = w.start(1), w.start(2); w.hello(a); w.hello(b)
    r = w.request([a, b], (1, 2, 3), 4, 0, frozenset()); assert w.deal(a, r) and w.deal(b, r)
    w.top(a, r, 0, 49); w.close(a, r); tr = (r, (1, 2, 3), 4); w.settle(a, tr, 1); w.settle(b, tr, 1)
    before = w.settled(r, 0); w.top(b, r, 0, 49)
    return before, w.settled(r, 0), w.led(a)['O'], w.led(b)['O'], w.premise(), w.each_time

def rand(seed, steps=160):
    R = random.Random(seed); H = [1, 2] if R.random() < .6 else [1, 2, 4]; w = World(H, [3], P * 6); back = R.choice([0, .02, .06, .15])
    cur = {i: w.start(i) for i in H}
    for _ in range(steps):
        x = R.random(); p = R.choice(w.procs[-8:]); i = p['i']
        if x < back: w.setdisk(i, R.randrange(len(w.states[i]))); w.start(i)
        elif x < back + .04: w.setdisk(i, p['at'])
        elif x < .35:
            ps = []
            for j in H:
                c = [z for z in w.procs[-8:] if z['i'] == j and not z['dead']] or [w.start(j)]
                z = R.choice(c)
                if z['nonce'] is None or R.random() < .3: w.hello(z)
                ps.append(z)
            sub = ps if R.random() < .6 else R.sample(ps, 1)
            U = max(w.led(z)['U'] for z in sub); O = frozenset().union(*[w.led(z)['O'] for z in sub])
            S = tuple(sorted(R.sample(H, R.randint(1, len(H))) + [3])); rid = w.request(ps, S, R.randint(1, 3), U, O)
            for z in ps:
                if R.random() < .8:
                    if back and R.random() < .5: w.setdisk(z['i'], z['at'])
                    w.deal(z, rid)
        elif x < .45 and w.reqs:
            if back: w.setdisk(i, p['at'])
            for rid in list(w.reqs)[-6:]:
                if w.reqs[rid]['n'][i] == p['nonce']: w.deal(p, rid); break
        elif x < .7 and p['mem']:
            rid = R.choice(list(p['mem']))
            for k in range(w.reqs[rid]['K']):
                for z in w.reqs[rid]['by'].values():
                    if R.random() < .85: w.top(z, rid, k, P)
        elif x < .78 and p['mem']:
            rid = R.choice(list(p['mem'])); k = R.randrange(w.reqs[rid]['K'])
            for z in w.reqs[rid]['by'].values():
                if R.random() < .8: w.release(z, rid, k)
        elif x < .86 and p['mem']: w.close(p, R.choice(list(p['mem'])))
        elif w.led(p)['O']:
            if back: w.setdisk(i, p['at'])
            w.settle(p, R.choice(sorted(w.led(p)['O'])), 1, R.random() < .95)
    return w.premise(), w.each_time, w.peak / w.limit, w.complete() / w.limit, w.late


def restart(rule, K=32, c=49, batches=60):
    """Signer 1 releases a whole batch and restarts. With no rule on who reports, the new process reports zero."""
    w = World([1, 2], [3], (K + 1) * P * 3); one, two = w.start(1), w.start(2)
    for _ in range(batches):
        w.hello(one); w.hello(two); L = [w.led(one), w.led(two)]
        r = w.request([one, two], (1, 3), K, max(x['U'] for x in L), L[0]['O'] | L[1]['O'])
        if not (w.deal(one, r) and w.deal(two, r)): break
        for k in range(K): w.top(one, r, k, c); w.release(one, r, k)
        one = w.start(1)
        if not rule: w.reports[r, 1] = 0
        for z in (one, two): w.settle(z, (r, (1, 3), K), 1)
    return w.complete() / w.limit

hides = lambda r: r[0] < 0.2 * r[1]
check("a dither that reads u shows each wrap, and a fixed one does not; control: with u = 0 a fixed one shows each wrap too",
      read[0][0] == read[0][1] > 50 and hides(read[1]) and read[2][0] == read[2][1] > 50 and not hides(read[2]))
check("2^18 attempts give a polynomial of s2, and 2^16 do not", got[1] >= 250 and got[0] < 200)
check("only the process that dealt reports: the leak is %.2f of the limit; control, any process reports: %.2f" % (restart(True), restart(False)), restart(True) <= 1 < restart(False))
x = directed(40); check("control, the premise read at the end of the run only: live attempts reach %.2f times the room" % x[0], x[0] > 1 and x[2] and not x[3])
runs = [rand(seed) for seed in range(4000)]; each = [r for r in runs if r[1]]
check("with the premise at each time, %d random runs never pass the limit, and %d meet it" % (len(each), sum(r[2] == 1 for r in each)), max(r[2] for r in each) == 1)
print(f"{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
