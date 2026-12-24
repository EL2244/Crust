"""Four small models for the proof of majority Moulin's sealed layer.

Run: python3 resets-moulin-majority.py
1. A share that is read again from a disk that now holds another key of the same description.
2. Key generation in which the hashes of the first private parts stay out of the transcript hash.
3. Exact check, over a small field, that round 2 of a key run is a known linear shift of one message.
4. Random schedules of replies, copies and End on the order of rounds alone. They test that the reduction feeds each
   base run one history, in order, with its tags in place, ends it only before it commits, and spends attempts once.
"""
import hashlib, itertools, random
from collections import Counter
q, P = 8380417, 16476570255361

def H(*parts, n=64):
    h = hashlib.shake_256()
    for p in parts:
        p = p if isinstance(p, bytes) else repr(p).encode()
        h.update(len(p).to_bytes(4, 'little') + p)
    return h.digest(n)
def val(m, *parts): return int.from_bytes(H(*parts, n=32), 'little') % m
def centred(x, m): x %= m; return x - m if x > m // 2 else x

# ---- 1. two keys under one description
roots = [pow(1753, 2 * i + 1, q) for i in range(256)]
powers = [[pow(r, k, q) for k in range(256)] for r in roots]
def ntt(a): return [sum(x * y for x, y in zip(a, row)) % q for row in powers]
inv256 = pow(256, -1, q)
ipowers = [[pow(powers[i][k], -1, q) for i in range(256)] for k in range(256)]
def intt(a): return [sum(x * y for x, y in zip(a, row)) * inv256 % q for row in ipowers]
def solve(M, b):
    M = [r[:] + [x] for r, x in zip(M, b)]; n = len(M[0]) - 1
    for c in range(n):
        p = next(r for r in range(c, len(M)) if M[r][c]); M[c], M[p] = M[p], M[c]
        i = pow(M[c][c], -1, q); M[c] = [x * i % q for x in M[c]]
        for r in range(len(M)):
            if r != c and M[r][c]:
                f = M[r][c]; M[r] = [(x - f * y) % q for x, y in zip(M[r], M[c])]
    return [M[c][n] for c in range(n)]
def key(rng):
    A = [[[rng.randrange(q) for _ in range(256)] for _ in range(5)] for _ in range(6)]  # by slots
    s = [[rng.randint(-4, 4) for _ in range(256)] for _ in range(11)]
    S = [ntt(p) for p in s]
    t = [[(sum(A[r][c][k] * S[c][k] for c in range(5)) + S[5 + r][k]) % q for k in range(256)] for r in range(6)]
    return A, s, t
def share(rng, flat):  # degree 1, points 1 (corrupt), 2 (honest), 3 (honest, its disk is swapped)
    slope = [rng.randrange(P) for _ in flat]
    return {i: [(x + a * i) % P for x, a in zip(flat, slope)] for i in (1, 2, 3)}
def disk(seed, keeps_record):
    rng = random.Random(seed)
    (A, s, t), (A2, s2, t2) = key(rng), key(rng)
    sh, sh2 = share(rng, sum(s, [])), share(rng, sum(s2, []))
    mask = share(rng, [rng.randrange(P) for _ in range(2816)])
    read3 = sh[3] if keeps_record else sh2[3]
    e = {1: [(x - m) % P for x, m in zip(sh[1], mask[1])], 2: [(x - m) % P for x, m in zip(sh[2], mask[2])],
         3: [(x - m) % P for x, m in zip(read3, mask[3])]}
    # the coordinator and party 1 see e, both public keys and party 1's two shares
    gap = [(e[3][k] - (2 * e[2][k] - e[1][k])) % P for k in range(2816)]
    d = [centred((gap[k] - 3 * (sh2[1][k] - sh[1][k])) * pow(-2, -1, P), P) for k in range(2816)]
    D = [ntt([x % q for x in d[256 * j:256 * j + 256]]) for j in range(11)]
    X = [solve([[(A[r][c][k] - A2[r][c][k]) % q for c in range(5)] for r in range(6)],
               [(t[r][k] - t2[r][k] + sum(A2[r][c][k] * D[c][k] for c in range(5)) + D[5 + r][k]) % q for r in range(6)])
         for k in range(256)]
    got = [[centred(x, q) for x in intt([X[k][c] for k in range(256)])] for c in range(5)]
    return got == s[:5]

# ---- 2. other ciphertexts to two copies in key generation, 3 of 3, party 1 corrupt, 2 good, 3 copied
def first_list(seed, hashed):
    rid, k23 = H('rid', seed), H('k23', seed)
    k12 = H('k12', seed); k13 = [H('k13', seed, b) for b in (0, 1)]  # party 1 picks its ciphertext, so it knows both keys
    def pt(k, i, j): return val(P, 'point', k, rid, i, j)
    def line(x1, y1, x2, y2, x): return (y1 + (y2 - y1) * (x - x1) * pow(x2 - x1, -1, P)) % P
    def share3(k): return (pt(k, 1, 3) + pt(k23, 2, 3) + line(1, pt(k, 3, 1), 2, pt(k23, 3, 2), 3)) % P
    share2 = (pt(k12, 1, 2) + line(3, pt(k23, 2, 3), 1, pt(k12, 2, 1), 2) + pt(k23, 3, 2)) % P
    secret = line(2, share2, 3, share3(k13[0]), 0)
    th = [H('th', rid, H('private', k) if hashed else b'') for k in k13]
    def sealed(b):
        tag = bytes(x ^ y for x, y in zip(H('view', k23, 2, 3, th[b], n=48), H('view', k13[b], 1, 3, th[b], n=48)))
        pad = -val(P, 'pad', k13[b], rid) - val(P, 'pad', k23, rid)
        body = bytes(48) + ((share3(k13[b]) ** 2 + pad) % P).to_bytes(8, 'little')  # the weight of point 3 is 1
        return bytes(x ^ y for x, y in zip(body, H('seal', th[b], 3, tag, n=56)))
    sent2 = H('view', k23, 2, 3, th[0], n=48)  # the good party tags its own view, once
    opened = []
    for b in (0, 1):
        tag = bytes(x ^ y for x, y in zip(sent2, H('view', k13[b], 1, 3, th[b], n=48)))
        body = bytes(x ^ y for x, y in zip(sealed(b), H('seal', th[b], 3, tag, n=56)))
        if body[:48] != bytes(48): return False
        opened.append((int.from_bytes(body[48:], 'little') + val(P, 'pad', k13[b], rid)) % P)
    delta = (pt(k13[1], 1, 3) - pt(k13[0], 1, 3) + line(1, pt(k13[1], 3, 1) - pt(k13[0], 3, 1), 2, 0, 3)) % P
    a3 = (opened[1] - opened[0] - delta * delta) * pow(2 * delta, -1, P) % P
    # party 1's point on the line through the honest shares follows from what it knows
    own = (line(2, pt(k12, 1, 2), 3, pt(k13[0], 1, 3), 1) + pt(k12, 2, 1) + pt(k13[0], 3, 1)) % P
    return line(1, own, 3, a3, 0) == secret

# ---- 3. one honest dealer, f = 2, five dealers over F_7.  Dealer 1; it is followed by 2, 3, 4.  Parties 3 and 5 are corrupt.
def branches(p, cheat):
    def poly(y2, y3, y4, x):
        pts = ((2, y2), (3, y3), (4, y4)); out = 0
        for a, ya in pts:
            w = ya
            for b, _ in pts:
                if b != a: w = w * (x - b) * pow(a - b, -1, p)
            out += w
        return out % p
    real, sim = Counter(), Counter()
    # true streams x2, x4; x2b is the stream under a key whose ciphertext from party 2 was replaced
    for x2, x4, x2b, n3 in itertools.product(range(p), repeat=4):
        n3b = (poly(x2, n3, x4, 5) + 1) % p  # the second stream of party 3 is chosen after the first message
        real[(n3, poly(x2, n3, x4, 5), poly(x2, n3b, x4, 5), poly(x2b, n3b, x4, 5), poly(x2, n3b, x4, 0))] += 1
    for x2, x4, u, n3 in itertools.product(range(p), repeat=4):
        y0 = poly(x2, 0, x4, 5); y1 = (y0 + poly(0, n3, 0, 5)) % p; n3b = (y1 + 1) % p
        y2 = (y0 + poly(0, n3b, 0, 5)) % p
        y3 = (y2 + poly(0 if cheat else u, 0, 0, 5)) % p
        sim[(n3, y1, y2, y3, poly(x2, n3b, x4, 0))] += 1
    views = Counter()
    for k, v in real.items(): views[k[:4]] += v
    uniform = all(real[k + (z,)] * p == v for k, v in views.items() for z in range(p))
    return real == sim, uniform

# ---- 4. schedules.  All parties here are honest; tags of corrupt parties always pass.  A node is a tuple of replies,
# each an inner value and a list.  A fixed reply has the inner value 0 at a party that tests echoes.
def form(rounds, free, echo, stay, commit=None, store=None, blind=(), signers=(), idle=99):
    return dict(rounds=rounds, free=free, echo=echo, stay=stay, commit=commit, store=store, blind=blind, signers=signers, idle=idle)
ALL, NEW = (0, 1, 2), (1, 2)
FORMS = {
    'batch': form(7, {1, 2, 3, 4}, {3: ALL, 5: ALL, 6: ALL, 7: ALL}, (7, 7, 7), commit=6, signers=ALL),
    'packed': form(7, {1, 2, 3, 4}, {3: ALL, 5: ALL, 6: ALL, 7: (0, 1)}, (7, 7, 6), commit=6, blind=(2,), signers=(0, 1)),
    'key generation': form(8, {1, 2, 3, 6}, {3: ALL, 4: ALL, 5: ALL, 7: ALL, 8: ALL}, (8, 8, 8), store=7),
    'resharing': form(7, {1, 2, 4}, {3: ALL, 5: (0,), 6: ALL, 7: NEW}, (6, 7, 7), store=6),
    'resharing, Helped': form(9, {1, 2, 4}, {3: ALL, 5: NEW, 6: NEW, 7: NEW, 8: NEW, 9: NEW}, (6, 9, 9), store=8, idle=5),
}
class Broken(Exception): pass
def schedule(F, hit, seed, early_feed=False):
    rng = random.Random(seed)
    inner = lambda path: tuple(x for x, _ in path)
    among = lambda r: [j for j in ALL if F['stay'][j] >= r]
    base, sent, given, failed, begun, spent, st = {j: (0,) for j in ALL}, set(), {}, set(), set(), {}, dict(ended=False, deep=0)
    def feed(i, h):
        if st['ended'] or base[i][:len(h)] == h: return
        if base[i] != h[:-1]: raise Broken('order')
        if i not in F['blind'] and any(base[j][:len(h) - 1] != h[:-1] for j in F['echo'].get(len(h), ())): raise Broken('tags')
        base[i] = h
    def send(p):
        sent.add((p['i'], p['path'])); r = len(p['path']) + 1
        for j in among(r) if r >= 3 else ():
            if all((k, p['path']) in sent for k in among(r)) and (j in NEW or r < F['idle']):  # from round idle on, party 0 only tags
                feed(j, inner(p['path']))
    procs = [dict(i=j, path=(), live=True, ready=False, used=frozenset()) for j in ALL]
    for _ in range(400):
        live = [p for p in procs if p['live']]
        if not live: break
        p = rng.choice(live); i, path = p['i'], p['path']; r = len(path) + 1; u = rng.random()
        if u < 0.12:
            if i in hit and len(procs) < 40: procs.append(dict(p))
        elif p['ready']:
            phase = (path, rng.randrange(2), rng.randrange(2))
            if phase[1] in p['used']: continue
            p['used'] |= {phase[1]}; begun.add((i, phase))
            if all((j, phase) in begun for j in F['signers']):
                if spent.setdefault(phase[1], phase) != phase: raise Broken('attempt')
                if any(base[j] != inner(path) for j in F['signers']): raise Broken('ready')
        elif u < 0.15 and F['commit'] and 2 <= r < F['commit']:
            p['live'] = False; failed.add(i)
            if len(failed) == 3 and not st['ended']:
                if any(len(base[j]) + 1 >= F['commit'] for j in ALL): raise Broken('end')
                st['ended'] = True
        else:
            if r >= 3 and not all((j, path) in sent for j in among(r)):
                if u > 0.97: p['live'] = False  # a false sum
                continue
            old = given.setdefault(path, [])
            reply = rng.choice(old) if old and rng.random() < 0.8 else (rng.randrange(2) if r > 1 else 0, rng.randrange(2))
            if r not in F['free'] and i not in F['blind'] and reply[0]: reply = (0, reply[1])
            old.append(reply); p['path'] = path + (reply,); h = inner(p['path']); st['deep'] = max(st['deep'], r)
            if r == F['commit'] and st['ended']: raise Broken('pass after a disclosure')
            if early_feed and r + 1 == F['commit']: feed(i, h)
            if r == F['store'] or (r == F['rounds'] and F['commit']):
                for j in among(F['rounds']): feed(j, h)
            if r == F['rounds']:
                feed(i, h); p['ready'] = p['live'] = bool(F['commit'])
            else:
                send(p); p['live'] = F['stay'][i] > r + 1 or r + 1 == F['rounds']
    return st['deep'] == F['rounds']
def schedules(F, hit, n=2000, **k):
    done = broken = 0
    for s in range(n):
        try: done += schedule(F, hit, s, **k)
        except Broken: broken += 1
    return f'{broken} broken, {done} reached the last reply, of {n}'

if __name__ == '__main__':
    print('1. s1 recovered, share read again from the disk:', sum(disk(s, False) for s in range(3)), 'of 3')
    print('   control, share kept from Admit:              ', sum(disk(s, True) for s in range(3)), 'of 3')
    print('2. source recovered, first list outside th:     ', sum(first_list(s, False) for s in range(200)), 'of 200')
    print('   control, first list inside th:               ', sum(first_list(s, True) for s in range(200)), 'of 200')
    print('3. simulated branches equal real ones, secret uniform given the view:', branches(7, False))
    print('   control, no fresh term for a replaced ciphertext:                 ', branches(7, True))
    for name, F in FORMS.items():
        print(f'4. {name}: party 0 good:', schedules(F, NEW), '| control, all copied:', schedules(F, ALL))
    print('   resharing, new party 1 good:', schedules(FORMS['resharing'], (0, 2)), '| Helped:', schedules(FORMS['resharing, Helped'], (0, 2)))
    print('   control, packed, only the helper good:', schedules(FORMS['packed'], (0, 1)))
    print('   control, Helped, old parties leave after round 4:', schedules(dict(FORMS['resharing, Helped'], stay=(4, 9, 9)), NEW))
    print('   control, a base run commits at the first pass:', schedules(FORMS['batch'], NEW, early_feed=True))
