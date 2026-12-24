# The stateless pad schedule. Generators yield round trips; the main part tests it against true servers, grinding payers and lying servers.
import math
from collections import Counter
class S: w = 4; a = 9; lam = 30; margin = 114; bad = 32; g = dict(c=1, s=2); mu = frozenset()
def tail(F, m=0., lam=None):      # least p with P[total progeny > p] < 2^-lam: Poisson(F) roots, Poisson(m) children, m < 1
    if F <= 0: return 0
    pm = lambda k: math.exp(math.log(F) + (k - 1) * math.log(F + k * m) - F - k * m - math.lgamma(k + 1)); t = 0.
    for k in range(int(F / (1 - m) + 40 * math.sqrt(F / (1 - m)**3) + 120), -1, -1):
        t += pm(k)
        if t >= 2.**-(lam or S.lam): return k
    return 0
names = lambda links, hits: S.w * links + (S.w - 1) * hits      # q: links listed after col; hits in advice, the larger of the unit's indices
width = lambda R, R0, q: math.ceil(math.log2(max(R, R0, 1)) + max(S.a, math.log2(max(q, 1) / 2)))      # R rows received, R0 = actions of 384 blocks / 5
Pstp = lambda R, q, b: lambda g: tail(1.01 * R * 2.**-b * (q + S.w * g), 1.01 * S.w * R * 2.**-b)
def mbase(pref, pr):      # pref: the prefix read of each (prefix, file) group; pr = trials / 2^check bits
    c = Counter(Counter(pref).values()); top = max(c, default=1)
    return S.margin + math.ceil(min((S.lam * math.log(2) + sum(n * pr * math.expm1(th * f) for f, n in c.items())) / th for th in (2**(j / 4) / top for j in range(-40, 24))))
def tcol(m, mb): M = mb << max(0, math.ceil(math.log2(max(m, 1) / mb))); t = max(8, math.ceil(math.log2(M))); return t, (lambda g: tail(1.01 * M * 2.**-t))
def climb(files, opened, filed, passes):      # one link and index; files in chain order, opened(f): f ends at or above the opening; passes(i, f) -> rows
    top, out = max(filed, default=0), []
    for rep in range(1 + 9 * ('order' in S.mu)):
        for f in files:
            i = 1
            while (opened(f) or 'early' in S.mu) and i <= top + S.w:
                r = [] if i in filed else passes(i, f)
                if r: out += [(i, f, z) for z in r if (i, f, z) not in out]; top = max(top, i)
                i += 1
    return out
def nam(kind, needs, P, dummy, rdummy, ptr, row, rnd):
    """needs: all (name, row) pairs, a slot each. ptr -> 'hit', 'false', 'bad'; row -> proved row or None. Returns (rows, closed false, be, abort); learn only then."""
    todo = list(needs); rnd.shuffle(todo); g, i, done, rdone, T, nb, be, last = S.g[kind], 0, 0, 0, 0, 0, False, False; wait, got, shut = [], [], []
    while True:
        a = b = []
        if not last: gi = g << i; n = P(gi) + gi - done; done += n; a = [(1, z) for z in todo[:n]]; todo = todo[n:]; a += [(0, dummy()) for _ in range(n - len(a))]; rnd.shuffle(a)
        if i: k = len(wait) if last else ((g << i - 1) // 2 - rdone) * (g << i - 1 >= 64); rdone += k; b = [(1, z) for z in wait[:k]]; wait = wait[k:]; b += [(0, rdummy()) for _ in range(k - len(b))]; rnd.shuffle(b)
        x, y = (yield [('ptr', kind, [z for _, z in a]), ('row', kind, [z for _, z in b])]) if a or b else ([], [])
        for (real, z), s in zip(b, y): f = row(z, s); be |= f is None; nb += real and f is None; got += [(z, f)] * (real and f is not None)
        if last: return got, shut, be, False
        for (real, z), s in zip(a, x):
            o = ptr(z, s); be |= o == 'bad'
            if real: T += o == 'hit'; nb += o == 'bad'; wait += [z] * (o == 'hit'); shut += [z] * (o == 'false')
        if nb > S.bad: return [], shut, True, True
        i += 1; last = T <= gi and not todo
if __name__ == '__main__':
    import random, hashlib
    rnd = random.Random(4); H = lambda s, g: int.from_bytes(hashlib.blake2s(b'%d %r' % (s, g)).digest()[:8], 'big'); S.a = 7; nf = 6; Rf = 340; R = nf * Rf
    def world(att, t, M=30):      # true server, six files; the payer sees earlier salts
        q = names(M, 0); b = width(R, 0, q); cut = lambda p: p >> 64 - b; salt = [rnd.getrandbits(60) for _ in range(nf)]; ent = [[rnd.getrandbits(64) for _ in range(Rf)] for _ in salt]; pr = [Counter(map(cut, e)) for e in ent]
        early = lambda l, i: any(cut(H(salt[f], (l, i))) in pr[f] for f in range(nf - 1)); ls = [(rnd.getrandbits(40), -1) for _ in range(M)]; true = []
        if att == 'keys': ls[:t] = [(next(k for k in iter(lambda: rnd.getrandbits(40), 0) if sum(early(k, i) for i in range(1, 5)) > 1), nf - 1) for _ in range(t)]      # opened in the last file, key ground
        elif att == 'steer': true = [(l, 4, nf - 1) for l, _ in sorted(ls, key=lambda z: -sum(early(z[0], i) for i in range(5, 9)))[:t]]      # hop where earlier files pass
        else: true = [(ls[0][0], 1 + j * rnd.choice([att]), j * nf // t) for j in range(t)]
        for l, i, f in true: x = ent[f].pop(0); pr[f][cut(x)] -= 1; ent[f].append(H(salt[f], (l, i))); pr[f][cut(ent[f][-1])] += 1
        rows = lambda l, i, f: [x for x in ent[f] if cut(x) == cut(H(salt[f], (l, i)))] if pr[f][cut(H(salt[f], (l, i)))] > 0 else []
        need = [(l,) + z for l, o in ls for z in climb(range(nf), lambda f: f >= o, (), lambda i, f: rows(l, i, f))]
        gen = nam('s', need, Pstp(R, q, b), lambda: None, lambda: None, lambda z, s: 'hit' if z and z[3] == H(salt[z[2]], z[:2]) else 'false', lambda z, s: 1, rnd); tr = []; a = None
        try:
            while True: y = gen.send(a); tr.append((len(y[0][2]), len(y[1][2]))); a = ([0] * tr[-1][0], [0] * tr[-1][1])
        except StopIteration as e: return tuple(tr), len(e.value[0]) == len(true), len(e.value[1])
    for att, t in ((1, 1), (4, 2), (1, 3), (4, 3), (4, 40), (1, 40), (4, 300)): o = [world(att, t) for _ in range(60)]; print('hop', att, 'T', t, {x[0] for x in o}, 'complete', all(x[1] for x in o))
    for mu in ((), ('early',)): S.mu = frozenset(mu); o = [world('keys', 8) for _ in range(12)]; print('ground keys', mu, Counter(x[0] for x in o), 'false', sum(x[2] for x in o) / 12)
    for mu in ((), ('order',)): S.mu = frozenset(mu); o = [world('steer', 2, 60) for _ in range(300)]; print('steered hops', mu, 'mean false', sum(x[2] for x in o) / 300, 'budget', (240 + 8) * R / 2**width(R, 0, 240))
    S.mu = frozenset()
    for a, cl in ((13, 'false'), (30, 'bad'), (60, 'bad'), (5000, 'hit'), (500, 'false')):      # a liar's fakes beside one true row
        gen = nam('s', ['y'] + ['f'] * a, Pstp(R, 120, width(R, 0, 120)), lambda: None, lambda: None, lambda z, s: dict(y='hit', f=cl).get(z, 'false'), lambda z, s: None if z == 'f' else 1, rnd); n = 0; z = None
        try:
            while True: y = gen.send(z); z = ([0] * len(y[0][2]), [0] * len(y[1][2])); n += len(z[0]) + len(z[1])
        except StopIteration as e: print('fakes', a, cl, 'slots', n, 'true row', len(e.value[0]), 'be, abort', e.value[2:])
    print('guard 2P+32 against the 2^-128 tail', [(F, 2 * tail(F, 1/32) + 32, tail(F, 1/32, 128)) for F in (.01, .15, .6, 2, 10, 60, 300, 5000)])
    for S.a in (7, 9): b = width(2304000, 2419200, 133); print('a', S.a, 'b', b, 'rho 1/%d' % (2**b / 2304000), 'P', Pstp(2304000, 133, b)(2))
    mb = mbase(range(576000), 128 / 2**16); t, P = tcol(1125, mb); print('mb', mb, 't', t, 'P', P(1), 'C(om+f,f) bits', [(o, f, round(math.log2(math.comb(o + f, f)), 1)) for o in (5, 20, 60) for f in (9, 24)])
