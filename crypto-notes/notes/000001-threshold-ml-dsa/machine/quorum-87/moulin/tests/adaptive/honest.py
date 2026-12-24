"""honest.py OUT: adaptive corruptions inside honest runs on a line of three committees, then corruptions beyond f."""
from corrupt import *
W = Late(sys.argv[1], b'honest', [(1, 4), (1, 1), (2, 3), (3, 0), (3, 2)])
def when(n, p, name, first=lambda: None):
    def t(r, m, rep):
        if r == n and rep is None and p in W.watch: first(); say(name + ': replay equals stores and stored shares', *W.corrupt(p))
    return t
def signs(B, n, tamper=None): return sum(verify(B['pk'], b'\0\0m%d' % k, x) for k in range(n) for x in W.sign(B, b'\0\0m%d' % k, tamper=tamper) or [])
W.committee(1, 3, 2, 5); W.committee(2, 3, 1, 5, 3); W.committee(3, 3, 2, 5)
while not isinstance(fp := W.keygen(1, when(13, (1, 4), 'corruption in key generation, round 13')), bytes): pass
say('key generation ends with the corrupted party played from its loot', all(W.files[1, i][0][0][:8800] == fp[:8800] for i in range(5)) and all(W.last))
a = W.acts[1, 1]; x = W.sk[1, 1]; n = len(a)
say('control: another hedge, another z or one call less gives other stores', W.replay((1, 1), x[:-1] + bytes([x[-1] ^ 1]), a)[2] == 0 and W.replay((1, 1), x[:1536] + bytes(32) + x[1568:], a)[2] < n and W.replay((1, 1), x, a[:n - 9] + a[n - 8:])[2] == n - 9)
f2 = W.reshare(1, 2, fp, [0, 1, 2, 3, 4], when(4, (1, 1), 'corruption of an old party in a resharing, round 4'))
say('the resharing ends', isinstance(f2, bytes) and f2[64:2656] == fp[64:2656])
def copies(r, m, rep):
    if r == 10 and rep is None: c = W.copy(W.procs[3]); W.closed = W.call(c, 'close', b''); W.copy(W.procs[3])
B = W.batch(2, f2, [0, 1, 2, 3, 4], 2, 5, copies); c = W.copy(B['procs'][3]); other = W.call(c, 'begin', mask(range(5)) * 2 + code(0, 1024), b'\0\0side')
k = signs(B, 2)
def mid(wave, calls, ans):
    if ans and (2, 3) in W.watch and calls[3] and calls[3][0] == 'phase' and calls[3][1][1] == 1 and ans[3]: say('corruption after message 2 of a phase, with three clones: replay equals stores and stored shares', *W.corrupt((2, 3)))
n = signs(B, 4, mid); say('the batch signs before and after this corruption', k and n and W.closed and other and (2, 3) not in W.watch, '%d, %d' % (k, n))
f3 = W.reshare(2, 3, f2, [1, 2, 3], when(6, (3, 0), 'corruption of a new party in a resharing, round 6'))
B = W.batch(3, f3, [0, 1, 2, 3, 4], 1, 5, when(11, (3, 2), 'corruption in a batch, round 11'))
n = signs(B, 3); say('the third committee signs under the first key with two corrupted parties', n and B['pk'] == fp[64:2656], n)
loot = lambda l: {i: W.files[d, i][0][1] for d, i in l}; F = [(1, 4), (1, 1), (2, 3), (3, 0), (3, 2)]
say('control: no set of the five corrupted shares gives a short value', not any(key(loot(u)) for n in range(1, 6) for u in itertools.combinations(F, n)))
for d, i in ((1, 0), (2, 0), (3, 4)):
    l, files, _ = W.replay((d, i), W.sk[d, i], W.acts[d, i], lambda a: a[1] == 'batch'); s = key(loot(p for p in F if p[0] == d) | {i: files[0][1]})
    say('f + 1 corruptions in committee %d, at the end: key found, forgery accepted' % d, s and forge(fp[64:2656], s))
say('control: one coefficient off, no forgery', not forge(fp[64:2656], [s[0] + 1] + s[1:]))
c = W.rnd(128); x = W.b.proc().start('make', b'', b'', b'', c); say('the secret holds z and the hedge of make, and not d', x[1][-96:] == c[32:] and c[:8] not in x[0] + x[1])
end()
