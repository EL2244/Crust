"""run.py OUT: builds the printed C and the coordinator; key generation, batches, signatures with silent and false holders, disputes and a
resharing; a stock verifier judges."""
import os, resource, subprocess, sys
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'); out = sys.argv[1]
if len(sys.argv) == 2:
    for gen, src, lib, how in (('gen/c', 'tests/lib.c', 'lib.so', ['-shared']), ('gen-phase', 'caller/core.c', 'core.o', ['-c']), ('gen-batch', 'caller/batchcoord.c', 'batchcoord.o', ['-c']),
            ('gen/c', 'caller/coord.c', 'coord.so', ['-shared', out + '/core.o', out + '/batchcoord.o', H + '/tests/count.c', '-Wl,--wrap=core,--wrap=batchcoord'])):
        subprocess.run(['gcc', '-O2', '-w', '-fPIC', *how, '-I' + H + '/' + gen, H + '/' + src, '-o', out + '/' + lib], check=True)
    resource.setrlimit(resource.RLIMIT_STACK, (1 << 28, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    os.execv(sys.executable, [sys.executable, '-I', '-B', os.path.abspath(__file__), out, 'built'])
sys.path.insert(0, H + '/tests')
from world import World, CBack, Coord, DisputeCoord, verify, pairkey
def flip(b, o): return b[:o] + bytes([b[o] ^ 1]) + b[o + 1:]
def signs(W, d, fp, S, kap, w, A, what):
    """Phases without a fault; then one holder is false in a view tag, an entry or a term, is silent, or makes false claims."""
    B = W.batch(d, fp, S, kap, w)
    if not isinstance(B, dict): sys.exit('the batch fails: ' + what)
    K = DisputeCoord(W.r.l, fp, lambda m, x: W.hear((d, m), x)); good = []
    if K.rows().open or not all(K.keeps(j) for j in range(K.N)): sys.exit('no table: ' + what)
    for n, (wave, how, x) in enumerate([(0, 0, 0)] * 2 + [(1, 0, w - 1), (2, 0, w - 1), (3, 9, 1), (1, None, w - 1), (3, None, w - 1), (2, b'', w - 1)]):
        def tamper(v, calls, ans):
            if ans is None and how in (None, b'') and v >= wave: calls[x] = None
            if ans and v == wave: ans[x] = how if how in (None, b'') else flip(ans[x], how)
            if ans and v == wave and how == 9: ans[2 * W.com[d][1] + 2:] = [None] * (w - 2 * W.com[d][1] - 2)
        def lie(m, inp, y):
            if how != b'' or (m, inp[65]) != (x, 1): return y
            return b''.join(K.note(pairkey(W.files[d, x][0][1], l), K.hash(71, inp[66:]), x, l, x) for l in range(K.N) if l != x)
        fresh, back = [c for c in B['left'] if c < 32], [c for c in B['left'] if c > 31 and n == 1]; B['left'] = back or fresh      # case 1 is on reclaimed nonces
        M = b'\0\0message %d' % n; s = W.sign(B, M, U=B['W'], A=A, tamper=tamper); F = W.found.show(); pair = W.chal != 7
        claims = {2: [(0, x, 0)], 4: [(0, x, 3)], 7: [(x, j, 1) for j in range(x)]}.get(n, []) * pair
        if n == 4 and W.chal > 3 and not F['claims']: claims = []
        if s is None or F['open'] or F['cheat'] != [x] * (n == 3 and pair) or F['claims'] != claims or (n == 5 and W.pos < 2 and x not in F['silent']):
            sys.exit('a phase fails: %s, %d, %r' % (what, n, F))
        if any(not verify(B['pk'], M, y) or verify(B['pk'], M + b'!', y) for y in s): sys.exit('wrong verdict of the verifier: ' + what)
        G = K.judge(W.found, lie=lie).show(); good.append(len(s)); seen.update([c[2] for c in claims] + ['back'] * bool(back and s) + ['shown'] * len(K.shown))
        if (G['open'] or G['pairs'] or G['cheat'] != [x] * (n in (3, 7) and pair) or set(G['silent']) - ({x, w - 1} if n > 1 else set())
                or any(i != x or n != 7 for i, j in K.shown) or (claims and x not in G['cheat'] + G['silent'])): sys.exit('wrong disputecall: %s, %d, %r' % (what, n, G))
        if back: B['left'] = fresh
    if sum(good[2:]) < 3: sys.exit('too few signatures: ' + what)
    print(what, 'signatures', sum(good), 'of', n + 1, flush=True)
    return sum(good)
seen = set()
total = 0
for T, f, N, b, kap, w, A, T2, f2, N2, b2 in ((3, 1, 4, 2, 1, 4, [0, 1, 2, 3], 2, 1, 5, 3), (3, 2, 9, 5, 3, 7, [0, 2, 4], 3, 1, 4, 2)):
    W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'check %d' % N)
    W.committee(1, T, f, N, b); fp = W.keygen(1)
    if not isinstance(fp, bytes) or any(bytes(p.store[0][:1953]) != b'\5' + fp[64:2016] for p in W.procs): sys.exit('no report of the key')
    n = signs(W, 1, fp, list(range(N)), kap, w, A, '%d of %d, kappa %d, %d holders' % (T, N, kap, w))
    W.committee(2, T2, f2, N2, b2); fp2 = W.reshare(1, 2, fp, list(range(N - 2 * f - 1, N)))
    if not isinstance(fp2, bytes) or fp2[64:6624] != fp[64:6624]: sys.exit('the resharing fails')
    if N == 4: n += signs(W, 2, fp2, list(range(N2)), 2, N2, [1, 3], 'then %d of %d' % (T2, N2))
    total += n
if seen != {0, 1, 3, 'back', 'shown'}: sys.exit('cases that did not occur')
print('%d messages under 2 keys, with silent and false holders, disputes and a resharing each: accepted by the stock verifier, signed' % total)
