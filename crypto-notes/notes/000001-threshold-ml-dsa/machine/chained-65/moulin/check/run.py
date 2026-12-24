"""run.py OUT: builds the printed C and the coordinator; key generation, batches, signatures and a resharing; a stock verifier
judges."""
import os, resource, subprocess, sys
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'); out = sys.argv[1]
if len(sys.argv) == 2:
    for src, lib in (('tests/lib.c', 'lib.so'), ('caller/coord.c', 'coord.so')):
        subprocess.run(['gcc', '-O2', '-w', '-fPIC', '-shared', '-I' + H + '/gen/c', H + '/' + src, '-o', out + '/' + lib], check=True)
    resource.setrlimit(resource.RLIMIT_STACK, (1 << 28, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    os.execv(sys.executable, [sys.executable, '-I', '-B', os.path.abspath(__file__), out, 'built'])
sys.path.insert(0, H + '/tests')
from world import World, CBack, Coord, verify
total = 0
def signs(W, d, fp, K, S, kap, w, what):
    B = W.batch(d, fp, K, S, kap, w)
    if not isinstance(B, dict): sys.exit('the batch fails: ' + what)
    good = tries = 0
    while B['left'] and B['ph']:
        M = b'\0\0message %d' % tries; s = W.sign(B, M); tries += 1
        if s is None: sys.exit('a phase fails: ' + what)
        for x in s:
            if not verify(B['pk'], M, x) or verify(B['pk'], M + b'!', x): sys.exit('wrong verdict of the verifier: ' + what)
            good += 1
    print(what, 'signatures', good, 'of', tries, flush=True)
    return good
for T, f, N, kap, T2, f2, N2 in ((3, 1, 5, 2, 5, 2, 7), (5, 2, 9, 3, 3, 1, 5)):
    W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'check %d' % N)
    W.committee(1, T, f, N); fp = W.keygen(1)
    if not isinstance(fp, bytes) or any(bytes(p.store[0][:1953]) != b'\5' + fp[64:2016] for p in W.procs): sys.exit('no report of the key')
    n = signs(W, 1, fp, 32, list(range(N)), kap, T, '%d of %d' % (T, N))
    W.committee(2, T2, f2, N2); fp2 = W.reshare(1, 2, fp, list(range(N - T, N)))
    if not isinstance(fp2, bytes) or fp2[64:6624] != fp[64:6624]: sys.exit('the resharing fails')
    n += signs(W, 2, fp2, 32, list(range(N2)), 2, T2, 'then %d of %d' % (T2, N2))
    if n < 5: sys.exit('too few signatures')
    total += n
print('%d messages under 2 keys, with a resharing each: accepted by the stock verifier, signed' % total)
