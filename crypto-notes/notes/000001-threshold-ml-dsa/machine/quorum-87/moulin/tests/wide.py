"""wide.py BUILD WORK: the calling programs at 17 of 25 (f = 8, b = 9) with eight false parties, whose faults differ and start in later phases or in the batch."""
import sys, os, subprocess as S, time
from cryptography.hazmat.primitives.asymmetric import mldsa
HERE = os.path.dirname(os.path.abspath(__file__)); B, W = os.path.abspath(sys.argv[1]), sys.argv[2]; os.makedirs(W); os.chdir(W); os.environ.update(MOULIN_UNLOCKED='1', COORD_WAIT='15000'); N = 25; bad = 0; sys.path.insert(0, HERE); from link import must, text
run = lambda *a: S.run(a, stdout=S.PIPE, stderr=S.STDOUT, text=True)
for i in range(N): os.makedirs(f'm{i}'); open(f'm{i}/1.text', 'w').write(text(1, '17 8 25 9')); run(B + '/moulin', 'make', f'm{i}', '1', str(i)); run(B + '/moulin', 'link', f'm{i}', '1', 'hub'); must(f'cp m{i}/1.hub.link k{i}')
must(f'{B}/moulin committee 1 17 8 9 ' + ' '.join(f'm{i}/1.ek' for i in range(N)) + ' > 1.committee; for d in m*; do cp 1.committee $d; done; echo m > msg')
L = lambda r: [f"{i}=k{i}=exec " + (f'{sys.executable} {HERE}/link.py k{i} 1 {i} "{r[i]}" ' if i in r else '') + f"{B}/moulin serve m{i} 1 hub - 'cat > /dev/null'" for i in range(N)]
assert run(B + '/coord', 'keygen', '1.committee', 'key', *L({})).returncode == 0; s = lambda k, c, x: f'{x} if e == 8 and inp[1] == {k} and n[7] >= {c} and a else a'
phase = ['flip(a, 0, 703) if e == 7 and c >= 2 else a', s(1, 3, 'flip(a, 0)'), s(2, 1, 'flip(a, *range(9, 1080, 45))'), s(2, 4, 'flip(a, *range(1400, len(a), 31))'), s(1, 5, 'a[:0]'), s(2, 6, 'None'),
         'flip(a, 1599) if e == 7 and c >= 7 else flip(a, 79) if e == 8 and inp[1] == 0 else a', 'flip(a, 72) if e == 11 and a else flip(a, *range(9, 1080, 45)) if e == 8 and inp[1] == 2 and a else a']
batch = ['flip(a, 2200) if e == 6 and c == 3 else a', 'flip(a, -1) if e == 6 and c == 1 else a', 'flip(a, 1700) if e == 6 and c == 17 else a']
for what, r in (('faults in phases', phase), ('faults in batches, then in phases', batch + phase[:5])):
    r = {3 * k + 1: x for k, x in enumerate(r)}; must('rm -f sig'); t = time.time(); o = run(B + '/coord', 'sign', 'key', 'msg', 'sig', '-', '10', *L(r)); x = open('sig', 'rb').read()
    for k in range(0, len(x), 4627): mldsa.MLDSA87PublicKey.from_public_bytes(open('key', 'rb').read()[64:2656]).verify(x[k:k + 4627], b'm\n')
    got = lambda w: sorted({int(l.split()[1]) for l in o.stdout.split('\n') if l.startswith(w + ' ')}); pairs = {tuple(map(int, l.split()[1:])) for l in o.stdout.split('\n') if l.startswith('pair ')}; ok = o.returncode == 0 and all(set(p) & set(r) for p in pairs) and set(got('named') + got('late')) <= set(r); bad += not ok
    print('ok  ' if ok else 'FAIL', what, len(x) // 4627, 'signatures, named', got('named'), 'late', got('late'), 'pairs', sorted(pairs), o.stdout.count('holders'), 'batches,', o.stdout.count('has failed'), 'failed phases, %d s' % (time.time() - t), '' if ok else o.stdout, flush=True)
sys.exit(bad)
