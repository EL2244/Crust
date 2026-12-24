"""many.py BUILD WORK T F N K KAPPA W [SIGNERS]: the coordinator signs many messages on one batch (lines on its standard input); addresses and stop of serve."""
import sys, os, subprocess as S, time, signal
from cryptography.hazmat.primitives.asymmetric import mldsa
B = os.path.abspath(sys.argv[1]); os.makedirs(sys.argv[2]); os.chdir(sys.argv[2]); os.environ['MOULIN_UNLOCKED'] = '1'; T, F, N = sys.argv[3:6]; N = int(N); task = sys.argv[6:]; res = []
def say(n, ok, x=''): res.append(ok); print('ok  ' if ok else 'FAIL', n, '' if ok else x, flush=True)
for i in range(N): os.makedirs(f'm{i}'); open(f'm{i}/1.text', 'w').write('owner test\nuse test\nfamily 1\nnumber 1\n'); S.run([B + '/moulin', 'make', f'm{i}', '1', str(i)], check=True)
r = S.run([B + '/moulin', 'committee', '1', T, F] + [f'm{i}/1.ek' for i in range(N)], capture_output=True).stdout
for d in ['.'] + [f'm{i}' for i in range(N)]: open(d + '/1.committee', 'wb').write(r)
L = lambda pre='': [f"{i}=ulimit -s 8192; echo $$ > pid{i}; {pre}exec {B}/moulin serve m{i} - 'cat > seen; ! grep -q -e all -e no{i} seen' 2> /dev/null" for i in range(N)]
S.run([B + '/coord', 'keygen', '1.committee', 'key'] + L(), check=True); key = open('key', 'rb').read()
def good(m, o):
    s = open(o, 'rb').read(); c, n = {2420: (mldsa.MLDSA44PublicKey, 1312), 3309: (mldsa.MLDSA65PublicKey, 1952), 4627: (mldsa.MLDSA87PublicKey, 2592)}[len(s)]
    c.from_public_bytes(key[64:64 + n]).verify(s, open(m, 'rb').read()); return True
def start(n, pre='', **k): return S.Popen([B + '/coord', 'sign', 'key', '-', '-'] + task + [str(n)] + L(pre), stdout=S.PIPE, stderr=S.PIPE, text=True, **k)
def put(p, l): p.stdin.write(l + '\n'); p.stdin.flush(); return p.stdout.readline().strip()
for m in ['a', 'b c', 'all', 'no0', 'no1'] + [f'x{i}' for i in range(40)]: open(m, 'w').write('text ' + m)
open('empty', 'w'); open('old', 'w').write('old'); os.symlink('gone', 'link')
for x in 'unix:', 'unix:' + 'y' * 200, 'tcp:', 'tcp::1', 'tcp:localhost:', 'tcp:localhost:0', 'tcp:x; touch ran': say('a false address ' + x[:15], all(S.run(c, stderr=S.DEVNULL, timeout=20).returncode == 2 for c in ([B + '/moulin', 'serve', 'm0', x, 'true'], [B + '/coord', 'keygen', '1.committee', 'k2'] + [f'{i}={x}' for i in range(N)])) and not os.path.exists('ran'))
p = S.Popen([B + '/moulin', 'serve', 'm0', 'unix:sock', 'true'], stderr=S.DEVNULL, preexec_fn=lambda: signal.signal(15, signal.SIG_IGN))
while not (os.path.exists('sock') or os.path.exists('m0/sock')): time.sleep(.1)
p.terminate(); say('the listener dies by the signal', p.wait(20) == -15)
p = start(32, 'MOULIN_IDLE=2 ', stdin=S.PIPE)
say('a message', put(p, 'a s1') == 'signed s1' and good('a', 's1'))
for l in ('', 'a', 'a ', 'a -', 'gone s', 'empty s', 'a old', 'a s1', 'a link', 'a m0/s', 'a ..', 'm0 s', 'a ' + 'y' * 300, 'y' * 9000 + ' s', 'a\0 s', 'a s\tt'): say('bad line ' + repr(l[:9]), put(p, l).startswith('unread') and not os.path.exists('s'))
say('all refuse', put(p, 'all s') == 'unsigned s'); say('one refuses', put(p, 'no0 s') == 'unsigned s'); time.sleep(4)
say('another message after a pause', put(p, 'b c s2') == 'signed s2' and good('b c', 's2'))
say('another refuses', put(p, 'no1 s') == 'unsigned s' and not os.path.exists('s')); say('a third', put(p, 'a s3') == 'signed s3' and good('a', 's3'))
p.stdin.write('a s'); p.stdin.close(); e = p.stderr.read(); say('end of input in a line; nobody is named', p.wait() == 3 and p.stdout.read() == 'unread -\n' and not any(w in e for w in ('cheater', 'dispute', 'silent')) and open('old').read() == 'old', e)
a, b = os.pipe(); os.write(b, ''.join(f'x{i} t{i}\n' for i in range(40)).encode()); os.close(b)
p = start(32, stdin=a); o = p.stdout.read().split('\n')[:-1]; n = len(o)
say(f'a batch is used up ({n} lines)', p.wait() == 1 and n > 5 and all(x == f'signed t{i}' and good(f'x{i}', f't{i}') for i, x in enumerate(o[:-1])) and o[-1] in (f'signed t{n - 1}', f'unsigned t{n - 1}') and os.path.exists(f't{n - 1}') == (o[-1][0] == 's'), o)
say('later lines stay unread', os.read(a, 99).startswith(f'x{n} '.encode()))
for fd in '<', '>': say('a closed descriptor ' + fd, S.run(['sh', '-c', 'exec "$@" ' + fd + '&-', 'sh', B + '/coord', 'sign', 'key', '-', '-'] + task + ['1'] + L(), stdin=S.DEVNULL).returncode == 2)
p = start(32, stdin=S.PIPE); a = put(p, 'a u1'); put(p, ''); os.kill(int(open('pid0').read()), 15); time.sleep(1)
say('a lost link is told', a == 'signed u1' and put(p, 'a u2') == 'unsigned u2' and p.wait() not in (0, 3) and not os.path.exists('u2'))
print(sum(res), 'of', len(res), 'as expected'); sys.exit(not all(res))
