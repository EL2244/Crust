"""callertest.py BUILD WORK: the calling programs under damaged stored shares, changed descriptions, refused approvals, kills, junk frames and retiring."""
import sys, os, subprocess as S, struct, glob, time, signal, hashlib, hashlib
must = lambda line: S.run('set -e; ' + line, shell=True, check=True)
B, W = os.path.abspath(sys.argv[1]), sys.argv[2]; os.makedirs(W); os.chdir(W); os.environ['MOULIN_UNLOCKED'] = '1'; res = []
run = lambda *a, **k: S.run(a, stdout=S.PIPE, stderr=S.STDOUT, text=True, **k)
last = ['']
def say(n, ok): res.append(ok); print('ok  ' if ok else 'FAIL', n, '' if ok else last[0], flush=True); ok or 'FIRST' not in os.environ or sys.exit(1)      # FIRST: the first failure ends the run
text = lambda d, o='test': f'owner {o}\nuse test\nfamily 1\nnumber {d}\n'
def place(d, T, f, N):
    open(f'{d}.text', 'w').write(text(d))
    for i in range(N): os.makedirs(f'm{d}-{i}'); must(f'cp {d}.text m{d}-{i}'); run(B + '/moulin', 'make', f'm{d}-{i}', str(d), str(i))
    open(f'{d}.committee', 'wb').write(S.run([B + '/moulin', 'committee', str(d), str(T), str(f)] + [f'm{d}-{i}/{d}.ek' for i in range(N)], capture_output=True).stdout)
def give(): [must(f'cp *.committee *.text {d}') for d in glob.glob('m*-*')]
L = lambda d, r, ok='cat >> approvals', pre='': [f"{i}={pre}exec {B}/moulin serve m{d}-{i} - '{ok}'" for i in r]
def sign(k, l): o = run(B + '/coord', 'sign', k, 'msg', 'sig', '32', '2', '3', '1', *l); last[0] = o.stdout; return o.returncode == 0
signs = lambda k, l: any(sign(k, l) for _ in range(5))      # all attempts of a batch may be rejected
place(1, 3, 1, 5); give(); open('msg', 'w').write('m')
os.makedirs('bare'); say('make needs a naming', run(B + '/moulin', 'make', 'bare', '1', '0').returncode != 0)
say('a second make is refused', run(B + '/moulin', 'make', 'm1-0', '1', '0').returncode != 0)
say('show prints one line at all parties', len({run(B + '/moulin', 'show', f'm1-{i}', '1').stdout for i in range(5)}) == 1)
say('no key without approval', run(B + '/coord', 'keygen', '1.committee', 'key', *L(1, range(5), 'false')).returncode != 0 and not glob.glob('m1-*/*.key'))
[open(f'm1-{i}/hashes', 'w').write('ab\n') for i in range(5)]; say('a list of hashes of messages approves no key run', run(B + '/coord', 'keygen', '1.committee', 'key', *L(1, range(5), 'cat > /dev/null; grep -qF "$MOULIN_HASH" hashes')).returncode != 0 and not glob.glob('m1-*/*.key'))
ids = [open(f'm1-{i}/1.id', 'rb').read() for i in range(5)]; [open(f'm1-{i}/1.id', 'wb').write((y := x[:-74] + b'65 chained') + hashlib.sha3_512(y).digest()) for i, x in enumerate(ids)]; say('an identity of another parameter set starts nothing', run(B + '/coord', 'keygen', '1.committee', 'key', *L(1, range(5))).returncode != 0 and not glob.glob('m1-*/*.key')); [open(f'm1-{i}/1.id', 'wb').write(x) for i, x in enumerate(ids)]
say('key generation', run(B + '/coord', 'keygen', '1.committee', 'key', *L(1, range(5))).returncode == 0)
say('the line of a key run names the parameter set', open('m1-0/approvals').read().split('\n')[-2].endswith(' 44 chained'))
say('reports are equal', len({open(f, 'rb').read() for f in glob.glob('m1-*/*.report')}) == 1); say('signing', signs('key', L(1, range(5))))
say('no signature without approval', not sign('key', L(1, [0], 'false') + L(1, [1, 2, 3, 4])))
say('an empty APPROVE is refused', not sign('key', L(1, [0], '') + L(1, [1, 2, 3, 4])))
say('error output on the link is refused', not sign('key', L(1, [0], pre='exec 2>&1; ') + L(1, [1, 2, 3, 4])))
open('msg', 'wb').write(b'm\nx\0'); open('want', 'wb').write(b'm\n\0x'); say('an approval that reads a prefix is refused', not sign('key', L(1, range(5), 'read x')))
say('cmp refuses moved zero bytes', not sign('key', L(1, range(5), 'cmp -s - ../want'))); say('cmp passes the same bytes', signs('key', L(1, range(5), 'cmp -s - ../msg')))
open('msg', 'wb').write(bytes(300000)); say('a long message that is refused early keeps no one waiting', not sign('key', L(1, range(5), 'false'))); open('msg', 'w').write('m')
th = hashlib.sha3_512(text(1).encode()).hexdigest(); asks = lambda h: L(1, range(5), f'cat > /dev/null; [ $MOULIN_TEXT = {h} ]')
say('an approval is asked under the naming of the secret', signs('key', asks(th)) and not sign('key', asks(hashlib.sha3_512(text(1, 'other').encode()).hexdigest())))
open('m1-0/1.text', 'w').write(text(1, 'other')); say('a changed naming stops show and approval', run(B + '/moulin', 'show', 'm1-0', '1').returncode != 0 and not sign('key', L(1, range(5)))); open('m1-0/1.text', 'w').write(text(1))
m0 = open('msg', 'rb').read(); nx = run(B + '/moulin', 'report', 'm1-0', '1').stdout.split()[9]; open('msg', 'w').write(f'test of sharing 1 {nx}\n'); bare = sign('key', L(1, range(5))); open('msg', 'w').write(f'test of sharing 1 {nx} {th}\n')
say('the test line holds the hash of the naming', not bare and signs('key', L(1, range(5)))); open('msg', 'wb').write(m0)
say('hash gives the pk of the reports', run(B + '/moulin', 'hash', 'key').stdout.split()[-1] == run(B + '/moulin', 'report', 'm1-0', '1').stdout.split()[11])
name = open('key', 'rb').read()[:64].hex(); f = f'm1-0/1.{name}.key'; good = open(f, 'rb').read()
for what, x in (('a zero page in the share', good[:8192] + bytes(4096) + good[12288:]), ('a changed head', good[:4457] + b'\2' + good[4458:]), ('a short file', good[:-1])):
    open(f, 'wb').write(x); say(what + ' is refused', not sign('key', L(1, range(5))))
open(f, 'wb').write(good); r = open('1.committee', 'rb').read()
for what, o, x in (('a blank key', 0, bytes(1152)), ('a block of zeros', 1104, bytes(48)), ('a value of 3329', 300, b'\1\15\0'), ('a value of 4095', 300, b'\0\360\377'), ('control, zeros across two blocks', 24, bytes(48))):
    must('rm -rf blank; mkdir blank; cp m1-0/1.text blank'); y = r[-1184:][:o] + x + r[-1184:][o + len(x):]; open('blank/1.committee', 'wb').write(r[:-1184] + y); open('blank/y.ek', 'wb').write(y)
    got = [run(B + '/moulin', 'show', 'blank', '1').returncode == 0, run(B + '/moulin', 'committee', '1', '3', '1', 'm1-0/1.ek', 'm1-1/1.ek', 'blank/y.ek', errors='replace').returncode == 0]
    say('show and committee with ' + what, got == [what[:7] == 'control'] * 2)
    got = ['no committee' not in run(B + '/coord', 'keygen', 'blank/1.committee', 'no', '0=true').stdout, 'no key or committee' not in run(B + '/coord', 'reshare', 'key', 'blank/1.committee', 'no', '3', '0=true').stdout]
    say('keygen and reshare of the coordinator with ' + what, got == [what[:7] == 'control'] * 2)
for what, x in (('swapped keys', r[:11] + r[11 + 1184:11 + 2368] + r[11:11 + 1184] + r[11 + 2368:]), ('another key at an index', r[:-1184] + r[11:11 + 1183] + b'x'), ('a repeated key', r[:-1184] + r[11:11 + 1184])):
    open('m1-0/1.committee', 'wb').write(x); n = len(glob.glob('m1-*/*.key'))
    say('a committee with ' + what + ' is refused', run(B + '/moulin', 'show', 'm1-0', '1').returncode != 0 and run(B + '/coord', 'keygen', '1.committee', 'k2', *L(1, range(5))).returncode != 0 and len(glob.glob('m1-*/*.key')) == n)
give(); p = S.Popen([B + '/moulin', 'serve', 'm1-0', '-', 'cat > /dev/null'], stdin=S.PIPE, stdout=S.PIPE); ok = True
for e in list(range(13)) * 3:
    x = os.urandom([0, 70, 300][len(res) % 3] + e); p.stdin.write(struct.pack('<BBQQII', e, 0, 1, 2, len(x), 0) + x); p.stdin.flush(); ok &= p.stdout.read(4) == bytes(4) or e == 1 and bool(p.stdout.read(64 + 2176))
p.stdin.close(); say('junk frames get empty answers', p.wait() == 0 and ok)
p = S.Popen([B + '/moulin', 'serve', 'm1-0', '-', 'cat > ../line; echo $MOULIN_HASH > ../hash; mkdir once'], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL); y = [open('m1-0/period', 'rb').read()]
for _ in range(2): p.stdin.write(struct.pack('<BBQQII', 1, 0, 1, 0, 0, 0)); p.stdin.flush(); p.stdout.read(struct.unpack('<I', p.stdout.read(4))[0]); y.append(open('m1-0/period', 'rb').read())
p.stdin.close(); p.wait(); os.rmdir('m1-0/once'); say('a yes serves one start', y[0] != y[1] == y[2]); say('MOULIN_HASH is that of the line', open('hash').read().strip() == hashlib.sha3_512(open('line', 'rb').read()).hexdigest())
open('m1-0/1.retired', 'w'); S.run([B + '/moulin', 'serve', 'm1-0', '-', 'cat > /dev/null'], input=struct.pack('<BBQQII', 1, 0, 1, 0, 0, 0), capture_output=True); os.remove('m1-0/1.retired'); say('a party that retires starts nothing', y[2] == open('m1-0/period', 'rb').read())
os.environ['MOULIN_LIFE'] = '1'; p = S.Popen([B + '/moulin', 'serve', 'm1-0', '-', 'true'], stdin=S.PIPE, stdout=S.PIPE); x = good[:64] + bytes([32, 2, 3, 5, 0, 1, 2, 3, 4])
p.stdin.write(struct.pack('<BBQQII', 2, 0, 1, 1, len(x), 0) + x); p.stdin.flush(); p.stdout.read(68); t = time.time(); say('a silent link ends after the lifetime', p.wait() == 2 and time.time() - t < 5)
p = S.Popen([B + '/moulin', 'serve', 'm1-0', '-', 'true'], stdin=S.PIPE, stdout=S.PIPE); p.stdin.write(struct.pack('<BBQQII', 2, 0, 1, 1, len(x), 0) + x + struct.pack('<BBQQII', 5, 0, 1, 1, 1, 0)); p.stdin.flush()
t = time.time(); say('a frame without its body ends after the lifetime', p.wait() == 2 and time.time() - t < 5); del os.environ['MOULIN_LIFE']
open('jump.c', 'w').write('#define _GNU_SOURCE\n#include <time.h>\n#include <unistd.h>\n#include <sys/syscall.h>\nint clock_gettime(clockid_t c, struct timespec *t) { int r = syscall(SYS_clock_gettime, c, t); if (c == CLOCK_BOOTTIME) t->tv_sec += access("slept", F_OK) ? -50 : 50; return r; }\n')
must('gcc -shared -fPIC jump.c -o jump.so'); p = S.Popen([B + '/moulin', 'serve', 'm1-0', '-', 'cat > /dev/null; touch slept'], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL, env=dict(os.environ, LD_PRELOAD=os.path.abspath('jump.so')))
p.stdin.write(struct.pack('<BBQQII', 1, 0, 1, 0, 0, 0)); p.stdin.close(); say('a suspend during an approval ends the link', p.stdout.read() == b'' and p.wait() == 2); os.remove('m1-0/slept')
p = S.Popen([B + '/moulin', 'serve', 'm1-0', '-', 'true'], stdin=S.PIPE, stdout=S.PIPE); p.stdin.write(struct.pack('<BBQQII', 2, 0, 1, 1, len(x), 0) + x); p.stdin.flush(); p.stdout.read(68)
try: say('the timer runs on the boot clock', 'ClockID: 7' in open(f'/proc/{p.pid}/timers').read())
except OSError: print('not run: the clock of the timer, as /proc/PID/timers cannot be read', flush=True)
p.stdin.close(); p.wait()
per = [struct.unpack('<Q', open('m1-0/period', 'rb').read()[:8])[0]]; sign('key', L(1, range(5))); per.append(struct.unpack('<Q', open('m1-0/period', 'rb').read()[:8])[0]); say('the period rises', per[1] > per[0])
open('back.c', 'w').write('#define _GNU_SOURCE\n#include <time.h>\n#include <stdlib.h>\n#include <unistd.h>\n#include <sys/syscall.h>\nint clock_gettime(clockid_t c, struct timespec *t) { int r = syscall(SYS_clock_gettime, c, t); if (c == CLOCK_REALTIME && !access("shift", F_OK)) t->tv_sec += atoi(getenv("SHIFT")); else if (getenv("BOOT") && !access("shift", F_OK)) t->tv_sec += atoi(getenv("BOOT")); return r; }\n')
must('gcc -shared -fPIC back.c -o back.so'); pre = lambda d: f'LD_PRELOAD={os.path.abspath("back.so")} SHIFT={d} '
open('m1-0/shift', 'w'); say('a clock that ran back starts nothing', not sign('key', L(1, [0], pre='export ' + pre(-100) + '; ') + L(1, [1, 2, 3, 4]))); os.remove('m1-0/shift')
for d, what in (('100000 BOOT=99950 MOULIN_LIFE=100000', 'a batch expires on the wall clock'), (-900, 'a batch ends if the wall clock runs back')):
    say(what, not sign('key', L(1, [0], 'cat > /dev/null; touch shift', 'export ' + pre(d) + '; ') + L(1, [1, 2, 3, 4]))); os.remove('m1-0/shift')
sign('key', [x.replace('exec ', 'tee q | ') + ' | tee a' for x in L(1, [0], 'cat > /dev/null; touch shift', 'export ' + pre(-900) + '; ')] + L(1, [1, 2, 3, 4])); os.remove('m1-0/shift'); q, a, y = open('q', 'rb').read(), open('a', 'rb').read(), []
while len(q) > 25 and len(a) > 3: n = struct.unpack('<I', a[:4])[0]; y += [n] * (q[0] == 7); a = a[4 + n:]; q = q[26 + sum(struct.unpack('<II', q[18:26])):]
say('a batch that ends during the approval does not begin', y[:1] == [0])
say('an approval is told signers and key', signs('key', L(1, range(5), 'cat > /dev/null; [ $MOULIN_SIGNERS$MOULIN_KEY = 0,1,2%s ]' % run(B + '/moulin', 'hash', 'key').stdout.split()[-1])))
for what, y, z in (('swapped keys', r[:11] + r[11 + 1184:11 + 2368] + r[11:11 + 1184] + r[11 + 2368:], text(1)), ('another naming', r, text(1, 'other'))):
    must('rm -rf free; cp -r m1-0 free; rm free/1.bound'); open('free/1.committee', 'wb').write(y); open('free/1.text', 'w').write(z)
    say('a number is not bound to ' + what, run(B + '/moulin', 'show', 'free', '1').returncode != 0 and (y != r or run(B + '/moulin', 'report', 'free', '1').returncode != 0) and not os.path.exists('free/1.bound'))
def after(mark, e, **env):      # a batch starts, the file mark appears and a frame follows: pages that the link has given back
    p = S.Popen([B + '/moulin', 'serve', 'm1-0', '-', 'cat > /dev/null; touch asked'], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL, env=dict(os.environ, **env)); vm = []; y = good[:64] + bytes([32, 2, 3, 5, 0, 1, 2, 3, 4])
    for k, a, m in ((2, y, b''), (e, b'x' * 40, b'm')):
        p.stdin.write(struct.pack('<BBQQII', k, 0, 1, 1, len(a), len(m)) + a + m); p.stdin.flush(); p.stdout.read(struct.unpack('<I', p.stdout.read(4))[0]); vm.append(int(open(f'/proc/{p.pid}/statm').read().split()[0])); open('m1-0/' + mark, 'w')
    p.stdin.close(); p.wait(); os.remove('m1-0/' + mark); return vm[0] - vm[1]
say('a batch that is not ready asks for no approval', after('other', 7) < 1000 and not os.path.exists('m1-0/asked'))
say('a store ends at the next frame after a suspend, and once the party retires', after('slept', 0, LD_PRELOAD=os.path.abspath('jump.so')) > 1000 < after('1.retired', 0))
say('an outside clock that cannot be read starts nothing', not sign('key', L(1, [0], pre='export MOULIN_CLOCK=/dev/null; ') + L(1, [1, 2, 3, 4])))
x0 = open('m1-0/period', 'rb').read(); open('m1-0/period', 'wb').write(x0[:-1]); say('a damaged file period starts nothing', not sign('key', L(1, range(5)))); open('m1-0/period', 'wb').write(x0)
open('other.committee', 'wb').write(r[:11] + r[11 + 1184:11 + 2368] + r[11:11 + 1184] + r[11 + 2368:]); n = len(glob.glob('m1-*/*.key'))
say('a coordinator on another committee gets no key', run(B + '/coord', 'keygen', 'other.committee', 'k4', *L(1, range(5))).returncode != 0 and len(glob.glob('m1-*/*.key')) == n)
p = S.Popen([B + '/moulin', 'serve', 'm1-0', '-', 'true'], stdin=S.PIPE, stdout=S.PIPE); x = good[:64] + bytes([32, 2, 3, 128] + list(range(128)))
p.stdin.write(struct.pack('<BBQQII', 2, 0, 1, 1, len(x), 0) + x); p.stdin.flush(); p.stdout.read(4); vm = int(open(f'/proc/{p.pid}/statm').read().split()[0]) if os.access(f'/proc/{p.pid}/statm', os.R_OK) else 0
p.stdin.close(); p.wait(); say('a set larger than the committee takes no memory', vm < 10000)
place(2, 3, 1, 6); give(); [open(f'm1-{i}/2.text', 'w').write(text(2, 'other')) for i in range(5)]
say('no resharing toward a naming of another owner', run(B + '/coord', 'reshare', 'key', '2.committee', 'no', '5', *L(1, range(5)), *L(2, range(6))).returncode != 0 and not glob.glob('m2-*/*.key') and not glob.glob('m1-*/2.bound'))
give(); say('resharing', run(B + '/coord', 'reshare', 'key', '2.committee', 'key2', '5', *L(1, range(5)), *L(2, range(6))).returncode == 0)
say('the line of join shows both committees and pk', any(l.startswith('join') and len(set(l.split()[4:7])) == 3 for l in open('m2-0/approvals')))
share = good[4460:4524]; open(f + '.77.tmp', 'wb').write(good); open('m1-2/period.5.tmp', 'w'); say('report lists a leftover', '.77.tmp' in run(B + '/moulin', 'report', 'm1-0', '1').stdout); open(f'm1-1/1.{name}.key.78.tmp', 'wb').write(good); sign('key', L(1, range(5)))
say('a start removes leftovers', not glob.glob('m1-*/*.tmp')); open(f + '.79.tmp', 'wb').write(good); rp = run(B + '/moulin', 'report', 'm2-0', '2').stdout.split()
place(7, 3, 1, 3); must('cp 7.committee 7.text m1-0; cp 7.committee m7-0'); run(B + '/moulin', 'show', 'm1-0', '7')
say('retire toward another committee is refused', run(B + '/moulin', 'retire', 'm1-0', '1', '7', rp[9], rp[13]).returncode != 0 and os.path.exists(f))
say('retire on a false hash is refused', run(B + '/moulin', 'retire', 'm1-0', '1', '2', rp[9], 'a' * 128).returncode != 0 and os.path.exists(f))
os.rename('m1-1', 'm[1]*'); os.remove(glob.glob('m1-2/*.report')[0]); say('an unreported key is listed and tested', 'unreported' in run(B + '/moulin', 'report', 'm1-2', '1').stdout and run(B + '/moulin', 'retire', 'm1-2', '1', '2', rp[9], 'a' * 128).returncode != 0)
open('m1-0/1.retired', 'w').write('2'); open(f, 'wb').write(bytes(len(good))); say('a retire that was cut ends its work', run(B + '/moulin', 'retire', 'm1-0', '1', '2', rp[9], rp[13]).returncode == 0 and not glob.glob('m1-0/*.key') and not glob.glob('m1-0/*.id'))
[run(B + '/moulin', 'retire', x, '1', '2', rp[9], rp[13]) for x in ('m1-0', 'm[1]*', 'm1-2', 'm1-3', 'm1-4')]; os.rename('m[1]*', 'm1-1'); say('retired parties hold no key', not glob.glob('m1-*/*.key') and not glob.glob('m1-*/*.id'))
say('after retire no file holds the share', not any(share in open(x, 'rb').read() for x in glob.glob('m1-*/*'))); say('the new committee signs', signs('key2', L(2, range(6))))
os.environ['COORD_TRIES'] = '2'; o = run(B + '/coord', 'sign', 'key2', 'msg', 'sig', '32', '2', '3', '1', *L(2, [0], pre='export MOULIN_LIFE=0; '), *L(2, [1, 2, 3, 4, 5])); del os.environ['COORD_TRIES']; last[0] = o.stdout
say('a silent party is left out of the next set', 'silent 0' in o.stdout and 'signatures' in o.stdout)
os.environ['OMP_NUM_THREADS'] = '4'; say('the coordinator on four threads', signs('key2', L(2, range(6)))); os.environ['OMP_NUM_THREADS'] = '1'
say('a missing MOULIN_CLOCK is named', 'MOULIN_CLOCK is not set' in last[0])
if b'prog_j_free' in open(B + '/moulin', 'rb').read(): say('freed attempts serve again', any(run(B + '/coord', 'sign', 'key2', 'msg', 'sig', '32', '2', '3', '14', *L(2, range(5))).returncode == 0 for _ in range(2)))
p = S.Popen([B + '/moulin', 'serve', 'm2-0', '-', 'true'], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL, env=dict(os.environ, MOULIN_IDLE='1')); t = time.time(); say('an idle link ends', p.wait() == 2 and time.time() - t < 9); p.stdin.close()
place(9, 3, 1, 4); must('for d in m9-*; do cp 9.committee $d; done'); say('a committee with N < 2f + 3 gets no key', run(B + '/coord', 'keygen', '9.committee', 'k9', *L(9, [0, 1, 2, 3])).returncode != 0 and not glob.glob('m9-*/*.key'))
open('m2-0/2.00.key', 'wb').write(b'x' * 20000); say('a party with a shorter key file starts nothing', not sign('key2', L(2, range(5))))
open('m2-0/2.00.key', 'wb').write(b'x' * 31980); say('a party with a longer key of another parameter set starts nothing', not sign('key2', L(2, range(5)))); os.rename('m2-0/2.00.key', 'm2-0/2.00.tmp'); os.link('m2-0/2.00.tmp', 'long')
say('a long leftover is overwritten to its end', signs('key2', L(2, range(6))) and not any(open('long', 'rb').read()))
place(8, 3, 1, 5); r8 = open('8.committee', 'rb').read(); [open(f'm8-{i}/8.committee', 'wb').write(r8 if i < 4 else r8[:8] + b'\5' + r8[9:]) for i in range(5)]
say('parties on different committees get no key', run(B + '/coord', 'keygen', '8.committee', 'k8', *L(8, range(5))).returncode != 0 and not glob.glob('m8-*/*.key'))
hit = 0
for t in (0.05, 0.1, 0.2, 0.4):      # a party is killed during a batch
    open('pids', 'w'); q = S.Popen([B + '/coord', 'sign', 'key2', 'msg', 'sig', '32', '2', '3', '1'] + L(2, range(6), pre='echo $$ >> pids; '), stdout=S.DEVNULL, stderr=S.DEVNULL)
    while len(open('pids').read().split()) < 6: time.sleep(.01)
    time.sleep(t); hit += run('kill', '-9', open('pids').read().split()[-1]).returncode == 0; q.wait()
say('control: the kills reach parties', hit == 4)
say('after kills the committee still signs', signs('key2', L(2, range(6))))
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
