"""marks.py WORK [A B]: two calling programs with different marks on one description. Without A and B (folders with moulin; A also with coord) it builds the calling program
of this code and, from a scratch copy with another mark, a second one that differs in nothing else. APPROVE compares hashes only, as they were heard from the parties."""
import sys, os, shlex, re, glob, shutil, hashlib, subprocess as S
must = lambda line: S.run('set -e; ' + line, shell=True, check=True)
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); W = os.path.abspath(sys.argv[1]); own = len(sys.argv) == 2
A, B = (W + '/A', W + '/B') if own else map(os.path.abspath, sys.argv[2:4])
os.makedirs(W); os.chdir(W); os.environ['MOULIN_UNLOCKED'] = '1'; res = []; Z = '0' * 128
run = lambda *a: S.run(a, stdout=S.PIPE, stderr=S.STDOUT, text=True)
def say(n, ok, x=''): res.append(ok); print('ok  ' if ok else 'FAIL', n, x, flush=True)
if own:
    shutil.copytree(H + '/caller', 'src'); t, k = re.subn(r'#define MARK "[^"]*"', '#define MARK "00 other-0"', open('src/moulin.c').read()); open('src/moulin.c', 'w').write(t); assert k == 1
    S.run(['make', '-s', '-C', H + '/caller', 'OUT=' + A], check=True); S.run(['make', '-s', '-C', 'src', 'GEN=' + H + '/gen', 'CHECKS=' + H + '/gen-caller', 'OUT=' + B, B + '/moulin'], check=True)
def place(X, d):
    open(f'{d}.text', 'w').write(f'owner test\nuse test\nfamily 1\nnumber {d}\n')
    for i in range(5): os.makedirs(f'm{d}-{i}'); must(f'cp {d}.text m{d}-{i}'); run(X + '/moulin', 'make', f'm{d}-{i}', str(d), str(i))
    open(f'{d}.committee', 'wb').write(S.run([X + '/moulin', 'committee', str(d), '3', '1'] + [f'm{d}-{i}/{d}.ek' for i in range(5)], capture_output=True).stdout)
OK = 'tee -a seen | cut -d" " -f1-3,5,6 | grep -qxFf - allowed'
L = lambda X, d, r=range(5), ok=OK: [f"{i}=ulimit -s 8192; exec {X}/moulin serve m{d}-{i} - '{ok}'" for i in r]
def allow(d, x): [open(f'm{d}-{i}/allowed', 'w').write(x + '\n') for i in range(5)]
show = lambda X, D, d: S.run([X + '/moulin', 'show', D, str(d)], capture_output=True, text=True); hash_ = lambda X, d: show(X, f'm{d}-0', d).stdout.split()[7]
state = lambda d: sorted((f, open(f, 'rb').read()) for f in glob.glob(f'm{d}-*/period') + glob.glob(f'm{d}-*/*.key'))      # a start writes the period
cut = lambda x: re.sub(r'([0-9a-f]{8})[0-9a-f]{120}', r'\1..', x.strip())
place(A, 1); place(B, 2); place(A, 3); os.makedirs('none-a'); os.makedirs('none-b'); [must(f'cp *.committee *.text {d}') for d in glob.glob('m*-*') + ['none-a', 'none-b']]
a, b, s = show(A, 'none-a', 1), show(B, 'none-b', 1), show(A, 'm1-0', 1).stdout; fits = b.returncode == 0
say('one committee, two lines', a.stdout == 'NO PARTY ' + s and a.stdout != b.stdout, cut(a.stdout) + ' | ' + cut(b.stdout))
say('two hashes and two marks', not fits or a.stdout.split()[9] != b.stdout.split()[9] and a.stdout.split()[10:] != b.stdout.split()[10:])
for X, d in ((B, 1), (A, 2)):
    o = show(X, f'm{d}-1', d); say('a party of the other program is not shown as a party', o.returncode != 0 and not glob.glob(f'm{d}-1/*.bound') or not own and o.stdout.startswith('NO PARTY'), cut(o.stdout))
    say('it starts no key generation, whatever is approved', run(A + '/coord', 'keygen', f'{d}.committee', 'no', *L(X, d, ok='cat > /dev/null')).returncode != 0 and not state(d))
ek = open('m2-2/2.ek', 'rb').read(); say('it is not made again', run(A + '/moulin', 'make', 'm2-2', '2', '2').returncode != 0 and ek == open('m2-2/2.ek', 'rb').read())
h1, h2, h3 = hash_(A, 1), hash_(B, 2), hash_(A, 3); allow(1, f'keygen 1 0 {h1} {Z}')
say('control: key generation', run(A + '/coord', 'keygen', '1.committee', 'key', *L(A, 1)).returncode == 0)
rp = run(A + '/moulin', 'report', 'm1-0', '1').stdout; mark = s.split()[8:]
say('show, report and approval end with one mark', rp.split()[18:] == mark == open('m1-0/seen').read().split('\n')[0].split()[7:] and rp.split()[15] == h1, ' '.join(mark))
o = run(B + '/moulin', 'report', 'm1-0', '1'); say('the other program gives no report', o.returncode != 0 or not own and o.stdout.split()[18:] == [], cut(o.stdout))
os.rename('m1-0/1.id', 'id'); o = run(B + '/moulin', 'report', 'm1-0', '1'); os.rename('id', 'm1-0/1.id'); say('without the secret, none with a mark', o.stdout.split()[18:] == ['FOREIGN'] or not own and o.stdout.split()[18:] == [], cut(o.stdout))
f = glob.glob('m1-0/*.report')[0]; y = open(f, 'rb').read(); open(f, 'wb').write(y[1:]); say('a report of another length is not called unreported', run(A + '/moulin', 'report', 'm1-0', '1').stdout.startswith('FOREIGN')); open(f, 'wb').write(y)
ALL = 'cat > /dev/null'; x = state(1), state(3); open('msg', 'w').write('m'); run(A + '/coord', 'sign', 'key', 'msg', 'sig', '32', '2', '3', '1', *L(B, 1, ok=ALL)); say('it starts no batch on the party', state(1) == x[0])
run(A + '/coord', 'reshare', 'key', '3.committee', 'no', '5', *L(B, 1, ok=ALL), *L(B, 3, ok=ALL)); say('nor leave or join', (state(1), state(3)) == x)
place(A, 4); y = open('m4-0/4.id', 'rb').read()[:-64 - len(' '.join(mark))]; open('m4-0/4.id', 'wb').write(y + hashlib.sha3_512(y).digest()); os.truncate('m4-2/4.id', 999); must('for d in m4-*; do cp 4.committee 3.committee 3.text $d; done')
for i, what in ((0, 'a secret without a mark'), (2, 'a damaged secret')):
    D = f'm4-{i}'; run(A + '/coord', 'keygen', '4.committee', 'no', *L(A, 4, ok=ALL))
    say(what + ' is not shown, started or made again', show(A, D, 4).returncode != 0 and not glob.glob(D + '/period') and run(A + '/moulin', 'make', D, '4', str(i)).returncode != 0)
    run(A + '/moulin', 'report', D, '4'); b = bool(glob.glob(D + '/4.bound')); show(A, D, 3); must(f'cp m4-4/4.bound {D}'); o = run(A + '/moulin', 'retire', D, '4', '3', 'drop', '-')
    say('report binds and retire erases' if i == 2 else 'report and retire refuse it', [b, o.returncode == 0, not glob.glob(D + '/*.id*')] == [i == 2] * 3)
allow(1, f'leave 1 2 {Z} {h2}'); allow(2, f'join 2 1 {h2} {h1}'); x = state(1), state(2); run(A + '/coord', 'reshare', 'key', '2.committee', 'no', '5', *L(A, 1), *L(B, 2))
say('leave toward parties of the other program does not start', state(1) == x[0]); say('join from parties of the other program does not start', state(2) == x[1])
if own: say('both were refused at the approval', open('m1-0/seen').read().split('\n')[-2].startswith('leave 1 2') and open('m2-0/seen').read().endswith(' 00 other-0\n'))
allow(1, f'leave 1 3 {Z} {h3}'); allow(3, f'join 3 1 {h3} {h1}')
say('control: resharing', run(A + '/coord', 'reshare', 'key', '3.committee', 'key3', '5', *L(A, 1), *L(A, 3)).returncode == 0)
r3 = run(A + '/moulin', 'report', 'm3-0', '3').stdout.split(); keys = lambda D: glob.glob(D + '/*.key') + glob.glob(D + '/*.id*')
say('the other program does not retire the party', run(B + '/moulin', 'retire', 'm1-0', '1', '3', r3[9], r3[13]).returncode != 0 and len(keys('m1-0')) == 2)
os.rename('m1-0/1.id', 'id'); say('nor without the secret', run(B + '/moulin', 'retire', 'm1-0', '1', '3', r3[9], r3[13]).returncode != 0 and len(keys('m1-0')) == 1); os.rename('id', 'm1-0/1.id')
if own: os.rename(f, 'rp'); say('nor by drop', run(B + '/moulin', 'retire', 'm1-0', '1', '3', 'drop', os.path.basename(keys('m1-0')[0])).returncode != 0 and len(keys('m1-0')) == 2); os.rename('rp', f)
say('control: retire', run(A + '/moulin', 'retire', 'm1-0', '1', '3', r3[9], r3[13]).returncode == 0 and not keys('m1-0'))
if own:      # the two programs are one, so a mixed run ends if all is approved
    say('control: approvals that compare nothing pass a mixed run', run(A + '/coord', 'reshare', 'key', '2.committee', 'key2', '4', *L(A, 1, range(1, 5), 'cat > /dev/null'), *L(B, 2, ok='cat > /dev/null')).returncode == 0)
    r2 = run(B + '/moulin', 'report', 'm2-0', '2').stdout.split()
    say('its report retires no party of the first program', run(A + '/moulin', 'retire', 'm1-1', '1', '2', r2[9], r2[13]).returncode != 0 and len(keys('m1-1')) == 2)
    t = open(H + '/gen/c/prog.h').read().replace('} prog_work;', 'char more[1 << 20]; } prog_work;'); os.makedirs('g'); open('g/prog.h', 'w').write(t)
    say('the program does not build on a header with another workspace', run('gcc', '-w', '-fsyntax-only', '-Ig', H + '/caller/moulin.c').returncode != 0 and run('gcc', '-w', '-fsyntax-only', '-I' + H + '/gen/c', H + '/caller/moulin.c').returncode == 0)
    G = H + '/binary/gen/' + ('a64' if os.uname().machine == 'aarch64' else 'x64'); shutil.copytree(G, 'img'); t = open('img/image.s').read(); open('img/image.s', 'w').write('.byte 2,'.join(t.rsplit('.byte 1,', 1)))
    for o, i in (('I', G), ('J', W + '/img'), ('K', G)):      # the binary; one byte changed; other sizes of stores
        os.makedirs(o); open(o + '/glue.c', 'w').write(open(H + '/caller/glue.c').read().replace('*pub = ', '*pub = 8 + ' if o == 'K' else '*pub = ')); S.run(['gcc', '-w', '-ffunction-sections', '-fPIC', '-I' + H + '/gen/c', '-c', o + '/glue.c', '-o', o + '/glue.o'], check=True)
        S.run(['make', '-s', '-C', H + '/binary', 'OUT=' + W + '/' + o, 'IMG=' + i, W + '/' + o + '/moulin'], check=True)
    shutil.copytree(G.replace('/gen/', '/gen-caller/'), 'chk'); t = open('chk/image.s').read(); open('chk/image.s', 'w').write('.byte 2,'.join(t.rsplit('.byte 1,', 1))); must('mkdir L; cp I/glue.o L')      # one byte changed in the tests
    S.run(['make', '-s', '-C', H + '/binary', 'OUT=' + W + '/L', 'CHECKS=' + W + '/chk', W + '/L/moulin'], check=True)
    must(f'mkdir -p N/checks; cp I/glue.o N; cp {shlex.quote(H)}/gen-caller/prog.? N/checks'); S.run(['make', '-s', '-C', H + '/binary', 'OUT=' + W + '/N', W + '/N/moulin'], check=True)      # compiled tests beside their binary
    say('the program runs on its binaries only', [show(o, 'none-a', 1).stdout == a.stdout for o in 'IJKLN'] == [True] + [False] * 4)
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
