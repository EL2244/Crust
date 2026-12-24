"""marks.py WORK: two calling programs with different marks on one description of a committee. It builds the calling program here and, from a scratch copy with another mark, a second one
that differs in nothing else (its links keep the first mark, as toward a hostile coordinator). APPROVE compares hashes only, as they were heard from the parties."""
import sys, os, re, glob, shutil, hashlib, subprocess as S
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); W = os.path.abspath(sys.argv[1]); A, B = W + '/A', W + '/B'
os.makedirs(W); os.chdir(W); os.environ.update(MOULIN_UNLOCKED='1', COORD_TRIES='0', COORD_WAIT='20000'); res = []; Z = '0' * 128
run = lambda *a: S.run(a, stdout=S.PIPE, stderr=S.STDOUT, text=True)
def say(n, ok, x=''): res.append(ok); print('ok  ' if ok else 'FAIL', n, x, flush=True)
shutil.copytree(H + '/caller', 'src'); t, k = re.subn('#include "system.h"', '#include "system.h"\nstatic const char theirs[] = MARK;\n#undef MARK\n#define MARK "00 other.00000000000000000"', open('src/moulin.c').read()); assert k == 1
open('src/moulin.c', 'w').write(t.replace('int order = check(', 'memcpy(sheet, theirs, ML); int order = check(').replace('struct stat s, z;', 'memcpy(sheet, MARK, ML); struct stat s, z;'))
S.run(['make', '-s', '-C', H + '/caller', 'OUT=' + A], check=True); S.run(['make', '-s', '-C', 'src', 'GEN=' + H + '/gen', 'CHECKS=' + H + '/gen-caller', 'OUT=' + B, B + '/moulin'], check=True)
sys.path.insert(0, H + '/tests'); from link import must, Link, sha, text, ARCH
def parties(X, d, key='-'):
    open(f'{d}.text', 'w').write(text(d, '3 1 5 3', key))
    for i in range(5): os.makedirs(f'm{d}-{i}'); shutil.copy(f'{d}.text', f'm{d}-{i}'); run(X + '/moulin', 'make', f'm{d}-{i}', str(d), str(i)); run(X + '/moulin', 'link', f'm{d}-{i}', str(d), 'hub'); y = open(f'm{d}-{i}/{d}.hub.link', 'rb').read()[:64]; open(f'k{d}-{i}', 'wb').write(y + sha(Link.mark + sha(y)))
    open(f'{d}.committee', 'wb').write(S.run([X + '/moulin', 'committee', str(d), '3', '1', '3'] + [f'm{d}-{i}/{d}.ek' for i in range(5)], stdout=S.PIPE).stdout)
OK = 'tee -a seen | cut -d" " -f1-3,5,6 | grep -qxFf - allowed'
L = lambda X, d, r=range(5), ok=OK: [f"{i}=k{d}-{i}=ulimit -s 8192; exec {X}/moulin serve m{d}-{i} {d} hub - '{ok}'" for i in r]
def allow(d, x): [open(f'm{d}-{i}/allowed', 'w').write(x + '\n') for i in range(5)]
show = lambda X, D, d: S.run([X + '/moulin', 'show', D, str(d)], capture_output=True, text=True); hash_ = lambda X, d: show(X, f'm{d}-0', d).stdout.split()[9]
state = lambda d: sorted((f, open(f, 'rb').read()) for f in glob.glob(f'm{d}-*/period') + glob.glob(f'm{d}-*/*.key'))      # a start writes the period
cut = lambda x: re.sub(r'([0-9a-f]{8})[0-9a-f]{120}', r'\1..', x.strip())
parties(A, 1); parties(B, 7); os.makedirs('none-a'); os.makedirs('none-b'); give = lambda: [must(f'cp *.committee *.text {d}') for d in glob.glob('m*-*') + ['none-a', 'none-b']]; give()
a, b, s = show(A, 'none-a', 1), show(B, 'none-b', 1), show(A, 'm1-0', 1).stdout; fits = b.returncode == 0
say('one committee, two lines', a.stdout == 'NO PARTY ' + s and a.stdout != b.stdout, cut(a.stdout) + ' | ' + cut(b.stdout))
say('two hashes and two marks', fits and a.stdout.split()[11] != b.stdout.split()[11] and a.stdout.split()[12:] != b.stdout.split()[12:])
for X, d in ((B, 1), (A, 7)):
    o = show(X, f'm{d}-1', d); say('a party of the other program is not shown as a party', o.returncode != 0 and not glob.glob(f'm{d}-1/*.bound'), cut(o.stdout))
    say('it starts no key generation, whatever is approved', run(A + '/coord', 'keygen', f'{d}.committee', 'no', *L(X, d, ok='cat > /dev/null')).returncode != 0 and not state(d))
ek = open('m7-2/7.ek', 'rb').read(); say('it gets no link key', run(A + '/moulin', 'link', 'm7-2', '7', 'other').returncode != 0); say('it is not made again', run(A + '/moulin', 'make', 'm7-2', '7', '2').returncode != 0 and ek == open('m7-2/7.ek', 'rb').read())
h1 = hash_(A, 1); allow(1, f'keygen 1 0 {h1} {Z}')
say('control: key generation', run(A + '/coord', 'keygen', '1.committee', 'key', *L(A, 1)).returncode == 0)
rp = run(A + '/moulin', 'report', 'm1-0', '1').stdout; mark = s.split()[10:]; parties(B, 2, rp.split()[13]); parties(A, 3, rp.split()[13]); give(); h2, h3 = hash_(B, 2), hash_(A, 3)
say('show, report and approval end with one mark', rp.split()[22:] == mark == open('m1-0/seen').read().split('\n')[0].split()[7:] and rp.split()[17] == h1, ' '.join(mark))
o = run(B + '/moulin', 'report', 'm1-0', '1'); say('the other program gives no report', o.returncode != 0, cut(o.stdout))
os.rename('m1-0/1.id', 'id'); o = run(B + '/moulin', 'report', 'm1-0', '1'); os.rename('id', 'm1-0/1.id'); say('without the secret, none with a mark', o.stdout.split()[20:] == ['FOREIGN'], cut(o.stdout))
f = glob.glob('m1-0/*.report')[0]; y = open(f, 'rb').read(); open(f, 'wb').write(y[1:]); say('a report of another length is not called unreported', run(A + '/moulin', 'report', 'm1-0', '1').stdout.startswith('FOREIGN')); open(f, 'wb').write(y)
ALL = 'cat > /dev/null'; x = state(1), state(3); open('msg', 'w').write('m'); run(A + '/coord', 'sign', 'key', 'msg', 'sig', '0,1,2', '1', *L(B, 1, ok=ALL)); say('it starts no batch on the party', state(1) == x[0])
run(A + '/coord', 'sign', 'key', 'msg', 'sig', '0,1,2', '1', *L(A, 1, ok=ALL)); say('control: the own program does', state(1) != x[0]); x = state(1), state(3)
kf = glob.glob('m1-0/*.key')[0]; y = open(kf, 'rb').read(); pub = lambda X: S.run([X + '/moulin', 'public', 'm1-0', kf[5:]], capture_output=True).returncode
say('the other program reads no copied key file', [pub(A), pub(B)] == [0, 2])
for what, z in (('another mark', sha(b'00 other.00000000000000000' + sha(y[:-64]))), ('no mark', sha(y[:-64]))):
    open(kf, 'wb').write(y[:-64] + z); p = open('m1-0/period', 'rb').read(); run(A + '/coord', 'sign', 'key', 'msg', 'sig', '0,1,2', '1', *L(A, 1, ok=ALL)); say('a key file closed under ' + what + ' starts nothing', pub(A) == 2 and open('m1-0/period', 'rb').read() == p)
open(kf, 'wb').write(y); x = state(1), state(3); shutil.copy('m2-0/2.hub.link', 'm1-0/1.far.link')
say('nor is a copied link key taken, by party or coordinator', b'no link key' in S.run([A + '/moulin', 'serve', 'm1-0', '1', 'far', '-', 'true'], capture_output=True, input=b'').stderr and 'no link key' in run(A + '/coord', 'sign', 'key', 'msg', 'no', '-', '1', *[f'{i}=m2-{i}/2.hub.link=true' for i in range(5)]).stdout); os.remove('m1-0/1.far.link')
run(A + '/coord', 'reshare', 'key', '3.committee', 'no', '5', *L(B, 1, ok=ALL), *L(B, 3, ok=ALL)); say('nor leave or join', (state(1), state(3)) == x)
parties(A, 4); parties(A, 5); y = open('m4-0/4.id', 'rb').read()[:-64 - len(' '.join(mark))]; open('m4-0/4.id', 'wb').write(y + hashlib.sha3_512(y).digest()); os.truncate('m4-2/4.id', 999); must('for d in m4-*; do cp 4.committee 5.committee 5.text $d; done')
for i, what in ((0, 'a secret without a mark'), (2, 'a damaged secret')):
    D = f'm4-{i}'; run(A + '/coord', 'keygen', '4.committee', 'no', *L(A, 4, ok=ALL))
    say(what + ' is not shown, started or made again', show(A, D, 4).returncode != 0 and not glob.glob(D + '/period') and run(A + '/moulin', 'make', D, '4', str(i)).returncode != 0)
    run(A + '/moulin', 'report', D, '4'); b = bool(glob.glob(D + '/4.bound')); show(A, D, 5); must(f'cp m4-4/4.bound {D}'); o = run(A + '/moulin', 'retire', D, '4', '5', 'drop', '-')
    say('report binds and retire erases' if i == 2 else 'report and retire refuse it', [b, o.returncode == 0, not glob.glob(D + '/*.id*')] == [i == 2] * 3)
allow(1, f'leave 1 2 {Z} {h2}'); allow(2, f'join 2 1 {h2} {h1}'); x = state(1), state(2); run(A + '/coord', 'reshare', 'key', '2.committee', 'no', '5', *L(A, 1), *L(B, 2))
say('leave toward parties of the other program does not start', state(1) == x[0]); say('join from parties of the other program does not start', state(2) == x[1])
say('both were refused at the approval', open('m1-0/seen').read().split('\n')[-2].startswith('leave 1 2') and open('m2-0/seen').read().endswith(' 00 other.00000000000000000\n'))
allow(1, f'leave 1 3 {Z} {h3}'); allow(3, f'join 3 1 {h3} {h1}')
say('control: resharing', run(A + '/coord', 'reshare', 'key', '3.committee', 'key3', '5', *L(A, 1), *L(A, 3)).returncode == 0)
r3 = run(A + '/moulin', 'report', 'm3-0', '3').stdout.split(); keys = lambda D: glob.glob(D + '/*.key') + glob.glob(D + '/*.id*')
say('the other program does not retire the party', run(B + '/moulin', 'retire', 'm1-0', '1', '3', r3[11], r3[15]).returncode != 0 and len(keys('m1-0')) == 2)
os.rename('m1-0/1.id', 'id'); say('nor without the secret', run(B + '/moulin', 'retire', 'm1-0', '1', '3', r3[11], r3[15]).returncode != 0 and len(keys('m1-0')) == 1); os.rename('id', 'm1-0/1.id')
os.rename(f, 'rp'); say('nor by drop', run(B + '/moulin', 'retire', 'm1-0', '1', '3', 'drop', os.path.basename(keys('m1-0')[0])).returncode != 0 and len(keys('m1-0')) == 2); os.rename('rp', f)
say('control: retire', run(A + '/moulin', 'retire', 'm1-0', '1', '3', r3[11], r3[15]).returncode == 0 and not keys('m1-0'))
# the two programs are one, so a mixed run ends if all is approved
say('control: approvals that compare nothing pass a mixed run', run(A + '/coord', 'reshare', 'key', '2.committee', 'key2', '4', *L(A, 1, range(1, 5), 'cat > /dev/null'), *L(B, 2, ok='cat > /dev/null')).returncode == 0)
r2 = run(B + '/moulin', 'report', 'm2-0', '2').stdout.split()
say('its report retires no party of the first program', run(A + '/moulin', 'retire', 'm1-1', '1', '2', r2[11], r2[15]).returncode != 0 and len(keys('m1-1')) == 2)
t = open(H + '/gen/c/prog.h').read().replace('} prog_work;', 'char more[1 << 20]; } prog_work;'); os.makedirs('g'); open('g/prog.h', 'w').write(t)
say('the program does not build on a header with another workspace', run('gcc', '-w', '-fsyntax-only', '-Ig', H + '/caller/moulin.c').returncode != 0 and run('gcc', '-w', '-fsyntax-only', '-I' + H + '/gen/c', H + '/caller/moulin.c').returncode == 0)
G = H + '/binary/gen/' + ARCH; shutil.copytree(G, 'img'); t = open('img/image.s').read(); open('img/image.s', 'w').write('.byte 2,'.join(t.rsplit('.byte 1,', 1)))
for o, i in (('I', G), ('J', W + '/img'), ('K', G)):      # the binary; one byte changed; other sizes of stores
    os.makedirs(o); open(o + '/glue.c', 'w').write(open(H + '/caller/glue.c').read().replace('*pub = ', '*pub = 8 + ' if o == 'K' else '*pub = ')); S.run(['gcc', '-w', '-DPROG_PRINT=0x' + hashlib.sha256(open(H + '/gen/c/prog.c', 'rb').read() + open(H + '/gen/c/prog.h', 'rb').read()).hexdigest()[:16], '-ffunction-sections', '-fPIC', '-I' + H + '/gen/c', '-I' + H + '/caller', '-c', o + '/glue.c', '-o', o + '/glue.o'], check=True)
    S.run(['make', '-s', '-C', H + '/binary', 'OUT=' + W + '/' + o, 'IMG=' + i, W + '/' + o + '/moulin'], check=True)
shutil.copytree(G.replace('/gen/', '/gen-caller/'), 'chk'); t = open('chk/image.s').read(); open('chk/image.s', 'w').write('.byte 2,'.join(t.rsplit('.byte 1,', 1))); must('mkdir L; cp I/glue.o L')      # one byte changed in the tests
S.run(['make', '-s', '-C', H + '/binary', 'OUT=' + W + '/L', 'CHECKS=' + W + '/chk', W + '/L/moulin'], check=True)
must(f'mkdir -p N/checks; cp I/glue.o N; cp {H}/gen-caller/prog.? N/checks'); S.run(['make', '-s', '-C', H + '/binary', 'OUT=' + W + '/N', W + '/N/moulin'], check=True)      # compiled tests beside their binary
say('the program runs on its binaries only', [show(o, 'none-a', 1).stdout == a.stdout for o in 'IJKLN'] == [True] + [False] * 4)
got = []
for v, x in (('', ''), ('PHASE', 'phase'), ('BATCH', 'batch')):      # the coordinator on its binaries, and with one byte changed
    if v: shutil.copytree(H + '/binary/gen-%s/%s' % (x, ARCH), x); t = open(x + '/image.s').read(); open(x + '/image.s', 'w').write('.byte 2,'.join(t.rsplit('.byte 1,', 1))); must('mkdir R%s; cp R/coord.o R%s' % (v, v))
    S.run(['make', '-s', '-C', H + '/binary', 'OUT=' + W + '/R' + v, W + '/R' + v + '/coord'] + [v + '=' + W + '/' + x] * bool(v), check=True); got.append('linked code' in run('R' + v + '/coord').stdout)
for x in ('glue', 'checks', 'core', 'batchcoord', 'coord'):      # an object of another print
    shutil.copytree(A, 'o' + x); g = H + {'checks': '/gen-caller', 'core': '/gen-phase', 'batchcoord': '/gen-batch'}.get(x, '/gen/c')
    S.run(['gcc', '-std=gnu99', '-O1', '-w', '-fopenmp', '-fPIC', '-idirafter', g, '-DPROG_PRINT=1', '-c', f'{H}/caller/{x}.c', '-o', f'o{x}/{x}.o'], check=True); y = ['moulin.c', 'glue', 'checks'] if x in ('glue', 'checks') else ['coord_tool.c', 'coord', 'core', 'batchcoord']
    S.run(['gcc', '-std=gnu99', '-w', '-fopenmp', '-I' + H + '/gen/c', H + '/caller/' + y[0], H + '/caller/system.c', *[f'o{x}/{z}.o' for z in y[1:]], '-o', f'o{x}/t'], check=True); got.append('linked code' in run(f'o{x}/t').stdout)
say('the coordinator runs on its binaries only, and both programs on their printed code', got == [False] + [True] * 7 and 'linked code' not in run(A + '/coord').stdout, str(got))
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
