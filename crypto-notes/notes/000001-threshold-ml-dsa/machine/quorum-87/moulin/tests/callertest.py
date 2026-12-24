"""callertest.py BUILD WORK: the calling programs under damaged stored shares, changed descriptions, refused approvals, kills, false frames, silent and false parties, streams and retiring."""
import sys, os, subprocess as S, struct, glob, time, signal, socket, threading
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); from link import must, Link, held, C, sha, flip, text, shown as hashed
B, W = os.path.abspath(sys.argv[1]), sys.argv[2]; os.makedirs(W); os.chdir(W); os.environ.update(MOULIN_UNLOCKED='1', COORD_TRIES='0', COORD_WAIT='20000'); res = []
run = lambda *a, **k: S.run(a, stdout=S.PIPE, stderr=S.STDOUT, text=True, **k)
out = lambda *a: S.run((B + '/moulin',) + a, capture_output=True, text=True).stdout
last = ['']
def say(n, ok): res.append(ok); print('ok  ' if ok else 'FAIL', n, '' if ok else last[0], flush=True); ok or 'FIRST' not in os.environ or sys.exit(1)      # FIRST: the first failure ends the run
SZ = {**dict.fromkeys((1, 2, 7), '2 1 4 2, 2 1 3 3'), **dict.fromkeys((9, 10, 11, 12), '2 1 3 3, 4 1 5 4, 2 1 3 3, 2 1 3 3'), 8: '3 1 5 3'}; th = lambda d: sha(open(f'{d}.text', 'rb').read())
def parties(d, T, f, b, N, key='', odd=''):      # key: the file KEY of a resharing; odd: the sizes in the text of the last party
    open(f'{d}.text', 'w').write(x := text(d, SZ[d], out('hash', key).strip() if key else '-'))
    for i in range(N): os.makedirs(f'm{d}-{i}'); open(f'm{d}-{i}/{d}.text', 'w').write(text(d, odd) if odd and i == N - 1 else x); run(B + '/moulin', 'make', f'm{d}-{i}', str(d), str(i)); run(B + '/moulin', 'link', f'm{d}-{i}', str(d), 'hub'); must(f'cp m{d}-{i}/{d}.hub.link k{d}-{i}')
    open(f'{d}.committee', 'wb').write(S.run([B + '/moulin', 'committee', str(d), str(T), str(f), str(b)] + [f'm{d}-{i}/{d}.ek' for i in range(N)], capture_output=True).stdout)
def give(): [must(f'cp *.committee *.text {d}') for d in glob.glob('m*-*')]
L = lambda d, r, ok='cat >> approvals', pre='': [f"{i}=k{d}-{i}={pre}exec {B}/moulin serve m{d}-{i} {d} hub - '{ok}'" for i in r]
def sign(k, l, g='0,1', n='1', **env): o = S.run([B + '/coord', 'sign', k, 'msg', 'sig', g, n, *l], stdout=S.PIPE, stderr=S.STDOUT, text=True, env=dict(os.environ, **env)); last[0] = o.stdout; return o.returncode == 0
signs = sign
def serve(d, i, ok='true', pre='', hello=True, **k):
    p = S.Popen(f"{pre}exec {B}/moulin serve m{d}-{i} {d} hub - '{ok}'", shell=True, stdin=S.PIPE, stdout=S.PIPE, **{'stderr': S.DEVNULL, **k}); return p, Link(f'k{d}-{i}', d, i, p.stdout, p.stdin, hello)
def ends(p):
    try: p.stdin.close()
    except BrokenPipeError: pass
    return p.wait()
POLL = '[ $MOULIN_ASK = poll ] && cat > /dev/null && exit 0; '      # yes at a poll, so that the rest is tested at begin
parties(1, 2, 1, 3, 3); give(); open('msg', 'w').write('m')
say('a second link key is refused, and odd names of coordinators', all(run(B + '/moulin', 'link', 'm1-0', '1', x).returncode != 0 for x in ('hub', '', 'a.b', '../x', 'a' * 17)) and run(B + '/moulin', 'link', 'm1-0', '2', 'hub').returncode != 0)
say('a second make is refused', 'has its keys' in run(B + '/moulin', 'make', 'm1-0', '1', '0').stdout)
say('show prints one line at all parties', {out('show', f'm1-{i}', '1') for i in range(3)} == {f'1 T 2 f 1 N 3 b 3 {hashed(1)} {Link.mark.decode()}\n'})
say('no key without approval', run(B + '/coord', 'keygen', '1.committee', 'key', *L(1, range(3), 'false')).returncode != 0 and not glob.glob('m1-*/*.key'))
[open(f'm1-{i}/hashes', 'w').write('ab\n') for i in range(3)]; say('a list of hashes of messages approves no key run', run(B + '/coord', 'keygen', '1.committee', 'key', *L(1, range(3), 'cat > /dev/null; grep -qF "$MOULIN_HASH" hashes')).returncode != 0 and not glob.glob('m1-*/*.key'))
say('key generation', run(B + '/coord', 'keygen', '1.committee', 'key', *L(1, range(3))).returncode == 0)
say('reports are equal', len({open(f, 'rb').read() for f in glob.glob('m1-*/*.report')}) == 1); say('signing, with items that return', any(sign('key', L(1, range(3)), '1,2', '14') for _ in range(2)))
say('no batch without approval', not sign('key', L(1, [0], 'false') + L(1, [1, 2])) and 'holders' not in last[0])
say('a yes at the poll signs nothing', not sign('key', L(1, [0], POLL + 'false') + L(1, [1, 2])) and 'declined 0' in last[0] and ' 1 phases' in last[0] and 'late' not in last[0])
say('show and report print the head', out('show', 'm1-0', '1').split()[1:9] == run(B + '/moulin', 'report', 'm1-0', '1').stdout.split()[2:10] == 'T 2 f 1 N 3 b 3'.split())
say('without a list, those that said yes', signs('key', L(1, [0], 'false') + L(1, [1, 2], 'cat > /dev/null; [ "$MOULIN_ASK$MOULIN_SIGNERS" = poll- -o "$MOULIN_ASK$MOULIN_SIGNERS" = begin1,2 ]'), '-'))
false = lambda d, i, rule, pre='': [x.replace('exec ', f'exec {sys.executable} {HERE}/link.py k{d}-{i} {d} {i} "{rule}" ') for x in L(d, [i], pre=pre)]
named = lambda: sorted({x for x in last[0].split('\n') if x.split(' ')[0] in ('named', 'late', 'pair', 'declined')})
say('a list below T is not sent', not sign('key', L(1, range(3)), '0') and 'fewer than T' in last[0])
say('a missing report is shown', any(o.returncode == 3 and 'no report on link 1' in o.stdout for o in (run(B + '/coord', 'keygen', '1.committee', 'k5', *L(1, [0, 1]), *false(1, 2, 'flip(a, -1) if e == 6 and c % 26 == 0 else a')) for _ in range(4))))
say('files that differ end the run', any('files differ' in run(B + '/coord', 'keygen', '1.committee', 'k7', *L(1, [0, 1]), *false(1, 2, 'flip(a, 70) if e == 6 and c == 26 else a')).stdout for _ in range(4)))
n = len(glob.glob('m1-0/*.key')); run(B + '/coord', 'keygen', '1.committee', 'k6', *L(1, [0, 1]), *false(1, 2, 'a[:0] if e == 6 and c % 26 == 0 else a')); say('no second key generation once stored shares stand', len(glob.glob('m1-0/*.key')) == n + 1)
x = open('key', 'rb').read(); say('hash shows the head of KEY, and show warns', f'1 T 2 f 1 N 3 b 3 name {x[:64].hex()}' in run(B + '/moulin', 'hash', 'key').stdout and 'can stop' in run(B + '/moulin', 'show', 'm1-0', '1').stdout)
for at in (100, 3000, -5, -2): open('bad', 'wb').write(flip(x, at)); say('a false KEY starts nothing and names nobody', not sign('bad', L(1, range(3)), '-') and 'holders' not in last[0] and named() == [] and os.path.getsize('sig') > 0)
[os.remove(x) for x in glob.glob('m1-*/*.key') + glob.glob('m1-*/*.report') if open('key', 'rb').read()[:64].hex() not in x]
eks = [f'm1-{i}/1.ek' for i in range(3)]
say('committees out of range are not written', all(run(B + '/moulin', 'committee', '9', *x.split(), *e).returncode != 0 for x, e in (('1 1 2', eks), ('4 1 2', eks), ('1 0 1', eks), ('3 2 3', eks + eks[:1]), ('2 1 2', eks[:2]), ('2 1 1', eks), ('2 1 4', eks))))
say('an empty APPROVE is refused', not sign('key', L(1, [0], '') + L(1, [1, 2])))
say('error output on the link is refused', not sign('key', L(1, [0], pre='exec 2>&1; ') + L(1, [1, 2])))
say('hash gives the pk of the reports', out('hash', 'key').strip() == run(B + '/moulin', 'report', 'm1-0', '1').stdout.split()[13])
name = open('key', 'rb').read()[:64].hex(); f = f'm1-0/1.{name}.key'; good = open(f, 'rb').read()
fh = sha(good[:8812]); nm = good[:64]; task = nm + bytes([32, 1, 3, 3, 0, 1, 2]); r = open('1.committee', 'rb').read()
def starts(i, x, h=None, pre=''):      # the calling program writes the period after its own tests, and the program answers after all
    per = lambda: open(f'm1-{i}/period', 'rb').read(); y = per(); p, k = serve(1, i, pre=pre); o = k.ask(2, x, fh if h is None else h); assert ends(p) == 0 or pre; return 2 * bool(o) + (y != per())
def calls(i, *calls): p, k = serve(1, i, 'cat > /dev/null'); o = [k.ask(*c) for c in calls]; assert ends(p) == 0; return o
row = (16, nm, fh); poll = lambda m, h=None, A=1: (15, nm + bytes([A]) + bytes(15) + fh, (h or sha(b'\0\0' + m)) + m); filed = [row, poll(b'm')]
for what, x in (('a zero page in the share', good[:12288] + bytes(4096) + good[16384:]), ('a changed head', good[:8809] + b'\2' + good[8810:]), ('a short file', good[:-2]), ('the file of another place', open(f.replace('-0', '-1'), 'rb').read())):
    open(f, 'wb').write(x); say(what + ' is refused and reported', not starts(0, task) and calls(0, *filed) == [None] * 2 and out('report', 'm1-0', '1').startswith(('DAMAGED', 'OTHER')))
for what, h in (('f alone', (2, 1, 3, 2, 0)), ('128 + f', (2, 129, 3, 2, 0)), ('T = f', (1, 193, 3, 3, 0)), ('T > N', (4, 193, 3, 3, 0)), ('f = 0', (2, 192, 3, 2, 0)), ('b = f', (2, 193, 3, 1, 0)), ('b too high', (2, 193, 3, 4, 0)), ('another index', (2, 193, 3, 3, 1))):
    x = good[:8808] + bytes(h) + good[8813:-64]; open(f, 'wb').write(x + sha(Link.mark + sha(x))); say('a whole file with ' + what + ' serves nothing', not starts(0, task, sha(x[:8812])) and calls(0, row[:2] + (sha(x[:8812]),)) == [None])
open(f, 'wb').write(good); say('control: a start, and calls on the file', starts(0, task) == 3 and calls(0, *filed) == [b'\1', b'\1'])
say('another hash of the file, or none, is declined', not starts(0, task, bytes(64)) and not starts(0, task, b'') and calls(0, (16, nm, flip(fh, 9)), (16, nm), (15, flip(poll(b'm')[1], -9), poll(b'm')[2])) == [None] * 3)
line = f'test of sharing 1 {name} {th(1).hex()}\n'.encode(); rp = f'm1-0/1.{name}.report'
say('polls: another hash, the empty message, near tests', calls(0, poll(b'm', sha(b'm')), poll(b''), poll(line[:-1]), poll(line + b'x'), poll(b'test of sharing'), poll(line.replace(b' 1 ', b' 2 ')), poll(line[:-130] + b'\n'), poll(line[:-129] + b'0' * 128 + b'\n'), poll(b'm'), poll(line)) == [b'\0'] * 8 + [b'\1'] * 2)
x = rp; os.rename(x, 'aside'); a = calls(0, poll(line)); open(x, 'wb').write(flip(open('aside', 'rb').read(), -1)); a += calls(0, poll(line)); open(x, 'w'); say('no test without a whole report', a + calls(0, poll(line)) == [b'\0'] * 3); os.rename('aside', x)
open('plain', 'wb').write(os.urandom(999)); say('a plain file is no outside source; a device is', [starts(0, task, pre=f'export MOULIN_OUTSIDE={x}; ') for x in (os.path.abspath('plain'), '/dev/urandom')] == [1, 3])
say('an outside clock that cannot be read starts nothing', not starts(0, task, pre='export MOULIN_CLOCK=/dev/null; '))
for y in (63, 64, 129, 191, 192):
    open('side', 'wb').write(good[:8809] + bytes([y]) + good[8810:]); (os.symlink if y == 129 else os.link)(os.path.abspath('side'), 'm1-0/1.00.key')
    say('a second file with head byte %d' % y, bool(starts(0, task)) == (y in (63, 192))); os.remove('m1-0/1.00.key'); os.remove('side')
for h in ((2, 129, 3, 2), (2, 192, 3, 2), (1, 193, 3, 3), (4, 193, 3, 3), (2, 193, 3, 1), (2, 193, 3, 4), (2, 194, 3, 3)):
    open('bad', 'wb').write(good[:8808] + bytes(h) + good[8812:8813]); open('bad.rst', 'wb').write(r[:8] + bytes(h) + r[12:]); l = L(1, range(3), pre='touch dialed; ')
    say('the coordinator dials nobody on the head %s' % (h,), all(run(B + '/coord', *a, *l).returncode == 2 for a in (('keygen', 'bad.rst', 'no'), ('sign', 'bad', 'msg', 'no', '-', '1'), ('reshare', 'bad', '1.committee', 'no', '0'), ('reshare', 'key', 'bad.rst', 'no', '0'))) and not os.path.exists('dialed'))
for y, g in ((f, lambda: starts(0, task)), ('k1-0', lambda: not sign('key', L(1, range(3), 'false')) and 'approve' in last[0]), ('m1-0/1.hub.link', lambda: len(S.run([B + '/moulin', 'serve', 'm1-0', '1', 'hub', '-', 'true'], stdin=S.DEVNULL, capture_output=True).stdout))):
    x = open(y, 'rb').read(); a = []
    for m in (b'', Link.mark[:9], Link.mark[1:], Link.mark): open(y, 'wb').write(x[:-64] + (sha(m + sha(x[:-64])) if m else sha(x[:-64]))); a.append(bool(g()))
    say('only the own mark closes ' + y[-6:], a == [False] * 3 + [True])
for n in (40300, 31981, 31980): open('m1-0/1.00.key', 'wb').write(bytes(n)); say('a party with a key of another program starts nothing', not starts(0, task)); os.remove('m1-0/1.00.key')
open('m1-0/1.00.key', 'wb').write(good[:-64] + sha(good[:-64])); say('nor with a whole key without a mark', not starts(0, task)); os.remove('m1-0/1.00.key')
open('m1-0/1.00.tmp', 'wb').write(b'x' * 44000); os.link('m1-0/1.00.tmp', 'long'); say('a long leftover is overwritten to its end', starts(0, task) == 3 and not any(open('long', 'rb').read()))
p, k = serve(1, 0, hello=False); say('the first frame is empty', k.ask(*row) is False and ends(p) == 0)
p, k = serve(1, 0, 'cat > /dev/null; mkdir once'); y = [open('m1-0/period', 'rb').read()] + [[k.ask(1), open('m1-0/period', 'rb').read()][1] for _ in range(2)]; ends(p); os.rmdir('m1-0/once'); say('a yes serves one start', y[0] != y[1] == y[2])
for what, g in (('a false tag', lambda: flip(k.frame(16), -1)), ('a changed byte', lambda: flip(k.frame(*row), 40)), ('a gap in the numbers', lambda: [k.frame(16), k.frame(16)][1]), ('a frame of another link', lambda: x), ('slot 8', lambda: k.frame(14, slot=8))):
    p, k = serve(1, 0); assert k.ask(2, task, fh); k.put(g()); say(what + ' ends the link', p.stdout.read() == b'' and ends(p) == 0); k.no = 2; x = k.frame(16)
p, k = serve(1, 0); x = k.frame(16); k.put(x); k.answer(); k.put(x); say('a repeated frame ends the link', p.stdout.read() == b'' and ends(p) == 0)
p = S.Popen([B + '/moulin', 'serve', 'm1-0', '1', 'hub', '-', 'true'], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL); k = Link('k1-0', 1, 1, p.stdout, p.stdin, False); say('the index is under the tag', k.ask(16) is False and ends(p) == 0)
p, k = serve(1, 0, hello=False); k.mark = b'87 other'; say('so is the mark', k.ask(16) is False and ends(p) == 0)
for s in (signal.SIGXFSZ, signal.SIGXCPU, signal.SIGABRT, signal.SIGTSTP, signal.SIGSEGV, signal.SIGRTMIN): p, k = serve(1, 0); p.send_signal(s); say('ends in order at ' + s.name, p.wait() == (128 + s if s in (6, 11) else 2))
p, k = serve(1, 0, 'cat > /dev/null', 'export MOULIN_PACE=0; '); vm = lambda: [k.ask(15, nm + os.urandom(16) + fh, poll(os.urandom(9))[2]) for _ in range(300)] and open(f'/proc/{p.pid}/statm').read().split()[0]; say('polls take no memory', vm() == vm()); ends(p)
p, k = serve(1, 0); must('cp k1-0 new; mv new m1-0/1.hub.link'); say('a link ends with its key file', k.ask(16) is False and ends(p) == 0)
opens = lambda d, x: len(S.run([B + '/moulin', 'serve', 'm1-0', d, x, '-', 'true'], stdin=S.DEVNULL, capture_output=True).stdout) == 32
say('public gives the public part, of key files only', [S.run([B + '/moulin', 'public', 'm1-0', x], capture_output=True).stdout for x in (f[5:], '1.id')] == [good[:8813], b''])
p, k = serve(1, 0, pre='export MOULIN_ROOM=1; ', stderr=S.PIPE); [k.ask(2, task, fh) for _ in range(20)]; ends(p); say('frames do not fill the log', p.stderr.read().count(b'room') == 8)
p, k = serve(1, 0, 'touch in; sleep 1; cat > seen; rm in'); k.put(k.frame(*poll(bytes(300000))))
while not os.path.exists('m1-0/in'): time.sleep(0.02)
p.terminate(); p.wait(); run('flock', '-w', '20', 'm1-0/lock', 'true'); say('an APPROVE whose link is cut sees no prefix', os.path.getsize('m1-0/seen') == 300000)
p, k = serve(1, 0, 'touch got; cat > /dev/null', 'ulimit -f 99; '); say('a limit on files below the message asks nobody', k.ask(*poll(bytes(300000))) is False and ends(p) == 2 and not os.path.exists('m1-0/got'))
x = f'tcp:127.0.0.1:{20000 + os.getpid() % 9999}'; p = S.Popen([B + '/moulin', 'serve', 'm1-0', '1', 'hub', x, 'cat > /dev/null'], stderr=S.DEVNULL); time.sleep(1); open('msg', 'a'); sign('key', ['0=k1-0=' + x] + L(1, [1, 2])); say('a batch over tcp', 'holders 0 1 2\nbatch ' in ''.join(l + '\n' for l in last[0].split('\n') if l[:5] in ('holde', 'round', 'batch'))); p.terminate(); p.wait()
say('a listener that is stopped ends by the signal', p.returncode == -15)
say('false addresses are refused and not run', all(run(B + '/moulin', 'serve', 'm1-0', '1', 'hub', x, 'true').returncode == 2 == run(B + '/coord', 'sign', 'key', 'msg', 'no', '-', '1', '0=k1-0=' + x, *L(1, [1, 2])).returncode for x in ('unix:', 'unix:' + 'y' * 200, 'tcp:', 'tcp::1', 'tcp:localhost:', 'tcp:localhost:0', 'tcp:localhost:ssh', 'tcp:x; touch ran')) and not os.path.exists('ran'))
say('one key for two parties stops the coordinator', not sign('key', L(1, [0, 1]) + [L(1, [2])[0].replace('k1-2', 'k1-0')]) and 'two parties' in last[0])
p, k = serve(1, 0, 'cat > /dev/null'); os.remove('m1-0/lock'); say('a link ends if the lock is removed', k.ask(*poll(b'm')) is False and ends(p) == 2)
open('m1-0/1.bad.link', 'wb').write(bytes(128)); must('cp k1-0 m1-0/2.hub.link'); say('no link without a whole key or a party', [opens(*x.split()) for x in ('1 other', '1 bad', '2 hub', '1 hub')] == [False] * 3 + [True]); must('rm m1-0/1.bad.link m1-0/2.*')
p, k = serve(1, 0, hello=False); t = time.time(); say('a link that proves no key ends', p.wait() == 2 and time.time() - t < 15)
p, k = serve(1, 0); k.ask(2, task, fh); a = k.id[0]; k.ask(2, task, fh); say('a call names its store', [k.ask(9, id=a), k.ask(9, slot=1, id=k.id[0]), k.ask(9)] == [None, None, b''])
say('entries outside the list are declined', [k.ask(e, bytes(40)) for e in (0, 12, 13, 17, 255)] + [k.ask(9, msg=b'x'), k.ask(7, bytes(36), sha(b'\0\0m') + b'm')] == [None] * 7)
say('a declined start ends its slot', k.ask(2, task[:-1], fh) is None and k.ask(9) is None); ends(p)
p, k = serve(1, 0, pre='export MOULIN_ROOM=200; '); say('a store beyond the room is declined, and the first stays', bool(k.ask(2, task, fh)) and k.ask(2, task, fh, slot=1) is None and k.ask(9) == b''); ends(p)
p, k = serve(1, 0); say('three of the largest stores fit, a fourth does not', [bool(k.ask(2, task, fh, slot=j)) for j in range(4)] == [True] * 3 + [False]); ends(p)
p, k = serve(1, 0, pre='export MOULIN_PACE=50000; '); t = time.time(); [k.ask(*row) for _ in range(11)]; say('calls that change nothing are paced', time.time() - t > 0.5); ends(p)
q = S.Popen(['flock', 'm1-0/lock', 'sleep', '4']); time.sleep(1); t = time.time(); say('pings wait for no approval', calls(0, row, row) == [b'\1'] * 2 and q.poll() is None); q.wait()
p = S.Popen([B + '/moulin', 'serve', 'm1-0', '1', 'hub', 'unix:sock', 'true'], stderr=S.DEVNULL, preexec_fn=lambda: signal.signal(signal.SIGTERM, signal.SIG_IGN)); k = socket.socket(socket.AF_UNIX)
while k.connect_ex('sock') and p.poll() is None: time.sleep(0.05)
k.settimeout(19); o = k.makefile('rb'); ok = bool(Link('k1-0', 1, 0, o, k.makefile('wb')).ask(2, task, fh)); p.terminate(); p.wait(9); say('links end with the listener, also if its starter ignores the signal', ok and o.read(1) == b''); k.close()
p, k = serve(1, 0, pre='ulimit -v 60000; ', stderr=S.PIPE); say('a start without memory ends in order', k.ask(2, task, fh) is False and ends(p) == 2 and b'memory' in p.stderr.read())
os.makedirs('fresh')
for what, h in (('f alone', (2, 1, 3, 2)), ('128 + f', (2, 129, 3, 2)), ('T = f', (1, 193, 3, 2)), ('T > N', (4, 193, 3, 3)), ('f = 0', (2, 192, 3, 2)), ('b = f', (2, 193, 3, 1)), ('b too high', (2, 193, 3, 4)), ('control', (3, 193, 3, 2))):
    open('fresh/1.committee', 'wb').write(r[:8] + bytes(h) + r[12:]); open('fresh/1.text', 'w').write(text(1, '%d %d %d %d' % (h[0], h[1] % 64, *h[2:]))); say('show where no committee is bound: ' + what, (run(B + '/moulin', 'show', 'fresh', '1').returncode == 0) == (what == 'control'))
for what, o, x in (('a blank key', 0, bytes(1536)), ('a block of zeros', 1488, bytes(48)), ('a value of 3329', 300, b'\1\15\0'), ('a value of 4095', 300, b'\0\360\377'), ('control, zeros across two blocks', 24, bytes(48))):
    must('rm -rf blank; mkdir blank; cp 1.text blank'); y = r[-1568:][:o] + x + r[-1568:][o + len(x):]; open('blank/1.committee', 'wb').write(r[:-1568] + y); open('blank/y.ek', 'wb').write(y)
    got = [run(B + '/moulin', 'show', 'blank', '1').returncode == 0, run(B + '/moulin', 'committee', '1', '2', '1', '3', 'm1-0/1.ek', 'm1-1/1.ek', 'blank/y.ek', errors='replace').returncode == 0]
    say('show and committee with ' + what, got == [what[:7] == 'control'] * 2)
    got = ['no committee' not in run(B + '/coord', 'keygen', 'blank/1.committee', 'no', '0=none=true').stdout, 'no key or committee' not in run(B + '/coord', 'reshare', 'key', 'blank/1.committee', 'no', '3', '0=none=true').stdout]
    say('keygen and reshare of the coordinator with ' + what, got == [what[:7] == 'control'] * 2)
say('other kappa, K, w, sets or lengths start nothing', not any(starts(0, nm + bytes(h)) for h in ([32, 0, 0, 3, 0, 1, 2], [32, 0, 3, 3, 0, 1, 2], [32, 2, 3, 3, 0, 1, 2], [28, 1, 3, 3, 0, 1, 2], [32, 1, 2, 3, 0, 1, 2], [32, 1, 4, 3, 0, 1, 2], [32, 1, 2, 2, 0, 1], [32, 1, 3, 3, 0, 1, 2, 0])))
for what, x in (('swapped keys', r[:12] + r[1580:3148] + r[12:1580] + r[3148:]), ('another key at an index', r[:-1568] + r[12:1579] + b'x'), ('a repeated key', r[:-1568] + r[12:1580])):
    open('m1-0/1.committee', 'wb').write(x); n = len(glob.glob('m1-*/*.key'))
    if what[:7] != 'another': os.rename('m1-0/1.bound', 'bound'); say('no first committee with ' + what, run(B + '/moulin', 'show', 'm1-0', '1').returncode != 0 and not os.path.exists('m1-0/1.bound')); os.rename('bound', 'm1-0/1.bound')
    say('a committee with ' + what + ' is refused', run(B + '/moulin', 'show', 'm1-0', '1').returncode != 0 and run(B + '/coord', 'keygen', '1.committee', 'k2', *L(1, range(3))).returncode != 0 and len(glob.glob('m1-*/*.key')) == n)
give(); p, k = serve(1, 0, 'cat > /dev/null')
say('junk frames get empty answers', not any(k.ask(e, os.urandom(n + e), m, other=2) for e in range(20) for n in (0, 70, 129, 300) for m in (b'', fh)) and not any(k.ask(13, nm + bytes([0, e]) + os.urandom(n), fh) for e in range(1, 7) for n in (0, 1, 66, 99, 500)) and ends(p) == 0)
os.environ['MOULIN_LIFE'] = '1'; p, k = serve(1, 0); k.ask(2, task, fh); t = time.time(); say('a silent link ends after the lifetime', p.wait() == 2 and time.time() - t < 5)
p, k = serve(1, 0); k.ask(2, task, fh); k.put(k.frame(5, b'x')[:26]); t = time.time(); say('a frame without its body ends after the lifetime', p.wait() == 2 and time.time() - t < 5); del os.environ['MOULIN_LIFE']
open('jump.c', 'w').write('#define _GNU_SOURCE\n#include <time.h>\n#include <unistd.h>\n#include <sys/syscall.h>\nint clock_gettime(clockid_t c, struct timespec *t) { int r = syscall(SYS_clock_gettime, c, t); if (c == CLOCK_BOOTTIME) t->tv_sec += access("slept", F_OK) ? -50 : 50; return r; }\n')
must('gcc -shared -fPIC jump.c -o jump.so'); p, k = serve(1, 0, 'cat > /dev/null; touch slept', env=dict(os.environ, LD_PRELOAD=os.path.abspath('jump.so')))
say('a suspend during an approval ends the link', k.ask(1) is False and ends(p) == 2); os.remove('m1-0/slept')
p, k = serve(1, 0); k.ask(2, task, fh)
try: say('the timer runs on the boot clock', 'ClockID: 7' in open(f'/proc/{p.pid}/timers').read())
except OSError: print('not run: the clock of the timer, as /proc/PID/timers cannot be read', flush=True)
ends(p)
per = lambda: struct.unpack('<Q', open('m1-0/period', 'rb').read()[:8])[0]; x = per(); starts(0, task); say('the period rises', per() > x)
open('back.c', 'w').write('#define _GNU_SOURCE\n#include <time.h>\n#include <stdlib.h>\n#include <unistd.h>\n#include <sys/syscall.h>\nint clock_gettime(clockid_t c, struct timespec *t) { int r = syscall(SYS_clock_gettime, c, t); if (c == CLOCK_REALTIME && !access("shift", F_OK)) t->tv_sec += atoi(getenv("SHIFT")); if (c != CLOCK_REALTIME && getenv("BOOT") && !access(getenv("WHEN"), F_OK)) t->tv_sec += atoi(getenv("BOOT")); return r; }\n')
must('gcc -shared -fPIC back.c -o back.so'); pre = lambda d: f'LD_PRELOAD={os.path.abspath("back.so")} SHIFT={d} '
open('m1-0/shift', 'w'); say('a clock that ran back starts nothing', not starts(0, task, pre='export ' + pre(-100) + '; ')); os.remove('m1-0/shift')
jumps = (('100000 BOOT=99950 WHEN=shift MOULIN_LIFE=100000', 'a batch expires on the wall clock'), (-900, 'a batch ends if the wall clock runs back'), (6, 'a batch ends if the wall clock leaves the boot clock behind'))
def hold(i, c): p, k = serve(1, i, 'sh ./ok', 'export ' + pre(jumps[i][0]) + '; '); ready.update({i: k}) if held(f'k1-{i}', 1, i, c, k) else ends(p)
def door(i, s): [threading.Thread(target=hold, args=(i, s.accept()[0]), daemon=True).start() for _ in range(2)]
def req(i, ok, m=b'm', A=3, h=None, cut=36, U=7):      # a request at the ready store of party i, on its next items; True if it is answered
    open(f'm1-{i}/ok', 'w').write(ok); a = ready[i].ask(7, (U.to_bytes(16, 'little') + A.to_bytes(16, 'little') + struct.pack('<HH', used[i], 1024 + used[i]))[:cut], (h or sha(b'\0\0' + m)) + m); used[i] += bool(a); return a and True
ready, used, YES = {}, [0] * 3, 'cat > /dev/null; '
for i in range(3): open(f'm1-{i}/ok', 'w').write(YES); s = socket.socket(socket.AF_UNIX); s.bind(f'door{i}'); s.listen(); threading.Thread(target=door, args=(i, s), daemon=True).start()
q = S.Popen([B + '/coord', 'sign', 'key', 'msg', 'no', '-', '1'] + [f'{i}=k1-{i}=unix:door{i}' for i in range(3)], stderr=S.DEVNULL)
while len(ready) < 3 and q.poll() is None: time.sleep(0.1)
q.kill(); q.wait(); open('want', 'wb').write(b'm\n\0x')
say('begin follows the approval', [req(0, YES), req(0, YES + 'false'), req(2, YES, A=6), req(2, YES + 'false', A=6), req(2, YES + 'false', A=7)] == [True, None, True, None, None])
say('also if the own bit is not in U, and A is shown to its last bit', [req(0, YES + 'false', U=6), req(0, YES, U=6), req(0, YES + '[ $MOULIN_SIGNERS = 0,1,9,127 ]', A=2 ** 127 + 515), req(0, YES + '[ $MOULIN_SIGNERS = 0,1 ]', A=2 ** 127 + 3)] == [None, True, b'', None])
say('a holder outside A assists unasked', [req(2, 'touch asked; false'), req(0, 'touch asked; false', A=6)] == [True, True] and not glob.glob('m1-*/asked'))
say('APPROVE is told kind, key, committee, name, A, index, hash and text', [req(1, YES + f'[ "$MOULIN_ASK $MOULIN_KEY $MOULIN_COMMITTEE $MOULIN_NAME $MOULIN_SIGNERS $MOULIN_INDEX $MOULIN_HASH $MOULIN_TEXT" = "begin {sha(good[64:2656]).hex()} 1 {name} 1,2 1 {sha(b"m").hex()} {th(1).hex()}" ]', A=A) for A in (6, 3, 7)] == [True, None, None])
say('another hash, the empty message and short masks are declined', [req(i, YES, *x) for i in (0, 2) for x in ((b'm', 3, sha(b'm')), (b'',), (b'm', 3, None, 31))] == [None] * 6)
say('too few in A: the program refuses', [req(0, YES, A=1), req(2, YES, A=1), req(2, YES, A=0)] == [b''] * 3)
say('an APPROVE that reads nothing or a prefix, or ends by a signal, refuses', [req(0, 'true'), req(0, 'read x', b'm\nx'), req(0, YES + 'kill -INT $PPID $$; exit 0'), req(0, 'false', bytes(300000))] == [None] * 4)
say('cmp refuses moved zero bytes and passes the same', [req(0, 'cmp -s - ../want', m) for m in (b'm\nx\0', b'm\n\0x')] == [None, True])
say('approvals run under the lock', req(0, YES + '! flock -n lock true'))
say('a test is asked at assistants too', [req(2, YES + 'false', line), req(2, YES + '[ $MOULIN_ASK = assist ]', line), req(2, YES, line[:-1]), req(2, YES, b'test of sharing'), req(0, YES, line + b'x'), req(0, YES, line), req(2, YES, line[:-130] + b'\n'), req(2, YES, line[:-129] + b'0' * 128 + b'\n')] == [None, True, None, None, None, True, None, None])
open('m1-0/1.text', 'w').write(text(1, SZ[1], use='x')); say('under another text no begin and no test, but assist', [req(0, YES), req(0, YES, line, 6), req(0, YES, A=6)] == [None, None, True]); must('cp 1.text m1-0')
os.rename(rp, 'aside'); say('no test without a report, in A or not', [req(0, YES, line, A) for A in (3, 6)] == [None, None]); os.rename('aside', rp)
for i, x in enumerate(jumps): a = req(i, YES + 'touch shift', A=7); os.remove(f'm1-{i}/shift'); say(x[1] + ', for good', not a and not req(i, YES, A=7)); ready[i].w.close()
p, k = serve(1, 0, pre='export ' + pre(6) + '; '); k.ask(2, task, fh); a = k.ask(9); open('m1-0/shift', 'w'); k.ask(14, slot=1); os.remove('m1-0/shift'); say('a jump between frames ends the process, for good', [a, k.ask(9)] == [b'', None]); ends(p)
p, k = serve(1, 0, f'exec {sys.executable} -c "import os, time; os.closerange(3, 999); os.mkdir(chr(105) + chr(110)); time.sleep(3)"'); k.put(k.frame(1))
while not os.path.exists('m1-0/in') and p.poll() is None: time.sleep(0.05)
p.terminate(); p.wait(); say('an APPROVE that is cut keeps the lock until it ends', run('flock', '-n', 'm1-0/lock', 'true').returncode != 0 and run('flock', '-w', '20', 'm1-0/lock', 'true').returncode == 0); os.rmdir('m1-0/in')
p, k = serve(1, 0, 'cat > /dev/null', preexec_fn=lambda: signal.signal(signal.SIGCHLD, signal.SIG_IGN)); say('approvals work if the starter ignores SIGCHLD', bool(k.ask(1))); ends(p)
p = S.run(f'ulimit -s 3400; exec {B}/moulin serve m1-0 1 hub - true < /dev/null', shell=True, capture_output=True); say('a short stack stops serve at once', p.returncode == 2 and b'ulimit -s' in p.stderr)
p = S.run(['setpriv', '--inh-caps=-ipc_lock', '--bounding-set=-ipc_lock'] * (os.geteuid() == 0) + ['sh', '-c', f'mkdir lowlock; ulimit -l 3000; unset MOULIN_UNLOCKED; exec {B}/moulin make lowlock 1 0'], capture_output=True); say('so does a low limit on locked memory', p.returncode == 2 and b'ulimit -l' in p.stderr)
x0 = open('m1-0/period', 'rb').read(); open('m1-0/period', 'wb').write(x0[:-1]); say('a damaged file period starts nothing', not starts(0, task)); open('m1-0/period', 'wb').write(x0)
open('other.committee', 'wb').write(r[:12] + r[1580:3148] + r[12:1580] + r[3148:]); n = len(glob.glob('m1-*/*.key'))
say('a coordinator on another committee gets no key', run(B + '/coord', 'keygen', 'other.committee', 'k4', *L(1, range(3))).returncode != 0 and len(glob.glob('m1-*/*.key')) == n)
say('a set larger than the committee starts nothing', not starts(0, nm + bytes([32, 1, 3, 128] + list(range(128)))))
parties(2, 2, 1, 2, 4, 'key'); give(); say('T old parties are too few for a resharing', run(B + '/coord', 'reshare', 'key', '2.committee', 'key2', '2', *L(1, range(2)), *L(2, range(4))).returncode != 0 and not glob.glob('m2-*/*.key'))
say('resharing', run(B + '/coord', 'reshare', 'key', '2.committee', 'key2', '3', *L(1, range(3)), *L(2, range(4))).returncode == 0)
say('the line of join shows both committees and pk', any(l.startswith('join') and len(set(l.split()[4:7])) == 3 for l in open('m2-0/approvals')))
share = good[8813:8877]; open(f + '.77.tmp', 'wb').write(good); open('m1-2/period.5.tmp', 'w'); say('report lists a leftover', '.77.tmp' in run(B + '/moulin', 'report', 'm1-0', '1').stdout); open(f'm1-1/1.{name}.key.78.tmp', 'wb').write(good); [starts(i, task) for i in range(3)]
say('a start removes leftovers', not glob.glob('m1-*/*.tmp')); open(f + '.79.tmp', 'wb').write(good); rp = run(B + '/moulin', 'report', 'm2-0', '2').stdout.split()
parties(7, 2, 1, 3, 3); must('cp 7.committee 7.text m1-0; cp 7.committee m7-0'); assert out('show', 'm1-0', '7')
say('retire toward another committee is refused', run(B + '/moulin', 'retire', 'm1-0', '1', '7', rp[11], rp[15]).returncode != 0 and os.path.exists(f))
say('retire toward a lower number is refused', 'higher' in run(B + '/moulin', 'retire', 'm2-0', '2', '1', rp[11], rp[15]).stdout and bool(glob.glob('m2-0/*.key')))
say('a reported key is not dropped', 'not dropped' in run(B + '/moulin', 'retire', 'm2-0', '2', '2', 'drop', os.path.basename(glob.glob('m2-0/*.key')[0])).stdout and bool(glob.glob('m2-0/*.key')))
say('from names the old committee', run(B + '/moulin', 'retire', 'm1-0', '1', '2', 'from', '7', rp[11], rp[15]).returncode != 0 and os.path.exists(f))
open('m1-0/1.retired', 'w').write('x'); say('a planted name skips no test', run(B + '/moulin', 'retire', 'm1-0', '1', '2', rp[11], 'a' * 128).returncode != 0 and os.path.exists(f)); os.remove('m1-0/1.retired')
os.rename(f, 'aside'); a = out('report', 'm1-0', '1') + run(B + '/moulin', 'retire', 'm1-0', '1', '2', rp[11], rp[15]).stdout; os.symlink('../aside', f); say('a missing key is listed and stops retire, and one that does not open is not dropped', 'MISSING' in a and 'is missing' in a and 'does not open' in run(B + '/moulin', 'retire', 'm1-0', '1', '2', 'drop', f[5:]).stdout and not os.path.exists('m1-0/1.retired')); os.rename('aside', f)
say('retire on a false hash is refused', run(B + '/moulin', 'retire', 'm1-0', '1', '2', rp[11], 'a' * 128).returncode != 0 and os.path.exists(f))
os.rename('m1-1', 'm[1]*'); os.remove(glob.glob('m1-2/*.report')[0]); say('an unreported key is listed and tested', 'unreported' in run(B + '/moulin', 'report', 'm1-2', '1').stdout and run(B + '/moulin', 'retire', 'm1-2', '1', '2', rp[11], 'a' * 128).returncode != 0)
p, k = serve(1, 0); open('m1-0/1.retired', 'w').write('2'); say('a retired party ends its link', k.ask(*row) is False); ends(p); open(f, 'wb').write(bytes(len(good))); say('a retire that was cut ends its work', run(B + '/moulin', 'retire', 'm1-0', '1', '2', rp[11], rp[15]).returncode == 0 and not glob.glob('m1-0/*.key') and not glob.glob('m1-0/*.id'))
[run(B + '/moulin', 'retire', x, '1', '2', 'from', '1', rp[11], rp[15]) for x in ('m1-0', 'm[1]*', 'm1-2')]; os.rename('m[1]*', 'm1-1'); say('retired parties hold no key', not glob.glob('m1-*/*.key') + glob.glob('m1-*/*.id') + glob.glob('m1-*/*.link'))
open('m1-2/1.id.bak', 'w'); say('retire tells of a copy that is left', 'copies' in run(B + '/moulin', 'retire', 'm1-2', '1', '2', rp[11], rp[15]).stdout); os.remove('m1-2/1.id.bak')
say('after retire no file holds the share', not any(share in open(x, 'rb').read() for x in glob.glob('m1-*/**', recursive=True) if os.path.isfile(x))); say('the new committee signs, with the coordinator on four threads', signs('key2', L(2, range(4)), OMP_NUM_THREADS='4'))
say('a party that fails in the batch is left out of the next', signs('key2', L(2, [0], pre='export MOULIN_LIFE=0; ') + L(2, [1, 2, 3]), '-', COORD_TRIES='1') and named() == ['late 0'] and 'holders 1 2 3' in last[0])
say('a party without a link is left out', signs('key2', L(2, [0, 1]) + ['2=k2-2=unix:nowhere'] + L(2, [3])) and 'holders 0 1 3' in last[0])
say('a party that never answers costs one wait', signs('key2', L(2, [0, 1]) + ['2=k2-2=cat > /dev/null'] + L(2, [3]), n='3', COORD_WAIT='4000') and 'holders 0 1 3' in last[0])
for what, rule, end in (('silence from message 2 on', 'None if e == 8 else a', []), ('a false share of v', 'flip(a, 0) if e == 8 and inp[1] == 1 else a', ['named 0'])):
    say('three of four sign beside a holder with: ' + what, signs('key2', false(2, 0, rule) + L(2, [1, 2, 3]), '-', '2') and named() == end and last[0].count('holders') == 1)
LOCK = 'flip(a, *[1152 + 64 * g + 5376 * bin(inp[2] % 2 ** g).count(chr(49)) for g in range(6) if inp[2] >> g & 1]) if e == 8 and inp[1] == 2 else a'
say('false encrypted responses: whole ones come by free, and no link ends', signs('key2', false(2, 0, LOCK) + L(2, [1, 2, 3], pre='echo >> dials2; '), '-', '12') and named() == ['named 0'] and last[0].count('holders') == 1 and os.path.getsize('dials2') == 3)
SEED = 'flip(a, 256) if e == 7 and a and inp[32] > 31 else a'      # an entry off the list on reclaimed nonces, which holder 2 lacks
say('a holder that was cut short costs one phase, then the liar is named', signs('key2', L(2, [0, 1]) + false(2, 2, 'sleep(.3) or a if e == 8 and inp[1] == 2 else a') + false(2, 3, SEED), '-', '26') and named() == ['named 3'] and last[0].count('has failed') == 1)
say('a holder that lacks items by lateness is left out as late at a failure', signs('key2', L(2, [0, 1]) + false(2, 2, 'a[:0] if e == 7 else a') + false(2, 3, SEED), '-', '13', COORD_TRIES='2') and 'late 2' in named())
for c, x in ((2, 'a[:-1]'), (15, 'flip(a, 256)'), (17, 'flip(a, 256)'), (18, 'flip(a, 256)')): say('a false message %d of a batch names' % (c + 2), not sign('key2', L(2, range(3)) + false(2, 3, x + ' if e == 6 and c == %d else a' % c), '-') and named() == ['named 3'])
say('a slow holder is waited for beside a liar', signs('key2', false(2, 0, 'flip(a, 0) if e == 8 and inp[1] == 1 else a') + false(2, 1, 'sleep(.5) or a if e == 8 else a') + L(2, [2, 3]), '-') and named() == ['named 0'])
say('a byte changed by the network names nobody', signs('key2', L(2, range(3)) + false(2, 3, 'flip(a, 0) if e == 8 and inp[1] == 1 else a', 'export NETWORK=1; '), '-') and named() == [])
say('a false tag in a batch makes a pair, which is kept', signs('key2', L(2, range(3)) + false(2, 3, 'flip(a, -1) if e == 6 and c == 1 else a'), '-', COORD_STATE='state') and named() == ['pair 2 3']
    and signs('key2', L(2, range(4)), '-', COORD_STATE='state') and last[0].split('holders')[1].split('\n')[0] in (' 0 1 2', ' 0 1 3'))
open('state', 'ab').write(b'x'); say('a damaged state stops the coordinator', not sign('key2', L(2, range(4)), '-', COORD_STATE='state') and 'damaged' in last[0])
say('a long answer ends its link', not sign('key2', L(2, [0, 1]) + false(2, 2, 'bytes(99) if e == 15 else a'), '-') and 'too few' in last[0])
say('one that declines is left out of A, and assists', signs('key2', L(2, [0], POLL + 'false') + L(2, [1, 2, 3]), '-', '3') and named() == ['declined 0'] and last[0].count('declined') == 1)
say('a slow approver steps in for a fast one that falls silent', signs('key2', L(2, [0], 'cat > /dev/null; sleep 2') + L(2, [1, 2]) + false(2, 3, 'None if e == 15 and c == 9 else a'), '-', '10', COORD_WAIT='7000') and named() == [])
say('a yes that turns to silence and no strands one batch', not sign('key2', L(2, [0]) + L(2, [1, 2], 'false') + false(2, 3, 'sleep(5) or bytes(1) if e == 15 and 2 in n else a'), '-', COORD_WAIT='4000', COORD_TRIES='2') and last[0].count('holders') == 1 and named() == ['declined 3'])
say('a lost store is no refusal', signs('key2', L(2, [0], 'cat > /dev/null; [ -e once ] && touch shift; touch once', 'export ' + pre(6) + '; ') + L(2, [1, 2, 3]), '-') and named() == [] and os.path.exists('m2-0/shift')); must('rm -f m2-0/shift m2-0/once m2-0/period')
say('a complaint without a cause makes a pair, and a second one names its sender', not sign('key2', L(2, range(3)) + false(2, 3, 'bytes([1]) if e == 6 and c == 2 else a'), '-') and named() == ['named 3', 'pair 3 1'])
say('a missing clock or source is named', 'MOULIN_CLOCK is not set' in last[0] and 'MOULIN_OUTSIDE is not set' in last[0])
from cryptography.hazmat.primitives.asymmetric import mldsa
def stream(l, lines, g='-', n='99', **env):      # a line, or seconds of a pause; the next line follows the answer; each signature is verified on the message of its line
    [os.remove(x) for x in glob.glob('o[0-9]*')]; p = S.Popen([B + '/coord', 'sign', 'key2', '-', '-', g, n, *l], stdin=S.PIPE, stdout=S.PIPE, stderr=open('err', 'w'), env=dict(os.environ, **env)); o = []
    for x in lines:
        if not isinstance(x, bytes): time.sleep(x); continue
        p.stdin.write(x); p.stdin.flush()
        if x[-1] != 10: p.stdin.close()
        o.append(y := p.stdout.readline().decode().split(' ', 1)[-1].strip())
        if y[:7] == 'signed ': mldsa.MLDSA87PublicKey.from_public_bytes(open('key2', 'rb').read()[64:2656]).verify(open(x.split()[1], 'rb').read(), open(x.split()[0], 'rb').read()); o[-1] = y[7:] == x.split()[1].decode()
    e = ends(p); last[0] = open('err').read() + repr(o); assert e == (o != [True] * len(o)) and len(glob.glob('o[0-9]*')) == o.count(True), last[0]; return o, last[0].count('holders'), named()
def msgs(*m): [open(f's{i}', 'w').write(x) for i, x in enumerate(m)]; return [b's%d o%d\n' % (i, i) for i in range(len(m))]
NO, FEW, BAD = 'case "$(cat)" in no*$MOULIN_INDEX*) false;; esac', 'not signed: fewer than T parties approve', 'not signed: bad line'; x = open('key2', 'rb').read(); open('empty', 'w'); os.mkdir('dir')
bad = [b'', b's1', b's1 ', b' o99', b's1  o99', b's1 o99 o98', b's1\to99', b's1 o99\r', b's1 o\00099', b'none o99', b'empty o99', b'dir o99', b's1 key2', b's1 dir', b's1 dir/', b's1 none/o99', b's1 /o99', b's1 o1', b's1 o97', b's1 o' + b'9' * 200, b's' * 9999 + b' o99']
a = msgs('no123', 'a' * 99, f'test of sharing 2 {x[:64].hex()} {th(2).hex()}\n', 'test', 'b', 'a', 'no012', 'no0123', *map(str, range(21))); n = len(bad)
o, h, y = stream(L(2, range(4), NO, 'echo >> dials; export MOULIN_IDLE=14; '), [a[0], 23, *a[1:9], *[z + b'\n' for z in bad], 23, *a[9:], b's1 o99'], COORD_STATE='o97', COORD_TRIES='1'); one = int(last[0].split(' signatures')[0].split()[-1])
say('stream: five messages on one batch, a test and its prefix among them', o[1:6] == [True] * 5 and one > 4); say('stream: refused messages cost no batch and no finding', o[:1] + o[6:9] == [FEW] * 3 + [True] and one > 5 and y == [])
say('stream: bad lines are told and skipped', o[9:9 + n] + o[-1:] == [BAD] * (n + 1) and open('key2', 'rb').read() == x and not glob.glob('*.tmp')); say('stream: links and batch outlast pauses', os.path.getsize('dials') == 4 and one > 6)
say('stream: a batch that is used up is built anew', o[9 + n:-1] == [True] * 20 and h in (2, 3))
say('stream: a holder stops after the batch, is asked on a new link at a refusal, and is not called', stream(L(2, range(3), NO) + false(2, 3, 'a if e != 15 else None if 2 in n else bytes([c > 1])'), msgs('a', 'b', 'no12', 'c', 'd'), COORD_WAIT='4000') == ([True, True, FEW, True, True], 1, []))
a = msgs('a', 'no12', 'b'); say('stream: links that a refusal spared are made anew later', stream(L(2, range(3), NO) + false(2, 3, 'a if e != 15 else None if 2 in n else bytes([c > 1])'), [*a[:2], 41, a[2]], COORD_WAIT='4000', COORD_LIFE='40')[:2] == ([True, FEW, True], 2))
say('stream: a no in the list costs no batch, and COUNT ends it', stream(L(2, range(3), NO), msgs('a', 'no2', 'no12', 'b'), '0,1,2', '4') == ([True, 'not signed: a party of ASKED says no', FEW, True], 1, []))
say('stream: neither a late nor a withdrawn yes reaches the next message', stream(L(2, [0], 'sleep 2; ' + NO) + L(2, [1], POLL + NO) + L(2, [2, 3], NO), msgs('a', 'no023', 'no013', 'no03')) == ([True, FEW, FEW, True], 1, ['declined 1']))
say('stream: a party that says yes and declines is asked again only after a wait', stream(L(2, [0], POLL + 'false') + L(2, [1, 2, 3]), msgs(*'abcd')) == ([True] * 4, 1, ['declined 0']) and last[0].count('declined') == 1)
x = L(2, [3])[0].replace('exec', '[ -e up ] && exec'); say('stream: an approver outside the batch is asked', stream(L(2, [0], 'cat > /dev/null; touch ../up') + L(2, [1, 2], NO) + [x], msgs('a', 'no12', 'b')) == ([True] * 3, 2, []) and 'holders 0 1 2\n' in last[0])
a = msgs(*'ab'); say('stream: an old batch is dropped in time', stream(L(2, range(3)), [a[0], 2, a[1]], COORD_LIFE='1') == ([True] * 2, 2, []))
say('stream: a party of the list that is away costs the message only', stream(L(2, [0, 1, 3]), a, '0,1,2')[:2] == (['not signed: a party of ASKED is named or away'] * 2, 0) and stream(L(2, range(4)), [], n='0')[1] == 0)
p, k = serve(2, 0, pre='export MOULIN_IDLE=1; '); t = time.time(); say('an idle link ends', p.wait() == 2 and time.time() - t < 9)
parties(8, 3, 1, 3, 5, odd='3 1 5 2'); r8 = open('8.committee', 'rb').read(); [open(f'm8-{i}/8.committee', 'wb').write(r8 if i < 4 else r8[:11] + b'\2' + r8[12:]) for i in range(5)]
say('parties on different committees get no key', run(B + '/coord', 'keygen', '8.committee', 'k8', *L(8, range(5))).returncode != 0 and not glob.glob('m8-*/*.key') and len(glob.glob('m8-*/period')) == 5)
parties(9, 4, 1, 4, 5); must('for d in m9-*; do cp 9.committee $d; done'); run(B + '/coord', 'keygen', '9.committee', 'k9', *L(9, range(5))); parties(10, 2, 1, 3, 3, 'k9'); must('for d in m9-* m10-*; do cp 9.committee 10.committee 9.text 10.text $d; done')
say('a resharing needs T old parties, also above 2f + 1', [run(B + '/coord', 'reshare', 'k9', '10.committee', 'k10', str(m), *L(9, range(m)), *L(10, range(3))).returncode == 0 for m in (3, 4)] == [False, True])
parties(11, 2, 1, 3, 3, 'k9'); x = open('11.committee', 'rb').read(); open('11.committee', 'wb').write(x[:12] + open('m10-0/10.ek', 'rb').read() + x[1580:]); x = open('m10-0/10.id', 'rb').read()[:-64].replace(th(10), th(11)); open('m11-0/11.id', 'wb').write(x + sha(x)); must('for d in m10-* m11-*; do cp 1[01].committee 1[01].text $d; done'); assert out('show', 'm11-0', '11')      # the copy is rewritten for the text
run(B + '/coord', 'reshare', 'k10', '11.committee', 'k11', '3', *L(10, range(3)), *L(11, range(3)))
say('one secret in both committees starts neither leave nor join', [os.path.exists(x) for x in ('m10-0/11.bound', 'm11-0/period', 'm10-1/11.bound', 'm11-1/period')] == [False, False, True, True])
parties(12, 2, 1, 3, 3, 'k9'); must('for d in m9-* m10-* m12-*; do cp 9.committee 12.committee 9.text 12.text $d; done'); run(B + '/coord', 'reshare', 'k9', '12.committee', 'k12', '4', *L(9, range(4)), *L(12, range(3)))
r12 = out('report', 'm12-0', '12').split()[11:16:4]; out('show', 'm10-2', '12'); retire = lambda D, *a: (run(B + '/moulin', 'retire', D, '10', *a).returncode, len(glob.glob(D + '/*.key') + glob.glob(D + '/*.id')))
say('a party that was passed over retires on a report from the committee named', [retire('m10-2', '12', *r12), retire('m10-2', '12', 'from', '12', *r12), retire('m10-2', '12', 'from', '8', *r12), retire('m10-2', '12', 'from', '9', *r12)] == [(2, 2)] * 3 + [(0, 0)])
os.remove(glob.glob('m10-1/*.report')[0]); p, k = serve(10, 1); x = os.path.basename(glob.glob('m10-1/*.key')[0]); say('an unreported key is dropped, and an open link is told', retire('m10-1', '10', 'drop', x) == (2, 0) and k.ask(16) is False and retire('m10-1', '10', 'drop', x) == (0, 0))
x = open('m9-0/period', 'rb').read()
for t in (0.02, 0.05, 0.1, 0.2):
    open('pids', 'w'); q = S.Popen([B + '/coord', 'keygen', '9.committee', 'k3'] + L(9, range(5), pre='echo $$ >> pids; '), stderr=S.DEVNULL)
    while not os.path.getsize('pids'): time.sleep(0.005)
    time.sleep(t); run('kill', '-9', open('pids').read().split()[-1]); q.wait()
say('after kills the committee still signs', x != open('m9-0/period', 'rb').read() and signs('k9', L(9, range(5)), '-', COORD_TRIES='1'))
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
