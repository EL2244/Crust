"""faults.py BUILD WORK: faults of the calling programs: stops, approvals, wipes, clocks, stores, and what the coordinator names."""
import hashlib, sys, os, glob, time, struct, socket, signal, resource, threading, subprocess as S
must = lambda line: S.run('set -e; ' + line, shell=True, check=True)
B, W = os.path.abspath(sys.argv[1]), sys.argv[2]; os.makedirs(W); os.chdir(W); os.environ.update(MOULIN_UNLOCKED='1', MOULIN_IDLE='600'); threading.excepthook = lambda a: 0; res = []; out = ['']; ALL = 'cat > /dev/null'
run = lambda *a: S.run(a, stdout=S.PIPE, stderr=S.STDOUT, text=True)
def say(n, ok, x=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', n, x, flush=True)
def place(d, N):
    for i in range(N): os.makedirs(f'm{d}-{i}'); must(f'cp {d}.text m{d}-{i}'); run(B + '/moulin', 'make', f'm{d}-{i}', str(d), str(i))
    open(f'{d}.committee', 'wb').write(S.run([B + '/moulin', 'committee', str(d), '3', '1'] + [f'm{d}-{i}/{d}.ek' for i in range(N)], capture_output=True).stdout)
serve = lambda d, i, ok=ALL, pre='': f"{pre}exec {B}/moulin serve m{d}-{i} - '{ok}' 2> /dev/null"
L = lambda d, r, ok=ALL: [f'{i}=' + serve(d, i, ok) for i in r]
def coord(*a): o = run(B + '/coord', *a); out[0] = o.stdout.strip().replace('\n', '; '); return o.returncode
named = lambda: [x for x in out[0].split('; ') if x.split(' ')[0] in ('cheater', 'dispute', 'silent', 'shut') or 'place' in x]
frame = lambda e, x=b'', m=b'', slot=0, d=1, other=0: struct.pack('<BBQQII', e, slot, d, other, len(x), len(m)) + x + m
def asker(i, o):
    def ask(x):      # None: the link has ended
        try: i.write(x); i.flush(); h = o.read(4); return bytearray(o.read(struct.unpack('<I', h)[0])) if len(h) == 4 else None
        except OSError: return None
    return ask
def party(*a): p = S.Popen(serve(*a), shell=True, stdin=S.PIPE, stdout=S.PIPE); p.ask = asker(p.stdin, p.stdout); return p
def link(i, ask, hook=None):
    """a link that outlasts runs of the coordinator; hook(entry, count since the start, frame, ask) gives the answer"""
    k = socket.socket(socket.AF_UNIX); name = 's%d' % len(glob.glob('s[0-9]*')); k.bind(name); k.listen()
    def go():
        while True:
            c = k.accept()[0]; f = c.makefile('rwb'); n = {}
            while len(h := f.read(26)) == 26:
                x = h + f.read(sum(struct.unpack('<II', h[18:]))); n = {} if 1 <= h[0] <= 4 else n; n[h[0]] = n.get(h[0], 0) + 1; a = hook(h[0], n[h[0]], x, ask) if hook else ask(x)
                if a is None: break
                f.write(struct.pack('<I', len(a)) + a); f.flush()
            f.close(); c.close()
    threading.Thread(target=go, daemon=True).start(); return [f'{i}=unix:{name}']
def false(d, i, e, k, at):      # each k-th answer to the entry e has a bit changed at these places
    def hook(e_, n, x, ask):
        a = ask(x)
        for t in at if e_ == e and n % k == 0 and a else (): a[t] ^= 1
        return a
    return link(i, party(d, i).ask, hook)
open('shim.c', 'w').write('''#define _GNU_SOURCE
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/syscall.h>
static char *P[99]; static size_t N[99]; static int n; static int env(const char *k) { return getenv(k) ? atoi(getenv(k)) : 0; }
static void scan(void) { long d = 0; for (int i = 0; i < n; i++) for (size_t k = 0; k < N[i]; k++) d += !!P[i][k]; if (n) dprintf(9, "%ld\\n", d); }
void *mmap(void *a, size_t l, int p, int f, int fd, off_t o) { if (n + 1 == env("FAIL")) { scan(); return MAP_FAILED; } N[n] = l; return P[n++] = (char *)syscall(SYS_mmap, a, l, p, f, fd, o); }
int munmap(void *a, size_t l) { for (int i = 0; i < n; i++) if (P[i] == a) N[i] = 0; int r = syscall(SYS_munmap, a, l); if (env("CUT")) scan(), raise(SIGTERM); return r; }
void _exit(int s) { scan(); for (;;) syscall(SYS_exit_group, s); }
ssize_t getrandom(void *p, size_t n, unsigned f) { if (!env("SAME")) return syscall(SYS_getrandom, p, n, f); for (size_t i = 0; i < n; i++) ((char *)p)[i] = 7; return n; }
int clock_gettime(clockid_t c, struct timespec *t) { int r = syscall(SYS_clock_gettime, c, t); if (c == CLOCK_REALTIME && !access("shift", F_OK)) t->tv_sec += env("SHIFT"); return r; }
''')
must('gcc -w -shared -fPIC shim.c -o shim.so'); shim = lambda x: f'exec 9> dirty; {x} LD_PRELOAD={os.path.abspath("shim.so")} '
for d in 0, 1, 2, 3, 4, 9: open(f'./{d}.text', 'w').write(f'owner test\nuse test\nfamily 1\nnumber {d}\n')
place(1, 7); place(2, 5); place(3, 5); must('for d in m*-*; do cp *.committee *.text $d; done'); assert coord('keygen', '1.committee', 'key', *L(1, range(7))) == 0; fp = open('key', 'rb').read(); open('msg', 'w').write('m'); open('empty', 'w')
mark = run(B + '/moulin', 'show', 'm1-0', '1').stdout.split(None, 8)[8].strip(); K, M = (32, 2, 3), 5; task = fp[:64] + bytes(K + (M,)) + bytes(range(M))
sign = lambda l, m='msg', n=1: coord('sign', 'key', m, 'sig', *map(str, K), str(n), *l) == 0
# stops
def deaf(): signal.signal(15, signal.SIG_IGN); signal.pthread_sigmask(signal.SIG_BLOCK, [15])
for what, sig, pre in (('SIGTERM', 15, None), ('SIGKILL', 9, None), ('SIGTERM that the starter ignores', 15, deaf)):
    p = S.Popen([B + '/moulin', 'serve', 'm1-0', 'unix:sock', ALL + '; touch asked'], stderr=S.DEVNULL, preexec_fn=pre); k = socket.socket(socket.AF_UNIX)
    while k.connect_ex('sock') and p.poll() is None: time.sleep(0.05)
    f = k.makefile('rwb'); ask = asker(f, f); up = len(ask(frame(2, task, slot=1))) == 64; p.send_signal(sig)
    try: p.wait(9)
    except S.TimeoutExpired: up = False
    a = ask(frame(1)); say('links end with the listener: ' + what, up and a is None and not os.path.exists('m1-0/asked'))
    if what == 'SIGTERM': say('a link that was open at the stop signs nothing', not sign(link(0, ask) + L(1, range(1, M))), out[0])
    p.kill(); p.wait(); k.shutdown(2); must('rm -f sock m1-0/asked')
# approvals, stores
begun = []; bare = lambda e, n, x, ask: ask(x) if e != 7 else (a := ask(x[:22] + bytes(4) + x[26:-1]), begun.append(len(a)))[0]      # begin without its message
sign(sum((link(i, party(1, i, 'true').ask, bare) for i in range(3)), []) + L(1, range(3, M))); say('the empty message passes no APPROVE that reads nothing', begun == [0, 0, 0], str(begun))
say('nor does the coordinator start a batch for it', not sign(L(1, range(M), 'true'), 'empty') and 'batch' not in out[0], out[0])
stale = []
def again(e, n, x, ask):
    if e == 7 and n == 1: stale.extend(c for c in range(32, 64) if ask(frame(7, struct.pack('<HH', c, 1028), b'm')))
    return ask(x)
l = sum((link(i, party(1, i, ALL + '; if flock -n lock true; then touch free; fi').ask, again) for i in range(M)), []); got = [sign(l, n=2), sign(l)]
say('control: a second batch in the same slot takes no item of the first', not stale and any(got), out[0]); say('approvals of messages hold the lock', any(got) and not glob.glob('m1-*/free'))
p = party(2, 0, ALL + '; exec ' + sys.executable + ' -c "import os, sys, time; os.closerange(3, 999); os.mkdir(sys.argv[1]); time.sleep(5)" asked'); p.stdin.write(frame(1, d=2)); p.stdin.flush()
while not os.path.exists('m2-0/asked'): time.sleep(0.05)
p.terminate(); p.wait(); say('an APPROVE that is cut keeps the lock to its end', run('flock', '-n', 'm2-0/lock', 'true').returncode and not run('flock', '-w', '60', 'm2-0/lock', 'true').returncode)
p = S.Popen([B + '/moulin', 'serve', 'm2-0', '-', ALL], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL, preexec_fn=lambda: signal.signal(signal.SIGCHLD, signal.SIG_IGN)); say('approvals count if the starter ignores SIGCHLD', asker(p.stdin, p.stdout)(frame(1, d=2)))
open('big', 'wb').write(bytes(200000)); q = [party(1, 0, 'mkdir heard; sleep 2; cat | wc -c > got'), party(1, 1, ALL, 'ulimit -f 99; ')]
def cut0(e, n, x, ask):      # the link is cut while APPROVE waits on a long message
    if e != 7: return ask(x)
    q[0].stdin.write(x); q[0].stdin.flush()
    while not os.path.exists('m1-0/heard'): time.sleep(0.05)
    q[0].terminate(); q.append(q[1].ask(x))
sign(link(0, q[0].ask, cut0) + link(1, q[1].ask, lambda e, n, x, ask: ask(x) if e != 7 else b'') + L(1, range(2, M)), 'big')
while not os.path.exists('m1-0/got') or not os.path.getsize('m1-0/got'): time.sleep(0.05)
say('an APPROVE that is cut reads the whole message', open('m1-0/got').read().strip() == '200000', open('m1-0/got').read().strip()); say('control: a limit on files signs or ends by the handler', q[2] or q[1].wait() >= 0)
# wipes
dirty = lambda: [int(x) for x in open('dirty').read().split()]
for what, x, fr in (('control: no memory for the first part of a store', 'FAIL=4', ((2, 1), (2, 0))), ('no memory for the second part', 'FAIL=5', ((2, 1), (2, 0))), ('a signal while a process ends', 'CUT=1', ((2, 1), (2, 0), (12, 0)))):
    p = party(1, 0, ALL, shim(x)); [p.ask(frame(e, task, slot=s)) for e, s in fr]
    say(what + ': all is wiped', p.wait() == 2 and len(dirty()) == 2 and dirty()[0] > 1000 and dirty()[1] == 0, 'status %d, bytes %s' % (p.returncode, dirty()))
p = party(1, 0); p.ask(frame(2, task)); x = int(open(f'/proc/{p.pid}/statm').read().split()[0]) * os.sysconf('SC_PAGE_SIZE') + 300000; resource.prlimit(p.pid, resource.RLIMIT_AS, (x, x))
a = p.ask(frame(6, b'x')); p.stdin.close(); say('a call needs no new stack', a == b'' and p.wait() == 0, 'status %d' % p.wait())
# coins, clocks
open('plain', 'wb').write(os.urandom(9999)); os.mkfifo('pipe'); w = os.open('pipe', os.O_RDWR); os.write(w, os.urandom(9999))
for x in ('plain', 'pipe', '/dev/urandom'): a = party(1, 0, ALL, f'MOULIN_OUTSIDE={os.path.abspath(x)} ').ask(frame(2, task)); say('control: a device is read' if x[0] == '/' else f'no outside coins from a {x} file', bool(a) == (x[0] == '/'))
def made(x): os.makedirs(D := 'o%d' % len(glob.glob('o[0-9]*'))); must(f'cp 1.text {D}'); S.run(shim('SAME=1 ' + x) + f'{B}/moulin make {D} 1 0', shell=True, check=False); y = open(D + '/1.id', 'rb').read(); return y[:64], y[2368:2432]      # of ek and the hedge
a = [made(x) for x in ('', '', 'MOULIN_OUTSIDE=/dev/urandom')]; say('control: its bytes enter both halves of the coins', a[0] == a[1] and a[0][0] != a[2][0] and a[0][1] != a[2][1])
def jump(e, n, x, ask):
    if e == 5: open('m2-0/shift', 'w')
    return ask(x)
for d in (3, 0): c = coord('keygen', '2.committee', 'k', *link(0, party(2, 0, ALL, shim(f'SHIFT={d}')).ask, jump), *L(2, range(1, 5))); os.remove('m2-0/shift'); say('a clock that leaves the boot clock behind ends a run' if d else 'control: no jump', bool(c) == bool(d), out[0])
def twice(e, n, x, ask):
    if e == 7 and n == 1: ask(x); os.remove('m1-0/shift')
    return ask(x)
say('an expiry seen at an approval stays', not sign(link(0, party(1, 0, ALL + '; [ -e once ] || touch once shift', shim('SHIFT=4000')).ask, twice) + L(1, range(1, M))) and os.path.exists('m1-0/once') and ' 0 phases' in out[0], out[0])
# the coordinator
rows = [45 * g for g in range(12)]      # the rows of signers 0 and 1 in message 3
say('false terms in the rows of others name nobody', not sign(L(1, [0, 1]) + false(1, 2, 8, 2, rows) + L(1, range(3, M))) and ' 0 signatures' in out[0] and not named(), out[0])
end = 18; junk = lambda e, n, x, ask: (a := ask(x), {'65 chained': b'\4', '44 chained': b'\x63'}[mark] if (e, n) == (6, end + 1) else None if e == 12 else a)[1]
sign(false(1, 0, 6, end, [-1]) + link(1, party(1, 1).ask, junk) + L(1, range(2, M))); say('a complaint on the last reply is read', 'dispute 2 0' in named(), out[0])
say('so is a false answer (by folder: on itself, a helper, a stranger), also if its link then ends', sorted(named()) == ['cheater 1', 'dispute 2 0'])
for k, m in ((K, M - 1), ((6, 2, 3), 5), ((32, 1, 3), 5), ((32, 3, 3), 5), ((32, 2, 2), 5), ((32, 2, 6), 5), ((32, 0, 3), 5)): coord('sign', 'key', 'msg', 'sig', *map(str, k), '1', *L(1, range(m))); say('a task that parties refuse names nobody', not named() and 'refuse' in out[0], out[0])
os.environ['COORD_TRIES'] = '3'; open('sig', 'w'); cut = lambda e, n, x, ask: None if e == 11 and (os.path.getsize('sig') or x[27] < 6 and n > 2) else ask(x)
sign(false(1, 0, 6, 1, [-1]) + link(1, party(1, 1).ask, cut) + L(1, range(2, 6)), n=9); del os.environ['COORD_TRIES']; say('the next set is large enough for a batch', 'dispute' in out[0] and ('link has failed' in out[0] or 'signatures' in out[0]), out[0])
say('a signature outlasts a link that ends at free', 'link has failed' in out[0] and os.path.getsize('sig'))
say('a false tag in a key run names nobody', coord('keygen', '2.committee', 'k', *L(2, range(4)), *false(2, 4, 6, 1, [-1])) and not named(), out[0])
say('nor do too few links', coord('keygen', '2.committee', 'k', *L(2, range(4))) and 'links' in out[0], out[0])
for k in (26, 27): say('a missing or false report is shown', coord('keygen', '2.committee', 'k', *L(2, range(4)), *false(2, 4, 6, k, [-1])) == 3, out[0])
mute = lambda e, n, x, ask: (ask(x), b'')[(e, n) == (6, 26)]; must('rm -f m2-*/*.key m2-*/*.report'); coord('keygen', '2.committee', 'k', *L(2, range(4)), *link(4, party(2, 4).ask, mute))
say('no second key generation once stored shares stand', len(glob.glob('m2-0/*.key')) == 1, out[0]); must('rm -f m2-*/*.key')
c = coord('reshare', 'key', '2.committee', 'k', '3', *L(1, range(3)), *L(2, range(4)), *false(2, 4, 6, 5, [-1, -33, -65])); n = len(glob.glob('m2-*/*.report')), len(glob.glob('m2-*/*.key'))
say('control: one new party leaves two reports on five stored shares', n == (2, 5), str(n)); say('the coordinator shows it', c == 3, out[0])
for T, why in ((5, 'round 2'), (3, 'refuse')): open('bad', 'wb').write(fp[:-4] + bytes([T, 2]) + fp[-2:]); coord('sign', 'bad', 'msg', 'sig', '32', '2', '5', '1', *L(1, range(7))); say('a false degree in KEY names nobody', why in out[0] and not named(), out[0])
say('hash shows the head of KEY', '1 T 3 f 1 N 7 name ' + fp[:64].hex() in run(B + '/moulin', 'hash', 'key').stdout)
# tests of sharings (D9): parties 0 and 4 of committee 2 have a report
text = lambda d, k: b'test of sharing %d %s %s\n' % (d, open(k, 'rb').read()[:64].hex().encode(), hashlib.sha3_512(open(f'{d}.text', 'rb').read()).hexdigest().encode()); open('test', 'wb').write(text(2, 'k')); open('sig', 'w').write('x'); took = []
def tries(i):
    def hook(e, n, x, ask):
        if e == 7: took.extend((i, t) for t, m in enumerate((text(1, 'key'), text(2, 'key'), text(1, 'k'), text(2, 'k') + b'x', text(2, 'k')[:-1], text(2, 'k'))) if ask(x[:22] + struct.pack('<I', len(m)) + x[26:-len(text(2, 'k'))] + m))
        return ask(x)
    return hook
coord('sign', 'k', 'test', 'sig', *map(str, K), '1', *sum((link(i, party(2, i).ask, tries(i)) for i in (0, 1)), []), *L(2, range(2, M))); say('the test text is taken on its own reported stored share only', took == [(0, 5)], str(took)); say('a run without a signature keeps OUT', os.path.getsize('sig'))
r = open('2.committee', 'rb').read(); ek = open('m1-0/1.ek', 'rb').read(); n = len(ek); open('m1-0/4.committee', 'wb').write(b'\4' + r[1:-2 * n] + ek + r[-n:]); open('m2-0/0.committee', 'wb').write(b'\0' + r[1:]); x = fp[:64] + bytes([0, 0, 0, 3, 0, 1, 2]) + fp[64:-12]
say('no secret serves both committees', [bool(party(1, 0).ask(frame(3, x, other=d))) for d in (4, 2)] == [False, True] == [bool(party(2, 0).ask(frame(4, x, d=2, other=d))) for d in (0, 1)])
retire = lambda D, *a: (run(B + '/moulin', 'retire', D, D[1], *a).returncode, len(glob.glob(D + '/*.key') + glob.glob(D + '/*.id'))); own = lambda D: os.path.basename(glob.glob(D + '/*.key')[0])
say('a reported key is not dropped', retire('m2-0', '1', 'drop', own('m2-0')) == (2, 2)); say('control: an unreported one is', retire('m2-1', '1', 'drop', own('m2-1')) == (0, 0))
assert coord('reshare', 'key', '3.committee', 'k3', '3', *L(1, range(3)), *L(3, range(5))) == 0; r2, r3 = (run(B + '/moulin', 'report', f'm{d}-{4}', str(d)).stdout.split()[9:14:4] for d in (2, 3)); [run(B + '/moulin', 'show', D, d) for D in ('m2-2', 'm3-0') for d in '123']
say('a party that was passed over retires on a report from the committee named', [retire('m2-2', '3', *r3), retire('m2-2', '3', 'from', '1', *r2), retire('m2-2', '3', 'from', '1', *r3)] == [(2, 2), (2, 2), (0, 0)])
say('control: none retires toward a lower number or its own', retire('m3-0', '2', 'from', '1', *r2) == (2, 2) == retire('m3-0', '3', 'from', '1', *r3))
open('m1-0/1.id.bak', 'w'); open('m1-1/1.0.key~', 'w'); say('retire erases and fails if a copy is left', [retire(f'm1-{i}', '3', *r3) for i in range(3)] == [(2, 0), (2, 0), (0, 0)])
open('m1-3/9.committee', 'wb').write(b'\t' + r[1:8] + b'\5' + r[9:]); e = ['m1-0/1.ek']; say('show and committee warn of N - f < T; 129 keys are refused', 'can stop' in run(B + '/moulin', 'show', 'm1-3', '9').stdout and
    b'can stop' in S.run([B + '/moulin', 'committee', '9', '3', '1'] + 3 * e, capture_output=True).stderr and not S.run([B + '/moulin', 'committee', '9', '3', '1'] + 129 * e, capture_output=True).stdout)
print('%d of %d as expected' % (sum(res), len(res)), flush=True); os._exit(not all(res))
