"""cuts.py BUILD WORK: what moulin leaves on its stacks when a call is cut, files that cannot be looked up, and stored shares that are damaged, missing or do not open."""
import sys, os, glob, time, subprocess as S
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from link import must, Link, text
B, W = os.path.abspath(sys.argv[1]), sys.argv[2]; os.makedirs(W); os.chdir(W); os.environ.update(MOULIN_UNLOCKED='1', MOULIN_IDLE='600', COORD_TRIES='0', COORD_WAIT='90000'); res = []
run = lambda *a: S.run(a, stdout=S.PIPE, stderr=S.STDOUT, text=True); moulin = lambda *a: run(B + '/moulin', *a)
def say(n, ok, x=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', n, x, flush=True)
# For each pair "frame since the start, signal" in PLAN the shim forks, and the clone is cut at its reply (0: no memory for it) or, for -1, by SIGTERM after some ms of work. Lines: e bytes left on the stack and on that of the handler, pieces of the secret store; s status.
open('shim.c', 'w').write(r'''#define _GNU_SOURCE
#include <dlfcn.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
extern void *__libc_stack_end; static char *alt, *sec, nd[300020], *p, *q, v; static size_t an, i; static int no, copy, g, n, T[1 << 18]; static long a, b, c;
#define U(x) *(unsigned long *)(x)
#define H(x) ((x) * 0x9e3779b97f4a7c15ul >> 46)
__attribute__((constructor)) static void init(void) { unsetenv("LD_PRELOAD"); }
void *mmap(void *x, size_t l, int r, int f, int d, off_t o) { return sec = (char *)syscall(SYS_mmap, x, l, r, f, d, o); }
int sigaltstack(const stack_t *s, stack_t *o) { alt = s->ss_sp; an = s->ss_size; return syscall(SYS_sigaltstack, s, o); }
int madvise(void *x, size_t n, int how) { return how == MADV_WIPEONFORK ? 0 : syscall(SYS_madvise, x, n, how); }
void _exit(int s) { q = __builtin_frame_address(0); for (i = 0; i < an; i++) b += alt[i] && (alt + i < q - 64 || alt + i >= (char *)__builtin_dwarf_cfa());      /* but for this frame */
  for (p = (char *)__libc_stack_end - 16; (long)(p + 8) % 4096 || !mincore(p + 8 - 4096, 4096, (void *)&v); p -= 8) { a += 8 * !!U(p); i = T[H(~U(p))]; c += i && U(nd + i) == ~U(p) && U(nd + i + 8) == ~U(p + 8) && U(p) != U(p + 4); }
  if (copy || !*getenv("PLAN")) dprintf(9, "e %ld %ld %ld\n", a, b, c);
  for (;;) syscall(SYS_exit_group, s); }
__attribute__((destructor)) static void last(void) { _exit(0); }
ssize_t read(int f, void *x, size_t n) { if (f > 2 && getenv("SLIP")) alt = x, an = n; ssize_t r = syscall(SYS_read, f, x, n); if (!f && r == 26) no = *(char *)x && *(char *)x < 5 ? 1 : no + !!no; return r; }
ssize_t write(int f, const void *x, size_t n) { if (copy && f == 1) syscall(SYS_exit_group, 99); return syscall(SYS_write, f, x, n); }
void *realloc(void *x, size_t n) { if (copy && g > 0) raise(g); return copy && !g ? 0 : ((void *(*)(void *, size_t))dlsym(RTLD_NEXT, "realloc"))(x, n); }
int clock_gettime(clockid_t k, struct timespec *t) { static char *s; int st; if (!s) s = getenv("PLAN");
  while (!copy && no && no == atoi(s)) { strtol(s, &s, 10); g = strtol(s, &s, 10); n++;
    for (i = 300000; i--;) { nd[i] = ~sec[i]; if (i % 4 == 0 && ~U(nd + i) >> 32) T[H(U(nd + i))] = i; }      /* complements, so that the shim leaves no piece itself */
    if ((c = fork())) { waitpid(c, &st, WUNTRACED); kill(c, 9 * WIFSTOPPED(st)); c = 0; dprintf(9, "s %d %d\n", g, st); if (!*s) syscall(SYS_exit_group, 0); continue; }
    struct sigevent e = {.sigev_signo = 15}; struct itimerspec w = {{0, 0}, {0, 1000000 * (2 + n % 7 * (no == 13 || no == 15 ? 45 : 1))}}; timer_t m; copy = 1;
    if (g < 0) timer_create(CLOCK_PROCESS_CPUTIME_ID, &e, &m), timer_settime(m, 0, &w, 0); }
  return syscall(SYS_clock_gettime, k, t); }
''')
must('gcc -w -O1 -fno-omit-frame-pointer -shared -fPIC shim.c -o shim.so -ldl -lrt')
L = lambda d, r, pre='': [f"{i}=k{d}-{i}={pre}exec {B}/moulin serve m{d}-{i} {d} hub - 'cat > /dev/null' 2> /dev/null" for i in r]
for d in 1, 2, 3, 7, 8, 9:      # 2 joins, 3 starts key generations
    if d == 2: must('for d in m*-*; do cp 1.committee $d; done'); assert run(B + '/coord', 'keygen', '1.committee', 'key', *L(1, range(5))).returncode == 0
    open(f'{d}.text', 'w').write(text(d, '3 1 5 3', moulin('hash', 'key').stdout.split()[-1] if d == 2 else '-'))
    if d > 3: continue
    for i in range(5): os.makedirs(f'm{d}-{i}'); must(f'cp {d}.text m{d}-{i}'); moulin('make', f'm{d}-{i}', str(d), str(i)); moulin('link', f'm{d}-{i}', str(d), 'hub'); must(f'cp m{d}-{i}/{d}.hub.link k{d}-{i}')
    open(f'{d}.committee', 'wb').write(S.run([B + '/moulin', 'committee', str(d), '3', '1', '3'] + [f'm{d}-{i}/{d}.ek' for i in range(5)], capture_output=True).stdout)
must('for d in m*-*; do cp *.committee [123].text $d; done; echo m > msg')
K = ['0,1,2']
def link(d, ok='cat > /dev/null'): p = S.Popen([B + '/moulin', 'serve', f'm{d}-0', str(d), 'hub', '-', ok], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL); return p, Link(f'k{d}-0', d, 0, p.stdout, p.stdin, False)
shim = lambda plan: f'exec 9> left; PLAN="{" ".join("%s %d" % x for x in plan)}" LD_PRELOAD={os.path.abspath("shim.so")} '
def cut(d, plan, *a):      # {signal: [(status, left on the stack, on that of the handler, pieces)]} of the clones that were cut
    open('left', 'w'); p = S.Popen([B + '/coord', *a, *L(d, [0], shim(plan).replace('9>', '9>>')), *L(d, range(1, 5))], stdout=S.DEVNULL, stderr=S.DEVNULL)
    while p.poll() is None and open('left').read().count('s') < len(plan): time.sleep(0.1)
    p.kill(); p.wait()      # the coordinator would wait for the party that has ended
    got, e = {}, (-1, -1, -1)
    for w in map(str.split, open('left')):
        if w[0] == 'e': e = tuple(map(int, w[1:]))
        else: got.setdefault(int(w[1]), []).extend([(int(w[2]),) + e] * (w[2] != str(99 << 8))); e = (-1, -1, -1)
    return got
clean = lambda x, s=0: x and set(x) == {((128 + s if s in (4, 5, 6, 7, 8, 11, 31) else 2) << 8, 0, 0, 0)}
x = cut(1, [(at, -1) for at in os.environ.get('AT', '2 3 5 7 9 11 13 15 17').split() for _ in range(7)], 'sign', 'key', 'msg', 'sig', *K, '1')[-1]
say('SIGTERM in a call leaves nothing on the stacks', len(x) > 9 and clean(x), '%d cuts, %d with pieces of the secret store, at most %d and %d bytes' % (len(x), sum(y[3] > 0 for y in x), max(y[1] for y in x), max(y[2] for y in x)))
sigs = [s for s in range(1, 65) if s not in (9, 17, 19, 23, 28, 32, 33)]; g = cut(3, [(2, s) for s in sigs + [0]], 'keygen', '3.committee', 'k'); say('nor does another signal', all(clean(g[s], s) for s in sigs), str([s for s in sigs if not clean(g[s], s)]))
say('nor a call without memory for its reply', clean(g[0]), str(g[0]))
def ends(a, c=0, pre=''): x = os.system(shim([]).replace(';', '; exec 9> >(cat >&9);' + pre, 1).join(["bash -c '", f"{B}/moulin {a} < msg > /dev/null 2> /dev/zero; c=$?; exec 9>&-; wait; exit $c'"])) >> 8, open('left').read(); say(f'nor the end of {pre}{a[:7]}', x == (c, 'e 0 0 0\n' * (c < 128)), str(x))
for a in 'make . 7 0', 'show m1-0 1', 'report m1-0 1', 'link . 7 hub', 'public m1-0 ' + glob.glob('m1-0/*.key')[0][5:], 'serve m1-0 1 hub - true': ends(a)
ends('make . 8 0', 2, 'ulimit -f 2;'); say('a short stack is told', 'stack is short' in run('bash', '-c', f'ulimit -s 999; {B}/moulin serve m1-0 1 hub - true < msg > /dev/null').stdout)
# safe: the test reads what the program leaves, whatever its status
os.system(shim([]) + f'SLIP=1 {B}/moulin hash m1-0/1.id 2> /dev/null'); say('hash wipes a secret that it was given by a slip', open('left').read().split()[2] == '0')
say('control: a limit on files is told', 'too large' in run('bash', '-c', f'ulimit -f 2; {B}/moulin make . 9 0').stdout)
say('output that is lost fails', os.system(f'{B}/moulin report m1-0 1 > /dev/full') == 2 << 8)
p, k = link(1); k.ask(16); p.send_signal(23); p.send_signal(28); say('control: SIGURG and SIGWINCH end nothing', k.ask(16) == b''); p.terminate()
# files
def starts(D):
    try: p, k = link(3); k.ask(16); a = k.ask(1); p.stdin.close()
    except BrokenPipeError: return 2, False
    return p.wait(), bool(a)
say('control: a party starts', starts('m3-0') == (0, True))
for f in 'period', '3.retired': must(f'cd m3-0; rm -f period; ln -s none {f}'); say(f'no start if {f} is a link', starts('m3-0') == (2, False)); os.remove('m3-0/' + f)
os.mkfifo('m3-0/3.x.tmp'); say('control: a pipe among the files ends the link', starts('m3-0') == (2, False)); os.remove('m3-0/3.x.tmp')
assert run(B + '/coord', 'reshare', 'key', '2.committee', 'key2', '3', *L(1, range(3)), *L(2, range(5))).returncode == 0
key = {f[:4]: f for f in glob.glob('m*/*.key')}.get; r = moulin('report', 'm2-0', '2').stdout.split()[11:16:4]; [moulin('show', f'm1-{i}', '2') for i in range(5)]; line = moulin('report', 'm1-0', '1').stdout
retire = lambda D, *a: (moulin('retire', D, '1', '2', *a).returncode, os.path.exists(D + '/1.id'), os.path.exists(D + '/1.retired')); KEPT = (2, True, False)
report = lambda D: (lambda p: (p.returncode, p.stdout))(S.run([B + '/moulin', 'report', D, '1'], capture_output=True, text=True)); f = key('m1-1'); b = open(f, 'rb').read(); Z = '1.%s.' % ('0' * 128)
for what, y in ('OTHER ', open(key('m1-2'), 'rb').read()), ('DAMAGED ', b[:-99] + bytes([b[-99] ^ 1]) + b[-98:]): open(f, 'wb').write(y); say('report says ' + what, report('m1-1') == (2, what + line))
say('a damaged key file with its report is not dropped', retire('m1-1', 'drop', f[5:]) == KEPT)
must('rm -f ' + f); say('report lists a missing key file', report('m1-1') == (2, 'MISSING %s\n' % f[5:])); say('it stops retire', retire('m1-1', *r) == KEPT)
open('m1-2/' + Z + 'report', 'w'); say('also beside another key', report('m1-2') == (2, line + 'MISSING ' + Z + 'key\n') and retire('m1-2', *r) == KEPT)
must(f'cp {key("m1-2")} m1-2/{Z}key'); say('so does a file under another name', retire('m1-2', *r) == KEPT)
open(key('m2-1'), 'wb').write(b); say('report says OTHER of another name', moulin('report', 'm2-1', '2').stdout[:11] == 'OTHER join ')
f = key('m1-3'); os.rename(f, 'aside'); os.symlink('../aside', f); say('report says UNREAD', report('m1-3') == (2, 'UNREAD ' + line)); os.remove(f[:-3] + 'report'); say('control: a key file that does not open is not dropped', 'does not open' in moulin('retire', 'm1-3', '1', '2', 'drop', f[5:]).stdout and retire('m1-3', 'drop', f[5:]) == KEPT)
f = key('m1-0')[:-3] + 'report'; os.rename(f, 'report'); os.symlink('none', f); say('a report that is a link is shown', report('m1-0')[1].startswith('FOREIGN ')); say('nor one whose report is a link', retire('m1-0', 'drop', key('m1-0')[5:]) == KEPT); os.rename('report', f)
os.mkdir('m1-0/1.x.tmp'); say('a file that cannot be erased stops retire at the start', retire('m1-0', *r) == KEPT and glob.glob('m1-0/*.key'))
must(f'cp {key("m1-4")} m1-4/1.copy.key'); ends('retire m1-4 1 2 ' + ' '.join(r)); say('control: a whole party retires, also twice', retire('m1-4', *r) == (0, False, True)); say('control: it reports nothing', report('m1-4') == (2, ''))
open('m1-2/1.retired', 'w').write('2'); say('nor does a party whose retire was cut', report('m1-2') == (2, '') and 'has begun' in moulin('report', 'm1-2', '1').stdout); open(f'm1-2/{Z}key', 'w')
say('its whole files are tested again', retire('m1-2', r[0], '0' * 128) == (2, True, True)); os.symlink('none', 'm1-2/1.z.key'); say('so are those that do not open', retire('m1-2', *r) == (2, True, True) and len(glob.glob('m1-2/*.key')) == 3); os.remove('m1-2/1.z.key')
say('control: damaged ones are not', retire('m1-2', *r) == (0, False, True))
print('%d of %d as expected' % (sum(res), len(res)), flush=True); sys.exit(not all(res))
