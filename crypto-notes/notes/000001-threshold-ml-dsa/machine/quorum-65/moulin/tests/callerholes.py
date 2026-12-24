"""callerholes.py BUILD WORK [FROM TO]: holes planted in the calling program of a party and in the printed C of its tests, on the build of ../binary. Each is given to one part of callertest.py: stored shares (F),
links (K) or requests (R), where stubs stand for a ready batch, or to approvers.py (P; B: with a batch) or texts.py (T). A hole is seen if a case fails, breaks or hangs."""
import sys, os, subprocess as S
H = os.path.dirname(os.path.abspath(__file__)); B, W = map(os.path.abspath, sys.argv[1:3]); assert len((H + B).split()) == 1, 'white space in a path'; os.makedirs(W); os.chdir(W); sys.path.insert(0, H); from link import must, ARCH; T = open(H + '/callertest.py').read().replace('__file__', repr(H + '/x')).split('\n')
cut = lambda a, b: T[[a in l for l in T].index(True):[b in l for l in T].index(True)]
head = cut('import sys', 'parties(1, 2, 1'); pre = cut("name = open('key'", 'a zero page') + cut("line = f'test", 'polls: another')
part = dict(F=cut('a zero page', 'the first frame'), K=cut('eks = [', 'an empty APPROVE') + cut('the first frame', 'wait for no approval') + cut("makedirs('fresh')", 'swapped keys'), R=cut('the period rises', "s.bind(f'door") +
  ["for i in range(3): ready[i] = serve(1, i, 'sh ./ok', f'export READY={i} ' + pre(jumps[i][0]) + '; ')[1]; ready[i].ask(2, task, fh)", "open('want', 'wb').write(b'm\\n\\0x')"] + cut('begin follows', 'closerange') + cut('ulimit -s 3000', 'other.committee'))
A = ', '.join(f'uint8_t *{c}, uint64_t {c}n' for c in 'abcdef'); go = lambda e, own: f'void __wrap_moulin_j_{e}(const prog_io *i, void *w, {A}) {{ int x = 0; for (int k = 17; k < 32; k++) x |= c[k]; i->reply(0, d, !x && !d[0] && !d[1] && c[16] & c[16] - 1 && (c[16] >> atoi(getenv("READY")) & 1) == {own}, d, 0); }}\n'
open('stub.c', 'w').write(f'#include "prog.h"\n#include <stdlib.h>\nvoid __real_moulin_j_batche();\nvoid __wrap_moulin_j_batche(void *i, void *w, {A}) {{ __real_moulin_j_batche(i, w, a, an, b, bn, c, cn, d, dn, e, en, f, fn); if (getenv("READY")) *a = 4; }}\n' + go('begin', 1) + go('assist', 0))
S.run([sys.executable, '-B', '-c', '\n'.join(head + cut('parties(1, 2, 1', 'a second link') + cut("say('key gen", 'reports are equal')), B, 'base'], check=True)
holes = [x.split(' @ ') for x in r'''F @  @ 
K @  @ 
R @  @ 
R @ msg[(uint64_t)16 + pub[40] / 8] @ msg[pub[40] / 8]
R @ i < 128; i++) {\n    if (((A[ @ i < 8; i++) {\n    if (((A[
R @ e == 7 ? 16 : 64 @ e == 7 ? 0 : 64
R @ = p_c_same(h, 64, msg + n, 64) @ = 1
R @ m < 65 @ m < 64
R @ p_c_equal(M, M_len, a, n + 259) @ p_c_same(a, n + 259, M, n + 259)
F @ p_c_equal(M, M_len, a, n + 259) @ M_len == n + 259
F @ ok = c_opens_r & c_same_r_2 & c_same_r_3 @ ok = c_same_r_2 & c_same_r_3
R @ p_c_starts(49, 15, msg + (n + 64), m - 64) @ (p_c_starts(49, 15, msg + (n + 64), m - 64) && kind != 3)
R @ p_c_starts(49, 15, msg + (n + 64), m - 64) @ (p_c_starts(49, 15, msg + (n + 64), m - 64) && m > 79)
R @ env("MOULIN_ASK", why[r - 2]) @ env("MOULIN_ASK", "begin")
R @ env("MOULIN_TEXT", hex(x, sheet + S_TEXT, 64)) @ env("MOULIN_TEXT", "")
R @ hold(); int yes @ int yes
R @ int yes = named(d_) && said[1] ? @ int yes = r == 2 || (named(d_) && said[1]) ?
R @ int r = may(ok, in, n, m); expire(0); @ int r = may(ok, in, n, m);
R @ expire(slept()); @ if (slept()) expire(1);
R @ return yes ? r : 0; @ return r;
R @ call(r == 2 ? BEGIN : ASSIST @ call(r > 1 ? BEGIN : ASSIST
R @ in[n + 62] = in[n + 63] = 0, @ in[n + 62] = 0,
R @ n < 32 || @ 
R @ return all && @ return
R @ WIFEXITED(status) && WEXITSTATUS(status) == 0 @ WEXITSTATUS(status) != 1
R @ r = c_opens_r & (c_num_r_2 < now) @ r = c_opens_r
R @ r = c_opens_r & (c_num_r_2 < now) @ r = !c_opens_r || c_num_r_2 < now
R @ there("period") ? 1 + take("period", sheet + S_PERIOD + 8, 72) : 0 @ 0
K @  || pub[44] != 4 @ 
K @ sheet[S_STATE] = p->pub ? p->pub[0] : 0 @ sheet[S_STATE] = 4
K @ pub[42] == 1 && c_same_r == 1 @ pub[42] == 1
K @ memcpy(sheet + S_TAG, p->id, 16) @ memcpy(sheet + S_TAG, h + 2, 16)
K @ order > 7 || @ 
K @ p_c_same(t, 64, inp, inp_len) @ p_c_same(t, 63, inp, 63)
K @ put(sheet + S_COUNT, 8, no) @ put(sheet + S_COUNT, 8, !!no)
K @ || h[1] >= SLOTS @ 
K @ e <= 11 @ e <= 12
K @ m == 0 && 5 <= e @ 5 <= e
K @ used > room_ @ 0
K @ n, m), rest = 1 @ n, m)
K @ || z.st_ino != s.st_ino @ 
K @ || !s.st_nlink @ 
K @ arm(5) @ arm(50)
K @ t[i].n < 8 @ 1
K @ i <= SIGRTMAX @ i <= 31
K @ !write_all(1, r, FP) @ !write_all(1, r, FP + 1)
K @  && g < (uint64_t)h[3] + 192 @ 
K @  && h[3] <= m @ 
K @ g < h[3] && @ 
K @ && h[3] <= least(h) @ 
K @  & (c_least_r <= inp[66]) @ 
K @ inp_len == (uint64_t)68 + inp[67] && @ 
F @ ok += ok * c_equal_r @ ok += ok
F @  & (fp[6636] == pub[40]) @ 
F @ c_same_r_2 & c_fit_r @ c_same_r_2
F @ wipe(hid.said, 64); return r == 1; @ return 1;
F @ s.st_size != FP @ s.st_size > FP
F @ fputs(t, stdout); @ 
F @ || !headed(g.gl_pathv[i]) @ 
F @ || plain(g.gl_pathv[i]) @ 
F @ b > 191 @ b > 190
K @  & c_keys_r & c_apart_r @  & c_apart_r
K @ check(C_VALID, 0, 0, r + HEAD, EK * (c - 6), 0, 0, 0, 0) != 1 @ 0
K @ ok &= any != 0; @ 
K @ v % 4096 < 3329 @ v % 4096 <= 3329
K @  & (v / 4096 < 3329) @ 
K @ b < 24; @ b < 23;
K @ g >= 1 && @ g >= 0 &&
F @ 193 <= g @ 192 <= g
K @ (c_num_r == d) & c_same_r & @ (c_num_r == d) &
K @ ok &= c_fit_r; @ 
F @ p_c_hex(a + (n + 130), 128, text, 64) @ p_c_hex(a + (n + 130), 128, name, 64)
K @ ROOM", 600 @ ROOM", 400
R @ depth = prog_depth; harden(); serve_on @ depth = 2400000; harden(); serve_on
F @ || (me >= 0 && hid.file[FP - 1] != me) @ 
F @ !S_ISCHR(s.st_mode) || @ 
K @ || !fetch(nm(f, d_, 0), hid.file, 64) @ || !fetch(nm(f, d_, 0), hid.file, 64) * 0
K @ !live() || flock(served(d_), LOCK_SH) || !live() || !has_place(d_) @ flock(served(d_), LOCK_SH) || !has_place(d_) * 0
P @  @ 
P @ ok = t[t_len - 1] == 10 @ ok = 1
P @  & (32 <= t[i]) @ 
P @  & (t[i] <= 126) @ 
P @  & (t[i] != 32 || 32 < t[i + 1]) @ 
P @ 32 < t[i + 1] @ 32 != t[i + 1]
P @  <= 401) & c_starts_r @  <= 401)
P @ ok &= c_equal_r ^ 1; @ 
P @ ok = c_equal_r & c_keyed_r & @ ok = c_keyed_r &
P @ ok = k_len == 128 @ ok = 1
P @ ok &= (48 <= x && x <= 57) || (97 <= x && x <= 102); @ 
P @ n % 4 == 0 && n <= 64 @ n % 4 == 0 && n <= 60
P @ ok = p_c_equal(s, s_len, a, l) @ ok = 1
P @ g + 4 * (d % k) @ g
P @ c - 6 == hd[2] @ c - 6 >= hd[2]
P @ ok = c_mine_r & c_same_r @ ok = c_mine_r
P @ p_c_copy(x, 64, th, 64); @ 
P @ c_equal_r ? 1 : 21 @ 1
P @ p[0] = s[4] @ p[0] = s[3]
P @ c_equal_r ? 1 : 21 @ c_equal_r || leave ? 1 : 21
P @ c_equal_r ? 1 : 21 @ c_equal_r || !leave ? 1 : 21
P @ || (e != KEYGEN && !bind_(other, msg + 65)) @ 
P @ (e != LEAVE && !bind_(d_, msg + 1)) || @ 
P @ !ask(ok, "run", sheet[S_ME], msg + 193, l) || @ 
K @ memset(sheet + S_YES, 0, 64); @ 
P @ ok = c_opens_r & c_same_r_2 & c_same_r_3 @ ok = c_opens_r & c_same_r_3
P @ ok = c_opens_r & c_same_r_2 & c_same_r_3 @ ok = c_opens_r & c_same_r_2
P @  || c_same_r == 0 @ 
P @ || sheet[S_ME] >= said[68] @ 
P @ described(d, me >= 0) @ described(d, 0)
P @ , !bind_(d, h)) @ , 0)
P @ if (memcmp(o, r + 64 + PK, 64)) puts @ if (0) puts
P @ , !bind_(d, r + 1)) @ , 0)
P @ described(d, own) @ described(d, 0)
P @ g + 4 * (d % k) @ g + 4 * (k - 1)
P @ t[i].s && strcmp(t[i].s, x) @ 0
P @ int yes = named(d_) && said[1] ? @ int yes = r == 4 || (named(d_) && said[1]) ?
P @ named(d_) && said[1] @ named(d_)
P @ if (ok == 1 && c_same_r == 1) @ if (ok == 1 && (c_same_r == 1 || pub[336] == 3))
P @ p[2] == 1 ? 1 : 20 @ 1
P @ : k & (k2 @ : (k2
P @ leave ? k2 & (k @ leave ? (k
P @ k2 & (k | (p[2] == 1)) @ k2
P @ k & (k2 | (p2[2] == 1)) @ k
P @ <= 401 @ <= 402
P @ <= 401 @ <= 400
P @ w <= 100 @ w <= 101
P @ w <= 100 @ w <= 99
P @ {bound, @ {
P @ ,served, @ ,
P @ ,*.key, @ ,
P @ ,*.link, @ ,
P @ ,*.report} @ }
P @ uint64_t r = 18 @ uint64_t r = 17
P @ if (d > wall() / 1000000000) @ if (0)
P @ if (d > wall() / 1000000000) @ if ((long)d > (long)(wall() / 1000000000))
P @ leave ? other : c_num_r @ c_num_r
P @ leave ? other : c_num_r @ other
P @ d <= c_num_r / 0x3b9aca00 @ 1
P @ if (!live() || flock(served @ if (flock(served
B @  @ 
B @ int yes = named(d_) && said[1] ? @ int yes = r == 2 || (named(d_) && said[1]) ?
B @ p_c_starts(49, 15, msg + (n + 64), m - 64) @ (p_c_starts(49, 15, msg + (n + 64), m - 64) && kind != 3)
B @ p_c_starts(49, 15, msg + (n + 64), m - 64) @ (p_c_starts(49, 15, msg + (n + 64), m - 64) && kind != 2)
B @ ok = c_opens_r & c_same_r_2 & c_same_r_3 @ ok = c_opens_r & c_same_r_2 & (c_same_r_3 || pub[336] == 7)
T @  @ 
T @ c < 134 @ 1
T @ 6 <= c @ 1
T @  && n <= 64 @ '''.split('\n')]
bad = 0; a, b = map(int, sys.argv[3:5] or (0, 999))
for n, (k, old, new) in list(enumerate(holes))[a:b]:
    must(f'rm -rf w b caller; cp -a base w; mkdir b caller; ln -s {B}/glue.o {B}/image.o {B}/names {B}/coord b; cp {H}/../caller/moulin.c {H}/../caller/system.? {H}/../caller/sheet.h caller; cp -r {H}/../gen-caller caller/p'); t = {f: open('caller/' + f).read() for f in ('moulin.c', 'system.c', 'p/prog.c')}
    old, new = (x.replace('{\\n', '{\n') for x in (old, new)); assert not old or sum(x.count(old) for x in t.values()) == 1, old
    for f, x in t.items(): open('caller/' + f, 'w').write(x.replace(old, new))
    must('sed -i "s/bad |= k != CHECKS;//" caller/moulin.c'); S.run(f'gcc -O1 -w -Icaller/p -c {H}/../caller/checks.c -o b/checks.o', shell=True, check=True)
    S.run(f'gcc -std=gnu99 -w -Ib/names -I{H}/../binary/gen/{ARCH} caller/*.c stub.c b/glue.o b/image.o b/checks.o -Wl,--gc-sections,--wrap=moulin_j_batche,--wrap=moulin_j_begin,--wrap=moulin_j_assist -o b/moulin', shell=True, check=True)
    if k in 'PBT':
        must(f'rm -rf p; gcc -std=gnu99 -w -Ib/names -I{H}/../binary/gen/{ARCH} caller/*.c b/glue.o b/image.o b/checks.o -Wl,--gc-sections -o b/moulin')
        o = S.run(['timeout', '200', sys.executable, '-B', *((H + '/approvers.py', 'b', 'p') if k != 'T' else (H + '/texts.py', 'b', 'p', '3000'))], env=dict(os.environ, PRINT=W + '/caller/p', QUICK='1' * (k == 'P')), stdin=S.DEVNULL, capture_output=True, text=True); ok = bool(o.returncode) == bool(old); bad += not ok
        print('ok  ' if ok else 'FAIL', n, k, old or 'control', '|', ([l[5:75] for l in o.stdout.split('\n') if l[:4] == 'FAIL'] + [o.stderr[-60:].strip()])[0], flush=True); continue
    x = '\n'.join(head + ['def say(n, ok): ok or sys.exit(n)'] + pre + part[k]).replace('os.makedirs(W); ', '').replace("HERE + '/../caller", repr(W) + " + '/caller")
    o = S.run(['timeout', '60', sys.executable, '-B', '-c', x, 'b', 'w'], stdin=S.DEVNULL, stdout=S.DEVNULL, stderr=open('err', 'w'), env=dict(os.environ, MOULIN_IDLE='20', MOULIN_LIFE='40')); why = (open('err').read().strip().split('\n') + [''])[-2]
    ok = bool(o.returncode) == bool(old); bad += not ok; print('ok  ' if ok else 'FAIL', n, k, old or 'control', '|', why[:70] if o.returncode == 1 else 'hangs' if o.returncode else '', flush=True)
print(bad, 'not as expected'); sys.exit(bad)
