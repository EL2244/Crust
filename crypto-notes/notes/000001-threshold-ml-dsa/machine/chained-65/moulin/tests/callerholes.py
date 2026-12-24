"""callerholes.py BUILD WORK [FROM TO]: holes planted in the calling program of a party, on the build of ../caller. A hole is seen if callertest.py or faults.py fails, breaks or hangs.
The tests that the program takes from ../gen-caller are compared with a reference by kit/caller/checks.py."""
import sys, os, subprocess as S
must = lambda line: S.run('set -e; ' + line, shell=True, check=True)
H = os.path.dirname(os.path.abspath(__file__)); B, W = map(os.path.abspath, sys.argv[1:3]); os.makedirs(W); os.chdir(W); T = open(H + '/../caller/moulin.c').read()
holes = [x.split(' @ ') for x in r''' @ 
!ask(ok, "run", msg[1], msg + 258, l) || @ 
memset(sheet + S_YES, 0, 64); @ 
env("MOULIN_HASH", hex(a, msg + 194, 64)) @ env("MOULIN_HASH", hex(a, msg + 66, 64))
there("period") ? 1 + take("period", sheet + S_PERIOD + 8, 72) : 0 @ 0
put(per, 8, p->wall = c) @ put(per, 8, (p->wall = c) / 2)
there(nm("retired", d, 0)) || foreign @ foreign
 || foreign(".", d) @ 
named(p->d) && said[1] && @ 
named(p->d) && said[1] && @ named(p->d) &&
 && ask(ok, k, p->me, M, m) @ 
0, 0, 0, 0) != 2) return 0; @ 0, 0, 0, 0) == 99) return 0;
memcpy(sheet + S_NAME, p->name, 64); @ 
memcpy(sheet + S_PK, p->pk, PK); @ 
memcpy(sheet + S_TEXT, p->th, 64); @ 
env("MOULIN_SIGNERS", (const char *)p->who) @ env("MOULIN_SIGNERS", "0")
sheet[S_STATE] = p->pub ? p->pub[0] : 0 @ sheet[S_STATE] = 4
(old(P + i) || woke @ (woke
old(P + i) || woke || @ old(P + i) ||
 || !live(P[i].d) @ 
if (P[i].pub && old(P + i)) end(P + i); @ ;
in[n] = in[n + 1] = 0, @ in[n] = 0, in[n + 1] = 1,
wipe(hid.said, 64); return r == 1; @ return 1;
described(d, own, own) @ described(d, 0, own)
described(d, own, own) @ described(d, own, 0)
described(d, 0, own) @ described(d, 0, 0)
, !bind_(d, r + 1)) @ , 0)
check(C_VALID, 0, 0, r + HEAD, EK * (c - 5), 0, 0, 0, 0) != 1 @ 0'''.split('\n')]
bad = 0; a, b = map(int, sys.argv[3:5] or (0, 999)); assert holes[a:b], 'no hole is chosen'
for n, (old, new) in list(enumerate(holes))[a:b]:
    assert not old or T.count(old) == 1, old
    must('rm -rf b c f; mkdir b'); os.symlink(B + '/coord', 'b/coord'); open('b/moulin.c', 'w').write(T.replace(old, new))
    S.run(['gcc', '-std=gnu99', '-O2', '-w', f'-I{H}/../caller', f'-I{H}/../gen/c', 'b/moulin.c', f'{H}/../caller/system.c', f'{B}/glue.o', f'{B}/checks.o', '-o', 'b/moulin'], check=True); why = ''
    for t in ('callertest', 'faults'):
        p = S.Popen(['timeout', '2400', sys.executable, '-B', f'{H}/{t}.py', 'b', t[0]], stdin=S.DEVNULL, stdout=S.PIPE, stderr=S.DEVNULL, text=True, start_new_session=True)
        why = next((l[5:75].strip() for l in p.stdout if l[:4] == 'FAIL'), '')
        if why: os.killpg(p.pid, 9)
        if p.wait(): why = why or 'breaks or hangs'; break
    ok = bool(why) == bool(old); bad += not ok; print('ok  ' if ok else 'FAIL', n, old or 'control', '|', why, flush=True)
print(bad, 'not as expected'); sys.exit(bad)
