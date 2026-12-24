"""many.py BUILD WORK: long texts at 85 of 128: show, key generation through the calling programs, reports, polls on the test, two starts of a resharing."""
import sys, os, subprocess as S, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from link import must, Link, sha, text, shown
B, W = os.path.abspath(sys.argv[1]), sys.argv[2]; os.makedirs(W); os.chdir(W); os.environ.update(MOULIN_UNLOCKED='1', COORD_WAIT='120000', COORD_SLOW='300000', MOULIN_IDLE='600'); N = 128
run = lambda *a: S.run(a, capture_output=True); who = lambda c: [(c + '%d ' % i + 'x' * 99)[:96 - len(str(i)) + 3] for i in range(N)]; SZ = ', '.join(['85 42 128 85'] * 16)
def parties(d, key, c):
    t = text(d, SZ, key, owner='o' * 394, use='u' * 396, family='f' * 393, who=who(c))
    for i in range(N): os.makedirs(f'm{d}-{i}'); open(f'm{d}-{i}/{d}.text', 'w').write(t); assert not run(B + '/moulin', 'make', f'm{d}-{i}', str(d), str(i)).returncode; run(B + '/moulin', 'link', f'm{d}-{i}', str(d), 'hub')
    r = run(B + '/moulin', 'committee', str(d), '85', '42', '85', *[f'm{d}-{i}/{d}.ek' for i in range(N)]).stdout; [open(f'm{d}-{i}/{d}.committee', 'wb').write(r) for i in range(N)]; return t
def ask(d, i, *c, **k):
    p = S.Popen([B + '/moulin', 'serve', f'm{d}-{i}', str(d), 'hub', '-', 'cat > /dev/null'], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL); a = Link(f'm{d}-{i}/{d}.hub.link', d, i, p.stdout, p.stdin).ask(*c, **k); p.stdin.close(); assert p.wait() == 0; return a
res = []; say = lambda n, ok: res.append(ok) or print('ok  ' if ok else 'FAIL', n, flush=True)
t = parties(1, '-', 'a'); say('one line at 128 parties, text of %d bytes' % len(t), {run(B + '/moulin', 'show', f'm1-{i}', '1').stdout.split()[9].decode() for i in range(N)} == {shown(1, 'm1-0')})
t0 = time.time(); o = run(B + '/coord', 'keygen', 'm1-0/1.committee', 'key', *[f"{i}=m1-{i}/1.hub.link=exec {B}/moulin serve m1-{i} 1 hub - 'cat > /dev/null' 2> /dev/null" for i in range(N)]); say('key generation at 85 of 128, %d s' % (time.time() - t0), o.returncode == 0)
say('128 equal reports', len({run(B + '/moulin', 'report', f'm1-{i}', '1').stdout for i in range(N)}) == 1); k = open('key', 'rb').read()
poll = lambda i, m: ask(1, i, 15, k[:64] + bytes(16) + sha(k[:-1]), sha(b'\0\0' + m) + m); m = f'test of sharing 1 {k[:64].hex()} '.encode()
say('the test is taken on the own text only', [poll(i, m + sha(x.encode()).hex().encode() + b'\n') for i in (0, 127) for x in (t, t + 'x')] == [b'\1', b'\0'] * 2)
parties(2, run(B + '/moulin', 'hash', 'key').stdout.strip().decode(), 'b'); must('cp m2-0/2.committee m2-0/2.text m1-127; cp m1-0/1.committee m1-0/1.text m2-127'); x = k[:64] + bytes([0, 0, 0, 128, *range(128)]) + k[64:-13]
say('leave and join start, 128 to 128', bool(ask(1, 127, 3, x, sha(k[:-1]), other=2)) and bool(ask(2, 127, 4, x, other=1)))
sys.exit(not all(res))
