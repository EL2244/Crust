"""stream.py BUILD WORK [grace cut lift nay queue slow]: waits for late answers, decliners and cut returns with false parties."""
import sys, os, time, glob, subprocess as S
def wait(x, s):
    t = time.time()
    while not os.path.exists(x) and time.time() - t < 4: time.sleep(.01)
    time.sleep(s)
def rule(who, e, inp, a):      # 4 is honest behind a slow network; 6 keeps a cut phase open; 5 and 6 lie on items that 4 lacks
    if e == 7 and who > 4 and a and max(inp[32:-2:2]) > 31 and not inp[0] >> 4 & 1: return a[:448] + bytes([a[448] ^ 1]) + a[449:]
    p = inp[0] if e in (8, 11) else 99; k = 9 if e == 11 else inp[1] if p < 10 else 0
    if (who, k) == (5, 9): open(f'free{p}', 'w')
    if (who, k) == (6, 1): wait(f'free{p}', .05)
    if (who, k) in ((6, 2), (6, 9)): open(f'late{p}', 'w'); time.sleep(.15 * (k == 2))
    if (who, k) == (4, 1): wait(f'late{p}', .03)
    return a
if __name__ == '__main__':
    H, B = os.path.dirname(os.path.abspath(__file__)), os.path.abspath(sys.argv[1]); os.makedirs(sys.argv[2]); os.chdir(sys.argv[2]); os.environ.update(MOULIN_UNLOCKED='1'); res = []; sys.path.insert(0, H); from link import text
    run = lambda *a: S.run(a, capture_output=True).stdout
    L = lambda r, ok='cat > /dev/null', pre='exec ': [f"{i}=m{i}/1.hub.link={pre}{B}/moulin serve m{i} 1 hub - '{ok}' 2> /dev/null" for i in r]
    F = lambda i, x, ok='cat > /dev/null', pre='': L([i], ok, f'{pre}exec {sys.executable} {H}/link.py m{i}/1.hub.link 1 {i} "{x}" ')
    def play(name, T, f, b, N, links, ms, asked, good, **env):
        if len(sys.argv) > 3 and name not in sys.argv[3:]: return
        os.mkdir(name); os.chdir(name)
        for i in range(N): os.mkdir(f'm{i}'); open(f'm{i}/1.text', 'w').write(text(1, f'{T} {f} {N} {b}')); run(B + '/moulin', 'make', f'm{i}', '1', str(i)); run(B + '/moulin', 'link', f'm{i}', '1', 'hub')
        r = run(B + '/moulin', 'committee', '1', str(T), str(f), str(b), *[f'm{i}/1.ek' for i in range(N)]); [open(d + '/1.committee', 'wb').write(r) for d in glob.glob('m*') + ['.']]
        run(B + '/coord', 'keygen', '1.committee', 'key', *L(range(N))); [open(x, 'w').write(x) for x in ms]
        o = S.run([B + '/coord', 'sign', 'key', '-', '-', asked, '99', *links], input=''.join(f'{x} o{x}\n' for x in ms), stdout=S.PIPE, stderr=S.STDOUT, text=True, env=dict(os.environ, **env)).stdout
        res.append(ok := good(o) and o.count(' signed o') == len(ms)); print('ok  ' if ok else 'FAIL', name, ' | '.join(o.split('\n')), flush=True); os.chdir('..')
    R = lambda i: f"__import__('stream').rule({i}, e, inp, a)"; ONE = "__import__('os').path.exists('oa')"
    first = lambda: open('calls').read().split('7.9')[1].split()      # the calls at holder 0 in the first phase
    play('grace', 2, 1, 2, 6, F(0, "open('calls', 'a').write('%d.%d ' % (e, inp[1] if e == 8 else 9)) and a") + L(range(1, 4)) + F(4, 'sleep(5 * (e == 7 and c == 1)) or a') + F(5, 'sleep(7 * (e == 7 and c == 1)) or a'),
         'a', '0,4,5', lambda o: first()[0] == '8.1', COORD_GRACE='3000', COORD_WAIT='20000')      # two late answers within one grace period make one wave, which needs no call 8.0 to unseal
    play('cut', 3, 2, 3, 7, L(range(4)) + F(4, R(4), pre='export NETWORK=1; ') + F(5, R(5)) + F(6, R(6)), 'abcdefghijkl', '-', lambda o: 'late 4' not in o and 'has failed' in o, COORD_GRACE='400', COORD_WAIT='10000')
    play('lift', 2, 1, 3, 4, L(range(3)) + F(3, f'sleep(4.6) or a if e == 15 and 2 in n and {ONE} else a', '[ $MOULIN_ASK = poll ] && cat > /dev/null'), 'abc', '-', lambda o: o.count('declined') == 1 and 'late 3' in o, COORD_WAIT='2000')
    play('nay', 2, 1, 2, 4, L([0], 'x=$(cat); [ $MOULIN_ASK$x != begina ]') + L([1, 2]) + F(3, f'flip(a, 256) if e == 7 and a and {ONE} else a'), 'ab', '0,1,2', lambda o: 'named 3' in o and o.count('holders') == 1)
    play('queue', 2, 1, 2, 4, L(range(2)) + F(2, 'sleep(1.8) or a if e in (7, 8, 11, 15) else a', pre='export NETWORK=1; ') + F(3, 'flip(a, 256) if e == 7 and a and max(inp[32:-2:2]) > 31 and not inp[0] & 4 else sleep(.3 * (e in (7, 8))) or a'),
         'abcdefghijkl', '-', lambda o: 'late 2' not in o.split('\nbatch')[0] and 'has failed' in o, COORD_WAIT='2000')      # 2 is slow but in time; its calls queue
    open('slow.c', 'w').write('int renameat(), sleep(), access(); int rename(const char *a, const char *b) { if (b[2] == 111 && !access("lied", 0)) sleep(3); return renameat(-100, a, -100, b); }'); run('gcc', '-w', '-shared', '-fPIC', 'slow.c', '-o', 'slow.so')
    play('slow', 2, 1, 2, 4, L(range(2)) + F(2, 'sleep(.5) or a if e == 8 and inp[1] == 2 else a', pre='export NETWORK=1; ') + F(3, "open('lied', 'w') and flip(a, 256) if e == 7 and a and max(inp[32:-2:2]) > 31 and not inp[0] & 4 else a"),
         'abcdefghijklmno', '-', lambda o: 'late' not in o and 'has failed' in o, COORD_WAIT='2000', LD_PRELOAD=os.path.abspath('slow.so'))      # after the failure the coordinator writes slowly
    sys.exit(not all(res))
