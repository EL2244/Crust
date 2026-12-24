"""approvers.py BUILD WORK: texts that name owner, use and operators. A play is True if the calling program lets it pass: attacks and slips must stop, controls pass.
APPROVE says yes to all, unless a play says otherwise. QUICK=1: no batch."""
import sys, os, glob, shutil, time, socket, struct, threading, subprocess as S
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from link import must, Link, held, sha, text, shown
NEW, W = map(os.path.abspath, sys.argv[1:3]); os.environ.update(MOULIN_UNLOCKED='1', COORD_TRIES='1', COORD_WAIT='30000')
SZ, YES, Z = '2 1 3 3', 'cat > /dev/null', '0' * 128; rd = lambda f: open(f, 'rb').read()
def wr(f, x): open(f, 'wb').write(x if isinstance(x, bytes) else x.encode())
def play(B):
    os.makedirs(W); os.chdir(W); R = {}; mark = Link.mark
    ends = set()      # a crash is no refusal
    def moulin(*a): p = S.run([B + '/moulin', *map(str, a)], capture_output=True, text=True, stdin=S.DEVNULL); ends.add(p.returncode); return p
    ok = lambda *a, **k: moulin(*a, **k).returncode == 0
    def parties(n, d, *t, head='2 1 3'):      # folders n0, n1, n2, each with its text, and one description of a committee
        for i in range(3): os.makedirs(f'{n}{i}'); wr(f'{n}{i}/{d}.text', t[i % len(t)]); assert ok('make', f'{n}{i}', d, i) and ok('link', f'{n}{i}', d, 'hub')
        r = S.run([B + '/moulin', 'committee', str(d), *head.split(), *[f'{n}{i}/{d}.ek' for i in range(3)]], capture_output=True).stdout; [wr(f'{n}{i}/{d}.committee', r) for i in range(3)]
    def give(a, d, n): [shutil.copy(f'{a}/{d}.{x}', D) for D in glob.glob(n) for x in ('committee', 'text')]
    L = lambda n, d, ap=YES: [f"{i}={n}{i}/{d}.hub.link=ulimit -s 8192; exec {B}/moulin serve {n}{i} {d} hub - '{ap}' 2> /dev/null" for i in range(3)]
    coord = lambda *a: S.run(['timeout', '-k', '5', '300', B + '/coord', *a], capture_output=True).returncode == 0
    keygen = lambda n, d, ap=YES: any(coord('keygen', f'{n}0/{d}.committee', n + '.key', *L(n, d, ap)) for _ in range(2))
    def ask(D, d, *c, ap=YES, mid=lambda l: 0, env=None, **k):
        p = S.Popen([B + '/moulin', 'serve', D, str(d), 'hub', '-', ap], stdin=S.PIPE, stdout=S.PIPE, stderr=open('err', 'w'), env=env); l = Link(f'{D}/{d}.hub.link', d, int(D[-1]), p.stdout, p.stdin, False); l.mark = mark
        a = l.ask(16) == b'' and [mid(l), l.ask(*c, **k)][1]; p.stdin.close(); ends.add(p.wait()); return a
    move = lambda D, d, e, key, other, **k: bool(ask(D, d, e, rd(key)[:64] + bytes([0, 0, 0, 3, 0, 1, 2]) + rd(key)[64:-13], sha(rd(key)[:-1]) * (e == 3), other=other, **k))      # leave 3, join 4
    test = lambda d, key, t: f'test of sharing {d} {rd(key)[:64].hex()}' + (' ' + sha(t.encode()).hex()) + '\n'
    poll = lambda D, d, key, m, **k: ask(D, d, 15, rd(key)[:64] + bytes([7]) + bytes(15) + sha(rd(key)[:-1]), sha(b'\0\0' + m.encode()) + m.encode(), **k) == b'\1'
    line = lambda D, d: moulin('show', D, d).stdout; report = lambda D, d: moulin('report', D, d).stdout; hash_ = lambda D, d: line(D, d).split()[-3]
    class swap:      # another content of a file (None: no file) for the time of a play
        def __init__(s, f, x): s.f, s.x = f, x
        def __enter__(s): s.y = rd(s.f); os.remove(s.f); s.x is None or wr(s.f, s.x)
        def __exit__(s, *a): wr(s.f, s.y)
    def copy(a): shutil.rmtree('c' + a[-1], True); shutil.copytree(a, 'c' + a[-1]); return 'c' + a[-1]
    # forms
    t = text(1, SZ); n = [0]; now = int(time.time())
    def make(x, i=0, d=1):
        n[0] += 1; D = f'f{n[0]}'; os.mkdir(D)
        if x is not None: wr(D + '/t', x); os.rename(D + '/t', f'{D}/{d}.text') if i >= 0 else os.symlink('t', D + '/1.text')
        return ok('make', D, d, max(i, 0)) or bool(glob.glob(D + '/*.id') + glob.glob(D + '/*.ek'))
    R['control: make, long lines, 16 sizes, 128 approvers'] = all([make(t), make(t, 2), make(t.replace('p1', 'p' * 98)), make(t.replace('use u', 'use ' + 'u' * 396)), make(text(1, ', '.join(['85 42 128 85'] * 16))), make(text(1, f'2 1 4 3, {SZ}, 2 1 5 3')), make(text(now, SZ), 0, now), make(text(1, '85 42 128 85'), 127), make(text(1, SZ, 'a' * 128))])
    R['make at a number above the time'] = make(text(now + 999, SZ), 0, now + 999); R['also for a resharing'] = make(text(2 ** 64 - 1, SZ, 'a' * 128), 0, 2 ** 64 - 1); R['make on a head alone'] = make('owner o\nuse u\n'); R['make without a text'] = make(None); R['make on an empty text'] = make(''); R['make on a link'] = make(t, -1); R['make at an index without a approver'] = make(t, 3)
    for a, b in (('owner o\n', ''), ('use u\n', ''), ('use u', 'use'), ('use u', 'use '), ('use u', 'use  u'), ('use u', 'use u '), ('use u', ' use u'), ('use u', 'Use u'), ('use u', 'useful'), ('use u', 'use u\r'), ('use u', 'use\tu'), ('use u', 'use \x1b[8mu'), ('use u', 'use u\0x'), ('use u', 'use \x7f'),
            ('p1', 'p\u0430'), ('p1', 'p0'), ('p1', 'p' * 99), ('p0', 'p' * 99), ('use u', 'use ' + 'u' * 397), ('1 p1\n', ''), ('1 p1', '01 p1'), ('1 p1', '1'), ('1 p1\n2 p2', '2 p2\n1 p1'), ('2 p2\n', ''), ('p2\n', 'p2'), ('p2\n', 'p2\nx'), ('p2\n', 'p2\n\n'), ('p2\n', 'p2\n3 p3\n'), ('p2\n', 'p2\nnote x\n'), ('owner o\nuse u', 'use u\nowner o'),
            ('number 1', 'number 2'), ('number 1', 'number 01'), ('number 1', 'number 1 2'), ('number 1', 'number 18446744073709551617'), ('family 1\n', ''), ('key -\n', ''), ('key -', 'key --'), ('key -', 'key ' + 'a' * 127), ('key -', 'key ' + 'A' * 128), ('key -', 'key ' + 'a' * 129), ('key -', 'key ' + 'a' * 128 + 'x'), (SZ, '384 42 128 85, ' + SZ),
            (SZ, '2 1 3'), (SZ, '02 1 3 3'), (SZ, '+2 1 3 3'), (SZ, '258 1 3 3'), (SZ, '2 1 259 3'), (SZ, '2 65 3 3'), (SZ, '2 -1 3 3'), (SZ, '1 1 3 3'), (SZ, '2 0 3 1'), (SZ, '2 1 3 4'), (SZ, '2 1 4 3'), (SZ, SZ + ','), (SZ, SZ + ' 3'), (SZ, SZ + '0'), (SZ, SZ + ',' + SZ), (SZ, SZ + '; ' + SZ),
            (SZ, '1 1 3 3, ' + SZ), (SZ, SZ + ', 2 1 4 3'), (SZ, ', '.join([SZ] * 17)), ('p2\n', 'p2\n' + 'x\n' * 200), ('p2\n', 'p2\n' + 'x' * 40000)):
        R['make on %r (%d, %r) for %r' % (b[:30], len(b), b[-1:], a)] = make(t.replace(a, b))
    # a key for Y, taken for A: the key of A stands at the place of Y
    tA, tY = text(1, SZ, owner='A', who=['A', 'B', 'C']), text(1, SZ, owner='Y', who=['Y', 'B', 'C'])
    for n_, x, y in (('s', tA, tY), ('u', text(1, SZ, use='trial'), text(1, SZ, use='live')), ('v', text(1, SZ, who=['A', 'B', 'C']), text(1, SZ, who=['Y', 'B', 'C'])), ('w', text(1, SZ), text(1, SZ, family='2'))):
        parties(n_, 1, x, y, y); w = {'s': 'owner', 'u': 'use', 'v': 'approver', 'w': 'family'}[n_]; R[f'another {w}: equal lines'] = line(n_ + '0', 1) == line(n_ + '1', 1) != ''
        wr(n_ + '0/allowed', f'keygen 1 0 - {hash_(n_ + "1", 1)} {Z} {Z} {mark.decode()}\n'); R[f'another {w}: a start on the line heard'] = bool(ask(n_ + '0', 1, 1, ap='cmp -s - allowed'))
    R['control: approvals that compare nothing pass a split key generation'] = keygen('s', 1)
    R['split: equal reports'] = report('s0', 1) == report('s1', 1) != ''
    R['split: all take one test'] = any(all(poll(f's{i}', 1, 's.key', test(1, 's.key', x)) for i in range(3)) for x in (tA, tY))
    wr('msg', test(1, 's.key', tY)); R['split: the test is signed'] = coord('sign', 's.key', 'msg', 'sig', '1,2', '1', *L('s', 1))
    f = glob.glob('s0/*.report')[0]
    with swap(f, rd(f.replace('s0', 's1'))): R['a report of another text has the mark'] = report('s0', 1).endswith(mark.decode() + '\n'); R['and serves the test'] = poll('s0', 1, 's.key', test(1, 's.key', tA))
    with swap(f, rd(f.replace('s0', 's1'))), swap('s0/1.text', tY): R['also with its text put in'] = poll('s0', 1, 's.key', test(1, 's.key', tA))
    # one party, one text
    t1 = text(1, SZ); parties('a', 1, t1); other = text(1, SZ, use='other')
    for w, x in (('another text', other), ('no text', None)):
        with swap('a0/1.text', x): R[f'show under {w}, before a committee is bound'] = ok('show', D := copy('a0'), 1) or os.path.exists(D + '/1.bound'); R[f'report binds under {w}'] = ok('report', D := copy('a0'), 1) or os.path.exists(D + '/1.bound'); R[f'key generation under {w}'] = bool(ask(copy('a0'), 1, 1))
    with swap('a0/1.committee', rd('s0/1.committee')): moulin('report', D := copy('a0'), 1); R['report binds a committee without the own key'] = os.path.exists(D + '/1.bound')
    r = rd('a0/1.committee')
    for w, h in (('T', (3, 193, 3, 3)), ('b', (2, 193, 3, 2))):
        with swap('a0/1.committee', r[:8] + bytes(h) + r[12:]): R[f'show with another {w} than the text'] = ok('show', copy('a0'), 1); R[f'key generation with another {w}'] = bool(ask(copy('a0'), 1, 1))
    D = copy('a0'); [os.rename(f'{D}/1.{x}', f'{D}/5.{x}') for x in ('id', 'hub.link')]; wr(D + '/5.committee', b'\5' + r[1:]); wr(D + '/5.text', text(5, SZ))
    R['a secret under another number is shown'] = ok('show', D, 5); R['and starts a key generation'] = bool(ask(D, 5, 1))
    os.mkdir('none'); give('a0', 1, 'none'); R['control: a line without a party, equal to that of Python'] = line('none', 1) == 'NO PARTY ' + line('a0', 1) and (hash_('a0', 1) == shown(1, 'a0'))
    with swap('none/1.text', other): R['a bound number is shown under another text'] = ok('show', 'none', 1)
    wr('other', other); D = copy('a1'); a = ask(D, 1, 1, ap=YES + '; cp ../other 1.text'); R['control: a text changed in the approval is not read'] = bool(a); R['show after it'] = ok('show', D, 1)
    R['control: key generation, reports with the hash of the text, own party'] = keygen('a', 1) and report('a0', 1) == report('a2', 1) != '' and (report('a0', 1).split()[20:22] == ['text', sha(t1.encode()).hex()] and 'party 2 p2\n' in moulin('show', 'a2', 1).stderr)
    m = test(1, 'a.key', t1); R['control: the test is taken'] = poll('a0', 1, 'a.key', m); R['a test without the text'] = poll('a0', 1, 'a.key', ' '.join(m.split()[:5]) + '\n'); R['a test of another text'] = poll('a0', 1, 'a.key', test(1, 'a.key', other))
    with swap('a0/1.text', other): R['report under another text'] = ok('report', 'a0', 1); R['a test of the text that was put in'] = poll('a0', 1, 'a.key', test(1, 'a.key', other))
    for f in ('a0/1.text', 'a0/1.committee'):
        with swap(f, None): R['a test without ' + f] = poll('a0', 1, 'a.key', m)
    f = glob.glob('a0/*.report')[0]; x = bytes(64) + rd(f)[64:-64]
    with swap(f, x + sha(x)): R['a test on a report of another name'] = poll('a0', 1, 'a.key', m)
    R['APPROVE does not learn the text'] = any(ask('a0', 1, *c, ap=YES + '; [ "$MOULIN_TEXT" != ' + sha(t1.encode()).hex() + ' ]') not in (None, b'\0') for c in ((1,), (15, rd('a.key')[:64] + bytes(16) + sha(rd('a.key')[:-1]), sha(b'\0\0m') + b'm')))
    for x in (y := ('key', 'bound', 'link', 'report', 'served')): D = copy('a1'); must(f'cd {D}; rm -f 1.id ' + ' '.join('*.' + z for z in y if z != x)); wr(D + '/1.text', other); R['a used party is made again for another text, beside its ' + x] = ok('make', D, 1, 1)
    D = copy('u1'); e = rd(D + '/1.ek'); must(f'cd {D}; rm -f 1.id 1.bound *.link 1.served; touch 1.text.last 1.new.committee 1.approve.log'); R['control: a make that was cut gives a new key'] = ok('make', D, 1, 1) and e != rd(D + '/1.ek') and not ok('show', D, 1)
    batch = 2, rd('a.key')[:64] + bytes([32, 1, 3, 3, 0, 1, 2]), sha(rd('a.key')[:-1]); R['control: a poll'] = poll('a0', 1, 'a.key', 'm')
    for w, x in (('another text', other), ('no text', None)):
        with swap('a0/1.text', x): R['a yes at a poll under ' + w] = poll('a0', 1, 'a.key', 'm'); R['control: a batch starts under ' + w] = bool(ask('a0', 1, *batch))
    D = copy('a1'); k = glob.glob(D + '/*.key')[0]; ask(D, 1, *batch, mid=lambda l: [l.ask(*batch) for _ in range(9)] and wr(k, rd(k)[:-1] + bytes([rd(k)[-1] ^ 1])), env=dict(os.environ, MOULIN_ROOM='1')); R['frames mute the log'] = b'damaged' not in rd('err')
    D = copy('a1'); x = rd(D + '/1.id')[:-64].replace(sha(t1.encode()), sha(other.encode())); R['a start after the secret was rewritten for another text, on an open link'] = bool(ask(D, 1, 1, mid=lambda l: wr(D + '/1.id', x + sha(x))))
    D = copy('a1'); os.truncate(D + '/1.id', 99); wr(D + '/1.text', other); R['report under another text, with a damaged secret'] = ok('report', D, 1)
    D = copy('a1'); ask(D, 1, 1, mid=lambda l: [l.ask(3, batch[1], batch[2], other=99) for _ in range(9)] and os.remove(D + '/1.text')); R['a lost text is not told after false alarms'] = rd('err').count(b'own committee or text') != 1
    if not os.environ.get('QUICK'):      # requests on a ready batch
        ready, used, threading.excepthook = {}, [0] * 3, lambda a: None      # links break when the coordinator is stopped
        def hold(i, c):
            p = S.Popen([B + '/moulin', 'serve', f'a{i}', '1', 'hub', '-', YES], stdin=S.PIPE, stdout=S.PIPE, stderr=S.DEVNULL); l = Link(f'a{i}/1.hub.link', 1, i, p.stdout, p.stdin, False); l.mark = mark; l.ask(16)
            ready.update({i: l}) if held(f'a{i}/1.hub.link', 1, i, c, l) else p.stdin.close()
        for i in range(3): s = socket.socket(socket.AF_UNIX); s.bind(f'chal{i}'); s.listen(); [threading.Thread(target=lambda i=i, s=s: hold(i, s.accept()[0]), daemon=True).start() for _ in range(2)]
        wr('msg', 'm'); q = S.Popen([B + '/coord', 'sign', 'a.key', 'msg', 'no', '-', '1'] + [f'{i}=a{i}/1.hub.link=unix:chal{i}' for i in range(3)], stderr=S.DEVNULL)
        while len(ready) < 3 and q.poll() is None: time.sleep(0.1)
        q.kill(); q.wait()
        def req(x, A): a = ready[0].ask(7, bytes([7]) + bytes(15) + bytes([A]) + bytes(15) + struct.pack('<HH', used[0], 1024 + used[0]), sha(b'\0\0' + x.encode()) + x.encode()); used[0] += bool(a); return bool(a)
        x = rd(f)[:-192] + rd(glob.glob('s1/*.report')[0])[-192:-128] + rd(f)[-128:-64]
        for w, A in (('begin', 3), ('assist', 6)):
            R[f'control: {w} on a message and on the test'] = req('m', A) and req(m, A); R[w + ' on a test without the text'] = req(' '.join(m.split()[:5]) + '\n', A); R[w + ' on a test of another text'] = req(test(1, 'a.key', other), A)
            with swap(f, x + sha(x)): R[w + ' on a test with a report of another text'] = req(m, A)
            for v, y in (('another text', other), ('no text', None)):
                with swap('a0/1.text', y): R['control: ' * (A == 6) + f'{w} on a message under {v}'] = req('m', A); R[f'{w} on the test under {v}'] = req(m, A)
        [l.w.close() for l in ready.values()]
    # resharing
    h1 = moulin('hash', 'a.key').stdout.strip(); parties('z', 1, text(1, SZ, who='z')); assert keygen('z', 1); t2 = text(2, SZ, h1, who='q'); parties('b', 2, t2); give('a0', 1, 'b?')
    R['key generation on parties made for a resharing'] = bool(ask(copy('b0'), 2, 1))
    D = copy('b0'); give('z0', 1, D); R['join of the key of a false old committee'] = move(D, 2, 4, 'z.key', 1); D = copy('z0'); give('b0', 2, D); R['leave of another key'] = move(D, 1, 3, 'z.key', 2)
    wr('b0/allowed', f'join 2 1 {rd("a.key")[:64].hex()} {hash_("b0", 2)} {hash_("a0", 1)} {h1} {mark.decode()}\n'); R['control: join on the lines heard'] = move(copy('b0'), 2, 4, 'a.key', 1, ap='cmp -s - allowed')
    D = copy('b0'); wr(D + '/1.text', text(1, SZ, who='z')); R['join on them with false approvers of the old committee'] = move(D, 2, 4, 'a.key', 1, ap='cmp -s - allowed')
    for w, x in (('a new key', text(2, SZ)), ('another owner', text(2, SZ, h1, owner='x')), ('another use', text(2, SZ, h1, use='x')), ('another family', text(2, SZ, h1, family='x')), ('other sizes', text(2, SZ + ', ' + SZ, h1))):
        must('rm -rf e?'); parties('e', 2, x); give('a0', 1, 'e?'); R['join under a text for ' + w] = move('e0', 2, 4, 'a.key', 1); D = copy('a0'); give('e0', 2, D); R['leave toward a text for ' + w] = move(D, 1, 3, 'a.key', 2)
    D = copy('a0'); give('e0', 2, D); wr(D + '/1.text', text(1, SZ + ', ' + SZ)); R['leave with the own text changed to fit'] = move(D, 1, 3, 'a.key', 2)
    give('b0', 2, 'a?'); [line(f'a{i}', 2) for i in range(2)]
    with swap('a0/2.text', text(2, SZ, h1, who='y')): R['leave toward other approvers than shown'] = move('a0', 1, 3, 'a.key', 2)
    for f in ('a0/1.text', 'a0/2.text'):
        with swap(f, None): R['leave without ' + f] = move('a0', 1, 3, 'a.key', 2)
    for f in ('b0/1.text', 'b0/2.text'):
        with swap(f, None): R['join without ' + f] = move('b0', 2, 4, 'a.key', 1)
    with swap('a0/1.bound', 'x'): R['control: resharing and tests, also beside a damaged file bound'] = poll('a0', 1, 'a.key', m) and coord('reshare', 'a.key', 'b0/2.committee', 'b.key', '3', *L('a', 1), *L('b', 2)) and poll('b1', 2, 'b.key', test(2, 'b.key', t2))
    parties('g', 3, text(3, SZ, h1, who='r')); give('a0', 1, 'g?'); give('b0', 2, 'g?'); give('g0', 3, '[ab]0')
    R['control: both older committees can hand over'] = all([move('a0', 1, 3, 'a.key', 3), move('g0', 3, 4, 'a.key', 1), move('b0', 2, 3, 'b.key', 3), move('g0', 3, 4, 'b.key', 2)])
    asked = lambda D, *a, **k: [must(f'rm -f {D}/asked'), (move if 'other' not in k else ask)(D, *a, ap=YES + '; touch asked; false', **k), os.path.exists(D + '/asked')][2]
    parties('h', 3, text(3, SZ, moulin('hash', 'z.key').stdout.strip())); give('b0', 2, 'h0'); D = copy('b0'); must(f'rm -f {D}/3.bound'); give('h0', 3, D)
    R['join from a text that names another key'] = asked('h0', 3, 4, 'z.key', 2); R['leave from it'] = asked(D, 2, 3, 'z.key', 3); R['control: APPROVE is asked on the right key'] = asked('g0', 3, 4, 'b.key', 2)
    parties('k', 2, text(2, SZ, Z)); give('a0', 1, 'k0'); R['a short frame under a key of zeros is asked'] = asked('k0', 2, 4, rd('a.key')[:64] + bytes([0, 0, 0, 3, 0, 1, 2]), other=1)
    D = copy('a0'); d = now + 999; wr(f'{D}/{d}.committee', struct.pack('<Q', d) + rd('g0/3.committee')[8:]); wr(f'{D}/{d}.text', text(d, SZ, h1)); R['leave toward a number above the time'] = move(D, 1, 3, 'a.key', d)
    R['control: show of such a number'] = ok('show', D, d)
    wr('back.c', '#include <sys/syscall.h>\nlong syscall(); int clock_gettime(int c, long *t) { int r = syscall(SYS_clock_gettime, c, t); if (!c) *t -= 99999; return r; }'); must('gcc -w -shared -fPIC back.c -o back.so'); parties('n', now, text(now, SZ)); parties('j', now, text(now, SZ, h1)); give('a0', 1, 'j?')
    R['control: key generation and join at the time as number'] = bool(ask(copy('n0'), now, 1)) and move(copy('j0'), now, 4, 'a.key', 1); back = dict(os.environ, LD_PRELOAD=os.path.abspath('back.so'))
    R['key generation on a clock below the number'] = bool(ask(copy('n0'), now, 1, env=back)); R['join on it'] = move(copy('j0'), now, 4, 'a.key', 1, env=back)
    D = copy('a0'); give('j0', now, D); os.remove(D + '/period'); R['leave on it'] = move(D, 1, 3, 'a.key', now, env=back)
    R['control: polls and tests pass on it'] = keygen('n', now) and all(poll('n0', now, 'n.key', x, env=back) for x in ('m', test(now, 'n.key', text(now, SZ))))
    os.mkdir('y0'); wr('y0/1.text', t1); moulin('serve', 'y0', 1, 'hub', '-', 'true'); R['a dial on an empty folder leaves a file'] = os.path.exists('y0/1.served'); R['control: make after it'] = ok('make', 'y0', 1, 0)
    rp = report('b0', 2).split()[11:16:4]; D = copy('a2'); os.remove(D + '/2.bound'); wr(D + '/2.text', text(2, SZ, h1, who='y')); line(D, 2); R['retire on a report of another text'] = ok('retire', D, 1, 2, *rp)
    D = copy('a1'); os.truncate(D + '/1.id', 99); R['control: report and retire with a damaged secret'] = ok('report', D, 1) and ok('retire', D, 1, 2, *rp)
    D = copy('a1'); must(f'rm {D}/*.text'); R['control: retire needs no text file'] = ok('retire', D, 1, 2, *rp)
    R['control: no crash'] = ends == {0, 2}
    return R
a = play(NEW); bad = 0
for k in a: good = a[k] == k.startswith('control'); bad += not good; print('ok  ' if good else 'FAIL', k, '|', a[k], flush=True)
print('%d of %d as expected, %d controls' % (len(a) - bad, len(a), sum(k.startswith('control') for k in a))); sys.exit(bad > 0)
