"""Self-test of moulin.py. Arguments: parts to run (see the end of the file); default all.
Committees are kept between calls in the folder of the traces, so that parts can run one at a time. TRACES names it; else it lies in the user's cache, under a hash of these programs."""
import glob, hashlib, os, pickle, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE]
from moulin import *
import moulin, stock

OUT = os.environ.get('TRACES') or os.path.join(os.environ.get('XDG_CACHE_HOME') or os.path.expanduser('~/.cache'), 'threshold-ml-dsa',
    'traces-' + hashlib.sha256(b''.join(open(f, 'rb').read() for f in sorted(glob.glob(HERE + '/*.py')))).hexdigest()[:12])
KEYS = {'3of4': (3, 1, 4, 3), '2of6': (2, 1, 6, 2), '4of5': (4, 1, 5, 2), '5of7': (5, 2, 7, 5), '3of9': (3, 2, 9, 3), '2of7': (2, 1, 7, 3)}    # T, f, N, b
MOVES = {   # from, S, new committee
    '3of4-3of7': ('3of4', None, (3, 2, 7, 3)), '5of7-2of3': ('5of7', [0, 2, 3, 5, 6], (2, 1, 3, 2)), '2of6-6of8': ('2of6', [1, 2, 5], (6, 2, 8, 6)),
    '3of9-2of7': ('3of9', [0, 2, 3, 4, 6, 8], (2, 1, 7, 3)), '3of4-3of12': ('3of4', [0, 1, 3], (3, 1, 12, 2))}
BATCHES = {  # committee, S, kappa, w
    '3of4-w4': ('3of4', None, 1, 4), '2of6-gaps': ('2of6', [0, 2, 3, 4, 5], 2, 4), '5of7-w7': ('5of7', None, 2, 7), '4of5-w5': ('4of5', None, 2, 5),
    '3of7-w6': ('3of4-3of7', None, 2, 6), '2of3-w3': ('5of7-2of3', None, 1, 3), '6of8-w7': ('2of6-6of8', [0, 1, 2, 3, 5, 6, 7], 2, 7),
    '3of12-w9': ('3of4-3of12', [0, 1, 3, 4, 6, 7, 8, 9, 10, 11], 4, 9), '3of9-w8': ('3of9', None, 3, 8), '4of128-w5': ('4of128', [7, 8, 63, 64, 127], 2, 5), '2of6-w6': ('2of6', None, 2, 6)}
at = lambda name: os.path.join(OUT, name)
flip = lambda x, o, b=1: x[:o] + bytes([x[o] ^ b]) + x[o + 1:]
class Stop(Exception): pass
bad, SIGS = [], []
def check(what, ok):
    if not ok: bad.append(what); print('FAIL', what, flush=True)

def good(pr):
    if pr.sig: SIGS.append((pr.pk, pr.M, pr.sig)); check('stock verifier', stock.pyca(pr.pk, pr.M, pr.sig) and not stock.pyca(pr.pk, pr.M + b'!', pr.sig))

def dealt():
    """The key of 3of4, dealt by this test to 128 parties."""
    c, r, h = com('3of4'), np.random.default_rng(1), (9, 4, 1, 128, 2)
    e = {i: Reader(x[1]).body((3968, 1792)) for i, x in c['files'].items()}
    s, a = [fit(e, list(e), 1, m=m) for m in (0, 1)], [r.integers(0, p, n) for p, n in ((P, 3968), (Q, 1792))]
    return dict(head=h, parties=c['parties'] * 32, files={i: (c['files'][0][0][:8800] + head(h) + bytes([i]), body(((s[0] + pt(i) * a[0]) % P, (s[1] + pt(i) * a[1]) % Q))
                + b''.join(H(lohi(i, j)) if j != i else bytes(64) for j in range(128))) for i in range(128)})

def com(name):
    """The committee of this name; it is made, with its trace, if it is not there."""
    if not os.path.exists(at(name + '.pickle')):
        t, seed = time.time(), sum(map(ord, name))
        if name == '4of128': return dealt()
        if name in KEYS:
            o = run('keygen', dict(zip('TfNb', KEYS[name]), path=at('keygen-%s.bin' % name)), seed)
        else:
            old, S, new = MOVES[name]
            o = run('reshare', dict(committee=com(old), S=S, new=new, path=at('reshare-%s.bin' % name)), seed)
            check('same key', o['committee']['files'][0][0][64:8800] == com(old)['files'][0][0][64:8800])
        ps = {i: p for i, p in o['procs'].items() if name in KEYS or i >= 128}
        s = cen(fit({i: p.share for i, p in ps.items()}, list(ps), o['committee']['head'][2]), P)
        p = min(ps.items())[1]
        check('key', abs(s[:3840]).max() == 2 and (mldsa.img(p.rho, s[:3840]) == p.t).all() and len(set(o['world'].reports.values())) == 1)
        pickle.dump(o['committee'], open(at(name + '.pickle.%d' % os.getpid()), 'wb'))
        os.rename(at(name + '.pickle.%d' % os.getpid()), at(name + '.pickle'))
        print(name, '%.1f s' % (time.time() - t), flush=True)
    return pickle.load(open(at(name + '.pickle'), 'rb'))

def ready(name):
    """Processes, messages and coordinator of this batch before the reply to loaded; the calls so far are in pre-NAME.bin."""
    if not os.path.exists(at('pre-%s.pickle' % name)):
        c, S, kappa, nw = BATCHES[name]
        c, t, w = com(c), time.time(), World(sum(map(ord, name)), at('pre-%s.bin' % name))
        def watch(r, ps, msgs, rl):
            if r == 20:
                rl.off = rl.texts = None
                pickle.dump((ps, msgs, rl), open(at('pre-%s.pickle' % name), 'wb')); raise Stop()
        try: w.batch(c, list(S or range(c['head'][3])), kappa, nw, watch=watch); check('batch ' + name, False)
        except Stop: w.close()
        print(name, '%.1f s' % (time.time() - t), flush=True)
    return pickle.load(open(at('pre-%s.pickle' % name), 'rb'))

def starts():
    """Each test of a start, one by one, at holders and a helper."""
    c, new = com('3of9'), com('3of9-2of7')
    w = World(41, at('starts.bin'))
    def go(what, ok, i, e, inp, msg, priv, coins=None):
        w.n = 5                                             # one number for all these processes
        p, o = w.start(i, e, inp, msg, priv, coins or w.coins())
        check('start %s %s at %d' % (e, what, i), bool(o[0]) == ok and not o[1])
        if not ok: check('after a refused start', all(w.call(p, x, y) == EMPTY for x, y in (('first', bytes(128 * 9)), ('step', b''), ('close', b''))))
    put = lambda x, o, b: x[:o] + bytes(b) + x[o + len(b):]
    def lengths(i, e, *a):
        a = list(a) + [w.coins()]
        go('true', True, i, e, *a)
        for k in range(4):
            for x in (a[k][:-1], a[k] + b'\0', b''):
                if x != a[k]: w.n = 5; check('length %s %d' % (e, k), w.start(i, e, *a[:k], x, *a[k + 1:])[1] == EMPTY)
    name, A = c['files'][0][0][:64], list(range(9))
    binp = lambda K=32, kappa=3, w=6, S=A, m=None: name + bytes([K, kappa, w, len(S) if m is None else m, *S])
    for i in (2, 5, 7):
        msg, priv = c['parties'][i][0] + c['files'][i][0], c['parties'][i][1] + c['files'][i][1]
        lengths(i, 'batch', binp(), msg, priv)
        for k in (dict(K=31), dict(K=33), dict(K=0), dict(kappa=0), dict(kappa=4), dict(kappa=255), dict(kappa=131), dict(kappa=128), dict(w=4), dict(w=0), dict(w=10), dict(w=255), dict(w=3), dict(w=134),
                  dict(m=8), dict(m=10), dict(m=0), dict(S=A[:8]), dict(S=A[:7] + [8, 7]), dict(S=[1, 0] + A[2:]), dict(S=A[:8] + [7]), dict(S=A[:8] + [9]), dict(S=A + [9]),
                  dict(S=A[:8] + [136]), dict(S=[x for x in A if x != i], kappa=2), dict(S=[0, 2, 5, 7], kappa=1, w=4), dict(S=[0, 1, 2, 3, 5, 7], kappa=2), dict(S=[0, 1, 2, 5, 7], kappa=1), dict(S=[], w=0)):
            go(str(k), False, i, 'batch', binp(**k), msg, priv)
        go('form with signers', False, i, 'batch', binp() + bytes([3, 0, 2, 3]), msg, priv)
        for k in (dict(kappa=2), dict(kappa=1), dict(w=5), dict(w=9), dict(S=[0, 1, 2, 3, 5, 7, 8], kappa=2, w=5), dict(S=[1, 2, 3, 5, 7], kappa=1, w=5)):
            go(str(k), True, i, 'batch', binp(**k), msg, priv)
        for h in heads(3, 2, 9, 3) + [(7, 194, 9, 3), (3, 194, 8, 3), (4, 195, 9, 4)]: go('head %s' % (h,), False, i, 'batch', binp(), put(msg, 10376, h), priv)
        for h in ((2, 193, 9, 2), (3, 194, 128, 5), (6, 194, 9, 6), (6, 193, 10, 2), (5, 194, 9, 4)): go('head %s' % (h,), True, i, 'batch', binp(), put(msg, 10376, h), priv)
        go('m below T', False, i, 'batch', binp(w=9), put(msg, 10376, (10, 194, 10, 3)), priv); go('w below 2f + 1', False, i, 'batch', binp(kappa=1), put(msg, 10376, (4, 195, 9, 4)), priv)
        go('w is 2f + 1', True, i, 'batch', binp(kappa=2, w=7), put(msg, 10376, (4, 195, 9, 4)), priv)
        go('name', False, i, 'batch', flip(binp(), 63), msg, priv)
        for x in (9, 128 + i): go('index', False, i, 'batch', binp(), put(msg, 10380, [x]), priv)
    ros = lambda c, h: le(8, c['head'][0]) + bytes(h) + b''.join(c['parties'][k % len(c['parties'])][0] for k in range(h[2]))
    ek, sec = c['parties'][1]
    lengths(1, 'keygen', b'', ek + b'\1' + w.description(c), sec)
    for h in heads(3, 2, 9, 3) + heads(7, 1, 9, 7): go('head %s' % (h,), False, 1, 'keygen', b'', ek + b'\1' + ros(c, h), sec)
    for h in ((9, 196, 9, 9), (2, 193, 3, 3), (9, 193, 9, 2), (128, 255, 128, 128), (64, 255, 127, 64), (5, 196, 9, 5)): go('head %s' % (h,), True, 1, 'keygen', b'', ek + b'\1' + ros(c, h), sec)
    go('head without b', False, 1, 'keygen', b'', ek + b'\1' + w.description(c)[:11] + w.description(c)[12:], sec)
    go('key of a party', False, 1, 'keygen', b'', ek + b'\1' + put(w.description(c), 12 + 1568 * 8, b'\xff\xff'), sec)
    for key, ok in ((bytes(1568), False), (bytes(1536), False), (b'\x01\x1d\xd0' * 512, False), (bytes(1535) + b'\1', True)): go('blank line', ok, 1, 'keygen', b'', ek + b'\1' + put(w.description(c), 12 + 1568 * 8, key), sec)
    for i in (9, 128, 129): go('index', False, 1, 'keygen', b'', ek + bytes([i]) + w.description(c), sec)
    fp = c['files'][1][0]
    rinp = lambda S=A[:6], b=(0, 0, 0), key=fp[64:8800]: name + bytes([*b, len(S), *S]) + key
    nek, nsec = new['parties'][1]
    def both(what, ok, inp=rinp(), old=(3, 194, 9, 3), nw=(2, 193, 7, 3), d=None, who='lj'):
        n2 = dict(new, head=(new['head'][0] if d is None else d,))
        if 'l' in who: go(what, ok, 1, 'leave', inp, ek + put(fp, 8808, old) + ros(n2, nw), sec + c['files'][1][1])
        if 'j' in who: go(what, ok, 129, 'join', inp, nek + b'\1' + ros(n2, nw) + ros(c, old), nsec)
    lengths(1, 'leave', rinp(), ek + fp + w.description(new), sec + c['files'][1][1])
    lengths(129, 'join', rinp(), nek + b'\1' + w.description(new) + w.description(c), nsec)
    go('blank line', False, 1, 'leave', rinp(), ek + fp + put(w.description(new), 12 + 1568 * 6, bytes(1568)), sec + c['files'][1][1])
    for k, ok in ((5, False), (6, True)): go('blank old line', ok, 129, 'join', rinp(), nek + b'\1' + w.description(new) + put(w.description(c), 12 + 1568 * k, bytes(1568)), nsec)
    for h in heads(3, 2, 9, 3): both('old head %s' % (h,), False, old=h)
    for h in heads(2, 1, 7, 3): both('new head %s' % (h,), False, nw=h)
    for S in (A[:4], A[:3], A[:2], [], [1, 0, 2, 3, 4], [0, 1, 1, 2, 3], [0, 1, 2, 3, 9], [0, 1, 2, 4, 3]): both('S %s' % S, False, rinp(S))
    for S in (A[:5], A, [1, 3, 5, 7, 8]): both('S %s' % S, True, rinp(S))
    both('m below T', False, old=(7, 194, 9, 3)); both('m is T', True, old=(6, 194, 9, 6))
    both('own index', False, rinp([0, 2, 3, 4, 5]), who='l'); both('own index', True, rinp([0, 2, 3, 4, 5]), who='j')
    for b in ((32, 0, 0), (0, 1, 0), (0, 0, 6), (32, 1, 6)): both('bytes %s' % (b,), False, rinp(b=b))
    for d in (0, 1): both('d', False, d=d)
    for d in (2, 256, 1 << 63): both('d', True, d=d)
    both('pk', False, rinp(key=flip(fp[64:8800], 40))); both('high bit of t', False, rinp(key=flip(fp[64:8800], 2593, 64)))
    both('name', False, flip(rinp(), 0), who='l'); both('name', True, flip(rinp(), 0), who='j')
    for i in (7, 8, 129): go('index', False, 129, 'join', rinp(), nek + bytes([i]) + w.description(new) + w.description(c), nsec)
    both('rho', False, rinp(key=flip(fp[64:8800], 0)), who='l'); both('rho', True, rinp(key=flip(fp[64:8800], 0)), who='j')
    w.close()
    print('starts done', flush=True)

def firsts():
    """False and repeated replies to rounds 1 to 3 of each kind of run."""
    c, w = com('2of7'), World(3, at('firsts.bin'))
    for kind in ('keygen', 'batch', 'reshare'):
        old = {}
        def watch(r, ps, msgs, rl):
            q = copy.copy(rl)
            q.rnd = copy.deepcopy(rl.rnd)
            rep, G = q.round(msgs), rl.T.places
            for i in (G[0], G[1], G[-1]):
                x, o = rep[i], 64 * G.index(i)
                if r == 1:
                    for y in [x[:-1], x + b'\0', b'', flip(x, o), flip(x, len(x) - 64 * len(G) + o + 63)] + [flip(x, 64 * len(G))] * (kind != 'batch'):
                        p = w.copy(ps[i])
                        check('false first', w.call(p, 'step', x) == w.call(p, 'first', y) == w.call(p, 'first', x) == EMPTY)
                for k in old: check('again', w.call(ps[i], 'first' if k == 1 else 'step', old[k][i]) == w.call(ps[i], 'first', x) == EMPTY and not ps[i].dead)
            old[r] = rep
            if r == 3: raise Stop()
        try:
            if kind == 'keygen': w.keygen(dict(c), watch=watch)
            if kind == 'batch': w.batch(c, list(range(7)), 3, 3, watch=watch)
            if kind == 'reshare': w.reshare(c, [0, 3, 4], w.committee(2, 2, 1, 4, 2), watch=watch)
        except Stop: pass
    w.close()
    print('firsts done', flush=True)

def faults():
    """close and handed, short and false replies in rounds of a batch, on clones (2 of 7; holders 0 to 4; helpers 5, 6)."""
    w = World(2, at('close-handed.bin'))
    def watch(r, ps, msgs, rl):
        G = rl.T.form(r).G if r > 1 else rl.T.places
        if r == 1: check('early calls', all(w.call(ps[i], e) == EMPTY for i in (0, 1, 5) for e in ('close', 'handed', 'step', 'phase', 'free')))
        if r not in (2, 3, 12, 17, 18, 19, 20): return
        tags = lambda j: b''.join(msgs[i][64 * [x for x in G if x != i].index(j):][:64] for i in G if i != j)
        for i in (0, 4, 6):
            check('begin before ready', w.call(ps[i], 'begin', request(range(5), range(5), [0, 1024]), b'x') == w.call(ps[i], 'assist', request(range(5), [1, 2], [0, 1024]), b'x') == EMPTY)
            if i not in G: continue
            live = r > 2 and not (i == 6 and r == 18)
            p = w.copy(ps[i])
            check('handed, short', w.call(p, 'handed', tags(i)[:-1]) == EMPTY and w.call(p, 'close', b'\0') == EMPTY)
            check('handed, false tag', w.call(p, 'handed', flip(tags(i), 127)) == (bytes([2 if i == 0 else 1]) if live else b'', b''))
            p = w.copy(ps[i])
            check('handed, true tags', w.call(p, 'handed', tags(i)) == EMPTY and p.dead == (r > 2))
            check('close after handed', bool(w.call(p, 'close')[0]) == (r == 2))
        out = {i: w.call(w.copy(ps[i]), 'close')[0] for i in rl.T.places}
        if r < 18:
            _, inside = Coord.unseal(out, G, rl.rid, 1, G)
            check('close', all(inside[i] == b''.join(ps[i].seeds) + b''.join(ps[i].rk[j] for j in sorted(ps[i].rk)) for i in G))
        else: check('close after locked', not any(out.values()))
        if r in (12, 18, 19):
            rep = copy.copy(rl).round(msgs)
            for i in (1, 2):
                p = w.copy(ps[i])
                check('short reply', w.call(p, 'step', rep[i][:-1]) == EMPTY and not p.dead)
                check('false list', (w.call(p, 'step', rep[i][:-320] + bytes(320)) == EMPTY) == p.dead == (i == 2 or r == 19))
        if r == 20: raise Stop()
    try: w.batch(com('2of7'), list(range(7)), 3, 5, watch=watch)
    except Stop: w.close()
    print('faults done', flush=True)

def resume(name, tag, last=True):
    """A world that writes NAME@TAG.bin, which goes on from pre-NAME.bin; the reply to loaded is given if last."""
    ps, msgs, rl = ready(name)
    w = World(sum(map(ord, name + tag)), at('%s@%s.bin' % (name, tag)))
    if last: w.rounds(ps, msgs, rl)
    return w, ps, msgs, rl
def side(w, ps, rl, slot=1):
    r = copy.copy(rl)
    r.unused = set(rl.unused)
    return {i: w.copy(ps[i], slot) for i in rl.T.W}, r
state = lambda p: (p.dead, sorted(p.unused), sorted(p.nonces), sorted(p.seed), {k: x['r'] for k, x in p.phases.items()})

def honest(name):
    """Phases until the batch is spent; all holders answer; the approvers and the encrypted responses asked for change."""
    w, ps, _, rl = resume(name, 'honest')
    T, ends, t0 = rl.T, [], time.time()
    for n in range(32):
        I = next_codes(rl, (3, 3, 2, 3, 1)[n % 5])
        if I is None: break
        A = w.rnd.sample(T.W, w.rnd.randint(T.T, T.w)) if n else T.W
        lk = (None, None, lambda i: 0, lambda i: w.rnd.randrange(4 ** (len(I) - 1)))[n % 4]
        pr = w.online(ps, rl, I, [b'\0\0first', b'\0\3ctxsecond', b'\0\0'][n % 3], A=A, lk=lk)
        good(pr); ends.append((pr.j, bool(pr.sig), pr.j < 6 and I[pr.j // 2] >= 32))
        check('honest', all(ps[i].unused == rl.unused and not ps[i].dead for i in T.W) and not pr.named and not pr.pairs)
    check('signatures', sum(e[1] for e in ends) >= 11 and any(e[1] and e[2] for e in ends))
    w.close()
    print('honest', name, 't', T.quorum, 'chals', [e[0] for e in ends], sum(e[1] for e in ends), 'signatures, %.0f s' % (time.time() - t0), flush=True)

def files(name): return com(BATCHES[name][0])['files']
def disputecall(w, F, st, tk, i, j):
    """accuse at i, witness at the others, show and held at j; gives the replies of accuse and show."""
    N, nm = len(F), st[1:65]
    ask = lambda l, kind, rest: w.hear(l, nm + bytes([l, kind]) + rest, *F[l])
    a, dg = ask(i, 1, st + tk), C(71, b'', st)
    if not a: return a, b''
    nt = {l: a[32 * x:32 * x + 32] for x, l in enumerate(l for l in range(N) if l != i)}
    wit = {l: ask(l, 2, bytes([i, j]) + dg + nt[l]) for l in nt}
    slots = b''.join(wit[l][1:] if l not in (i, j) else bytes(32) for l in range(N))
    check('held', ask(j, 4, bytes([i]) + dg + slots) == bytes([N - 2 > F[0][0][8809] - 192]))
    return a, ask(j, 3, st + slots[:32 * i] + nt[j] + slots[32 * i + 32:])

def plays(name):
    """Silent and cheating holders; false parts of messages are made by changing them on the way."""
    w, ps, _, rl = resume(name, 'plays')
    T, F, t0, out = rl.T, files(name), time.time(), []
    W, f, t, slack, rnd = T.W, T.f, T.quorum, T.w - T.quorum, w.rnd
    def play(what, signs, n=3, **k):
        nonlocal ps, rl
        I = next_codes(rl, n)
        if I is None or len(I) <= n:
            ps, rl = side(w, ps0, rl0)
            I = next_codes(rl, n)
        pr = w.online(ps, rl, I, b'\0\0' + what.encode(), **k)
        good(pr)
        check('play %s %s' % (what, k), signs in (None, pr.j is not None) and not any(p.dead for p in ps.values()))
        out.append(pr.j)
        return pr
    ps0, rl0 = ps, rl
    ps, rl = side(w, ps0, rl0)
    for k in range(slack + 2):
        for r in (1, 2, 3):
            for inU in (0, 1):
                Q_ = rnd.sample(W, k)
                L = [i for i in W if i not in Q_]
                # after message 1, 2f + 1 holders can go on
                play('silent', k <= slack if r == 1 else len(L) > 2 * f, 1 + (k + r) % 3, silent={i: r for i in Q_}, U=W if inU or r > 1 else L, A=W if inU else L[:T.T] + Q_ * (len(L) < T.T))
    if slack:
        A = W[:T.T]
        play('silent approver', False, 1, silent={A[0]: 1}, A=A)
        play('silent assistant', True, 2, silent={W[-1]: 1}, A=A)
        play('outside U', True, 2, U=W[:t], A=A)
        play('one by one', len(W) - 2 > 2 * f, silent={W[0]: 2, W[-1]: 3})
    o, cnt = 64 * (T.w - 1), lenP(1 + 10 * (3 * T.w - 3 * f - 2))
    spare = T.w > 2 * f + 1
    def change(r0, c, off, bit=1):
        def g(r, msgs, pr):
            if r == r0: msgs[c] = flip(msgs[c], off(pr) if callable(off) else off, bit)
        return g
    for c in (W[0], W[-1]):
        G = [j for j in W if j != c]
        pr = play('view tag', spare, tamper=change(1, c, 64), A=W)
        check('pair', pr.pairs == [(G[1], c, 'view', None)])
        st = lambda i, j, ty, X, tau: b'\5' + T.name + bytes([i, j]) + prog_hash(ps[i].k[j], T.name, i, j)[:64] + bytes([ty]) + X + tau
        for tau, true in ((pr.vt[c, G[1]], 1), (flip(pr.vt[c, G[1]], 0), 0)):
            a, b = disputecall(w, F, st(G[1], c, 0, pr.th1 + b'\2', C(83, tau, pr.th1 + bytes([c, G[1]]))), b'', G[1], c)
            check('disputecall of a view tag', bool(a) == true and not b)
        for what, r, off in (('zero bytes', 1, o), ('zero bytes', 1, o + 63), ('seed', 1, o + 64), ('v', 2, 0), ('x', 3, 0), ('own point', 3, lenP(1 + 10 * T.w) - 5)) + (('rest', 3, cnt - 5),) * spare:
            pr = play(what, spare or (None if what == 'own point' else False), tamper=change(r, c, off))
            check('named ' + what, pr.named == {c} or not spare)
        for r, off in ((1, o + 109), (2, 27)): play('echo tag', spare, tamper=change(r, c, off))
        pr = play('term', True if spare else None, tamper=change(3, c, 9)) if spare else None
        for l, k, _, (j, xy, tk) in pr.pairs if pr else []:
            check('term', (l, k, j) == (G[0], c, 0))
            a, b = disputecall(w, F, st(l, k, 3, rl.rid + bytes([pr.p, j]) + encP(xy[:1]), encP(xy[1:])), tk, l, k)
            check('disputecall of a term', a and not b)
        if spare:
            check('a pair', len(pr.pairs) == 1)
            def all_encresps(r, msgs, pr):
                for g in range(6 * (r == 3)): msgs[c] = flip(msgs[c], 3 * cnt + 128 + ENCRESP * g + 64)
            play('responses', True, tamper=all_encresps, lk=lambda i: 63 * (i == c))
            play('later parts', True, tamper=change(3, c, cnt + 64 + 9)); play('head of a part', True, tamper=change(3, c, cnt)); play('head of a part', True, tamper=change(3, c, cnt + 63))
    w.close()
    print('plays', name, out, len(w.calls), 'calls, %.0f s' % (time.time() - t0), flush=True)

def loaded(name):
    """False replies to loaded, on clones."""
    w, ps, msgs, rl = resume(name, 'loaded', False)
    T = rl.T
    F, nw, a, b, M = T.form(20), T.w, T.W[0], T.W[-1], b'\0\0x'
    first, last, odd, keep = request(T.W, T.W, [0, 1, 1024]), copy.copy(rl).round(msgs), {}, moulin.loaded_w
    def idle(p, rep):
        tags = b''.join(bytes([j]) * 64 for j in range(nw - 1))
        return all(w.call(p, *x) == EMPTY for x in (('step', rep), ('first', rep), ('handed', tags), ('close',), ('phase', bytes(2) + tags), ('free', b'\0\6' + bytes(46)),
                                                    ('free', bytes(48)), ('begin', first[:-2], M), ('assist', first, M)))
    for m in (0, 1):                                        # the last holder echoes a false value under true tags
        q = ps[b].copy()
        q.out['entry'][m][-1] = (q.out['entry'][m][-1] + 1) % Q
        moulin.loaded_w = lambda *x: None
        odd[m] = copy.copy(rl).round({**msgs, b: q.seal(F.G, q.th, 0, False, q.text(F, q.out, q.th))})
        moulin.loaded_w = keep
    for i in T.W[:2]:
        x = last[i]
        check('not ready', w.call(ps[i], 'begin', first, M) == w.call(ps[i], 'assist', request(T.W, set(T.W) - {i}, [0, 1024]), M) == w.call(ps[i], 'free', b'\0\6' + bytes(46)) == EMPTY)
        R, L, pos = F.read_CV(Reader(x), i), len(x) - 64 * nw, T.W.index(i)
        nC, ent = len(R['C']), lambda j: 10 + T.W.index(j) * (len(R['C']) - 11) // nw + 9
        mend = lambda y: y[:L + 64 * pos] + C(85, b'', b'\x40' + y[L - 64:L] + y[nC:L - 64]) + y[L + 64 * pos + 64:]
        go = ('begin', first) if i == a or T.T == nw else ('assist', request(T.W, set(T.W) - {i}, [0, 1, 1024]))
        for what, y, out, ends in (('short', x[:-1], b'', 0), ('long', x + b'\0', b'', 0), ('empty', b'', b'', 0), ('word', flip(x, nC - 1), b'', 0),
                ('range', x[:ent(b)] + b'\xff' * 9 + x[ent(b) + 9:], b'', 0), ('list', flip(x, L + 64 * pos), b'', 1), ('sum', mend(flip(x, L - 1)), b'', 1),
                ('own', flip(x, ent(i)), b'', 1), ('tag', mend(flip(x, L - 65)), bytes([b]), 1), ('entry', flip(x, ent(b)), bytes([b]), 1),
                ('tag and list', flip(x, L - 65), b'', 1), ('tag and sum', mend(flip(flip(x, L - 1), L - 65)), b'', 1),
                ('tag and own', mend(flip(flip(x, ent(i)), L - 65)), b'', 1), ('fit P', odd[0][i], b'', 1), ('fit q', odd[1][i], b'', 1)):
            p = w.copy(ps[i])
            check('loaded, %s at %d' % (what, i), w.call(p, 'step', y) == (out, b'') and p.dead == ends)
            if ends: check('then nothing', idle(p, x) and w.call(p, *go, M) == w.call(p, 'phase', bytes(2 + 64 * (nw - 1))) == w.call(p, 'begin', request(T.W, T.W, [2, 1025]), M) == EMPTY)
            elif what in ('short', 'range'): check('then the true one', w.call(p, 'step', x) == EMPTY and w.call(p, *go, M)[0])
        p = w.copy(ps[i])                                   # another place's entry of the list is not tested; th differs
        w.call(p, 'step', flip(x, L + 64 * T.W.index(b))); w.call(p, *go, M)
    w.rounds(ps, msgs, rl)
    for i in T.S: check('after loaded', idle(ps[i], last.get(i, last[a])) and bool(w.call(ps[i], 'begin', first, M)[0]) == (i in T.W))
    for i in T.S[nw:]: check('helper', w.call(ps[i], 'begin', request(T.S, T.S, [3, 1025]), M) == w.call(ps[i], 'assist', request(T.W, T.W, [3, 1025]), M) == EMPTY)
    w.close()
    print('loaded', name, len(w.calls), 'calls', flush=True)

def subsets(rnd, L, most, near=None):
    """All subsets, or most of them, with sizes around near if it is given."""
    a = [list(x) for k in range(len(L) + 1) for x in itertools.combinations(L, k)]
    if len(a) > most and near: return [rnd.sample(L, min(len(L), near + k % 4 - 1)) for k in range(most)]
    return a if len(a) <= most else rnd.sample(a, most)

def forge(q, pr, e, tagged, th=None, name=None):
    """C and V for q on the entries e, with true tags from the places tagged."""
    F = pr.F if name is None else q.T.phase_form(0, name)
    return (encV(NONE) + encE({j: vec(x) for j, x in e.items()}) + bytes(23)
            + encT({j: q.etag(F, th or pr.thE, j, q.i, vec(e[j])) if j in tagged else bytes(32) for j in q.G}))

def phases(name):
    """Online calls off the honest path."""
    w, ps, _, rl = resume(name, 'phases')
    T, nv, t0, M = rl.T, rl.nv, time.time(), b'\0\0phase'
    W, f, t, rnd = T.W, T.f, T.quorum, w.rnd
    rq = lambda I, U=W, A=W: request(U, A, I)
    outs = [j for j in (*range(min(T.N + 1, 128)), 63, 64, 127) if j not in W]
    for a in (W[0], W[-1]):
        s0, first, less = state(ps[a]), rq([0, 1, 1024]), [j for j in W if j != a]
        for e, A in (('begin', W), ('assist', less)):
            no = lambda what, x, m=M: check('%s %s' % (e, what), w.call(ps[a], e, x, m) == EMPTY and state(ps[a]) == s0)
            for I in ([], [0], [1024], [0, 1], [1, 0, 1024], [0, 0, 1024], [0, 32, 1024], [0, 1024, 1025], [0, 1, 2, 3, 1024], [32, 1024], [1023, 1024], [1024, 0], [0, 1024 + nv],
                      [0, 1048], [0, 1055], [0, 1056], [0, 1280], [0, 2048], [0, 65535], [256, 1024], [0, 1024, 1024]): no(I, rq(I, W, A))
            x = rq([0, 1, 1024], W, A)
            for y in (x[:-1], x + b'\0', x[32:], x[16:], x[:31], x[:30], b'', x[32:] + x[:32], rq([0, 1024], W, less if A == W else W)): no('form', y)
            for m in (b'', b'\xff', b'\xff\0abc'): no('message', x, m)
            for j in outs: no('not a holder', rq([0, 1024], W + [j], A)); no('not a holder', rq([0, 1024], W, A + [j])); no('in place of one', rq([0, 1024], less[:t - 2] + [j], A + [j]))
        for m in (b'\0', b'\xfe', bytes(5000)): check('begin, any message', w.call(w.copy(ps[a]), 'begin', first, m)[0])
        q, n, yes = None, 99, 0                             # many sets U and A, under both entries; unseal on many sets
        for U in subsets(rnd, W, 16, t - 1):
            for A in subsets(rnd, W, 16, T.T):
                if n >= nv: q, n = w.copy(ps[a]), 0
                ok = len({*U, a}) >= t and len({*U, a} & {*A}) >= T.T
                for e in ('begin', 'assist'): check('sets', bool(w.call(q, e, rq([n, 1024 + n], U, A), M)[0]) == (ok and (a in A) == (e == 'begin')))
                for L in subsets(rnd, less, 8, t - 1) * ok:
                    o = w.call(q, 'phase', bytes([n, 0]) + b''.join(flip(q.vt(q.phases[n]['th1'], j, a), rnd.randrange(64), 0 if j in L else 1 << rnd.randrange(8)) for j in less))[0]
                    check('unseal', o[:16] == mask(L) and len(o) == (80 if len(L) + 1 >= t and len({*L, a} & {*A}) >= T.T else 16))
                    yes += len(o) == 80
                n += ok
        check('some wide', yes)

    def trial(I, m, A, watch=None):
        qs, r = side(w, ps, rl)
        pr = w.online(qs, r, I, m, A=A, lk=lambda i: 4 ** (len(I) - 1) - 1, watch=watch and functools.partial(watch, qs))
        good(pr)
        return pr
    def seek(I, chals, A):
        """A phase number (put into I) and a message with which one of these challenges opens, with the true replies; the search is not traced."""
        free, fl, w.f = [I[-1] - 1024, 0, 1, 2, 3, 12, 13, 14, 15, *range(17, nv)], w.f, None
        for k in range(2 * len(free)):
            reps, I[-1] = {}, 1024 + free[k % len(free)]
            pr = trial(I, M + bytes([k]), A, lambda qs, r, rep, *x: reps.update({r: dict(rep)}))
            if pr.j in chals and (pr.sig or pr.j == 6): break
        else: pr = print('no phase number opens', chals)
        w.f = fl
        return pr, reps

    for I, chals, a in (([3, 17, 31, 1024 + nv - 1], (0,), W[0]), ([3, 17, 31, 1029], (2, 3), W[-1]), ([0, 9, 1024], (1,), W[1]), ([30, 1025], (0, 1), W[-2]), ([4, 5, 6, 1026], (4, 5), W[0]), ([7, 1027], (6,), W[2])):
        A = W[:-1] if T.T < T.w else W
        true, reps = seek(I, chals, A)
        if not true: continue
        m, n, g0, p, full = true.M, len(I) - 1, true.j, true.p, chals in ((0,), (2, 3))
        G, b, t1 = [j for j in W if j != a], W[1] if a == W[0] else W[0], bytes([p])
        def faults(qs, r, rep, pr):
            q0, e0 = qs[a], 'free' if r == 3 else 'phase'
            x = rep.get(a, pr.notice())
            def none(what, entry, y):
                s1 = state(q0)
                check('%s, reply %d' % (what, r), w.call(q0, entry, y) == EMPTY and state(q0) == s1)
            def one(what, y, ends, back, out=b''):
                """free on a clone: the phase (1) or the process (2) ends; the nonces at later places return."""
                q = w.copy(q0, 2)
                check('%s, reply %d' % (what, r), w.call(q, 'free', y)[0] == out and q.dead == (ends == 2))
                check('ended', all(w.call(q, *z) == EMPTY for z in [(e0, x), ('free', y), ('free', t1 + bytes(47))] + [('phase', v) for v in turn]) and q.dead == (ends == 2))
                for code in I[:-1]: check('spent', w.call(q, 'begin', rq([code, 1030]), m) == EMPTY)
                for k, code in enumerate(I[:-1]): check('returned', bool(w.call(q, 'begin', rq([code + 32, 1030 + k]), m)[0]) == (k > back))
                check('no second return', w.call(q, 'free', y) == EMPTY and all(w.call(q, 'begin', rq([code + 32, 1035]), m) == EMPTY for code in I[:-1]))
                check('phase number spent', w.call(q, 'begin', rq([12, I[-1]]), m) == EMPTY)
                check('alive', bool(w.call(q, 'begin', rq([12, 1040]), m)[0]) == (ends < 2))
            tags = b''.join(pr.vt[j, a] for j in G)
            turn = [t1 + b'\0' + tags, reps[1][a], reps[2][a], true.check_inp(a, 0, true.parts[0])]
            keys = [q0.chal_key(p, g) for g in range(6)]
            for k, y in enumerate(turn):
                if max(k, 1) != r: none('out of turn %d' % k, 'phase', y)
                for u in (0, 1, 2, 3, 4, 5, 128 + k, 255):
                    if u != k: none('r = %d on %d' % (u, k), 'phase', t1 + bytes([u]) + y[2:])
                for u in {0, 1, 10, 23, 24, 32 + p, 24 + p, 128 + p, 255} - {p}:
                    none('never begun', 'phase', bytes([u]) + y[1:]); none('never begun, zeros', 'phase', bytes([u]) + y[1:-64] + bytes(64))
            for u in {0, 10, 23, 24, 32 + p, 255} - {p}:
                for g, bit in ((0, 0), (0, 1), (6, 0), (255, 1)): none('free, never begun', 'free', bytes([u, g, bit]) + encP(q0.chal_key(u % 24, 0)))
            for g, bit in ((2 * n, 1), (6, 0), (255, 1))[:3 if full else 1]: one('notice %d' % g, t1 + bytes([g, bit]) + encP(keys[min(g, 5)]), 1, 9)
            y = t1 + b'\6\0' + bytes(45)
            for what, z in (('short', y[:-1]), ('long', y + b'\0'), ('empty', b''), ('only p', t1), ('range', y[:3] + encP([P, 0]) + y[12:]), ('range', y[:39] + encP([0, P])), ('top bits', flip(y, 47, 128)),
                            ('bit 2', flip(y, 2, 2)), ('bit 255', flip(y, 2, 255)), ('bit 128', flip(y, 2, 128))):
                none(what, 'free', z); none(what, 'free', z[:1] + bytes(len(z[1:2])) + z[2:])
            for e in ('step', 'first', 'handed', 'close'): none(e, e, {'close': b'', 'handed': tags}.get(e, x))
            if r == 1:
                y = turn[0]
                check('unseal', w.call(q0, 'phase', y)[0] == mask(G) + pr.sums[a])
                for z in (y[:-1], y + b'\0', y[:2], y[:-64], y + bytes(64)): none('unseal, length', 'phase', z)
                for z in (tags[64:] + tags[:64], bytes(len(tags)), b''.join(pr.vt[a, j] for j in G)): check('unseal, other tags', w.call(q0, 'phase', y[:2] + z)[0] == bytes(16))
            if r < 3:
                for g in range(2 * n):
                    for bit in (0, 1): none('early key', 'free', t1 + bytes([g, bit]) + encP(keys[g])); none('early false key', 'free', t1 + bytes([g, bit]) + bytes(45))
                h, sm, e, c = x[:r + 1], x[len(x) - 64 * (r == 1):], pr.at, 10 if r == 1 else 2 * n
                o, ent = len(h), 9 + lenP(c)
                oV = o + 11 + ent * T.w
                check('forge', h + forge(q0, pr, e, G) + sm == x)
                for what, y in [('short', x[:-1]), ('long', x + b'\0'), ('sum or none', x[:-64] if sm else x + pr.sums[a]), ('list', x + bytes(64 * T.w)), ('head', h), ('no lk', x[:2] + x[3:]),
                                ('range', x[:o + 19] + encP([P, 0]) + x[o + 28:]), ('range', x[:oV - 10] + encP([0, P]) + x[oV - 1:]), ('top bits', flip(x, oV - 2, 128)),
                                ('entry plus P', x[:oV - 10] + encP([e[W[-1]][-2], e[W[-1]][-1] + P]) + x[oV - 1:]),
                                ('entry missing', x[:o + 8] + le(2, T.w - 1) + x[o + 10:oV - 1 - ent] + x[oV - 1:]), ('slot missing', x[:oV + 22] + le(2, T.w - 2) + x[oV + 57:]),
                                ('entries swapped', x[:o + 10] + x[o + 10 + ent:o + 10 + 2 * ent] + x[o + 10:o + 10 + ent] + x[o + 10 + 2 * ent:]),
                                ('slots swapped', x[:oV + 24] + x[oV + 57:oV + 90] + x[oV + 24:oV + 57] + x[oV + 90:]), ('reply of another', rep[b])] \
                        + [('byte %d' % k, flip(x, k, bit)) for bit in (1, 128) for k in [*range(o, o + 10), *range(oV - 1, oV + 24)] + [o + 10 + ent * j + u for j in range(T.w) for u in range(9)]
                           + [oV + 24 + 33 * j for j in range(T.w - 1)]]: none(what, 'phase', y)
                if r == 1:
                    for y in [flip(sm, k, 1 << k % 8) for k in range(64)] + [bytes(64), pr.sums[b], pr.vt[b, a]]: none('sum', 'phase', x[:-64] + y)
                else:
                    for lk in (4 ** n, 4 ** n + 1, 64, 128, 255): none('lk', 'phase', x[:2] + bytes([lk]) + x[3:])
                fg = lambda *k, **kw: h + forge(q0, pr, *k, **kw) + sm
                add = lambda k, d: {j: (v + (np.arange(c) == k) * (d(pt(j)) % P)) % P for j, v in e.items()}
                X = pt(a)
                for L in subsets(rnd, G, 200):
                    if len(L) == 2 * f - 1 or not L: none('count', 'phase', fg(e, L))
                y = fg(e, G[-2 * f:])
                for k in range(32): none('tag byte', 'phase', flip(y, len(y) - len(sm) - 32 + k, 1 << k % 8))
                none('tags on th_1', 'phase', fg(e, G, th=pr.th1)); none('tags on the next th', 'phase', fg(e, G, th=pr.th))
                for nm in (b'\13', b'\16', b'\20', b'\20\0', gv_name([y[3] for y in pr.picks][::-1])) + ((b'\15', gv_name([y[3] for y in pr.picks][:-1])) if r == 2 else ()): none('name', 'phase', fg(e, G, name=nm))
                none('own tags sent back', 'phase', x[:oV + 24] + b''.join(bytes([j]) + q0.etag(pr.F, pr.thE, a, j, vec(e[j])) for j in G) + sm)
                for k in range(c):
                    none('Own', 'phase', fg(add(k, lambda z: 1), G)); none('degree f + 1', 'phase', fg(add(k, lambda z: (z - X) * z ** f), G))
                    none('true tags on other entries', 'phase', fg(add(k, lambda z: z - X), [])[:oV] + x[oV:])
                    for j in W if k in (0, c - 1) else []:
                        none('Fit', 'phase', fg(add(k, lambda z: int(z == pt(j))), G)); none('Fit, no tag', 'phase', fg(add(k, lambda z: int(z == pt(j))), set(G) - {j}))
                passes = lambda what, y: check(what, w.call(w.copy(q0, 2), 'phase', y)[0])
                for L in (G[:2 * f], G[-2 * f:], rnd.sample(G, 2 * f))[:3 if full else 1]: passes('2f tags', fg(e, L))
                if T.w > 2 * f + 1: passes('one false tag', flip(x, oV + 25))
                passes('other values', fg(add(c - 1, lambda z: (z - X) * (z + 1) ** (f - 1)), G))
                if r == 2:
                    for lk in (0, 1, 4 ** n // 2, 4 ** n // 3): passes('lk', x[:2] + bytes([lk]) + x[3:])
                    edge = [v % P for k in (0, 1, 66, 67, 104, 105, 120, 121, 122) for d in (-1, 0, 1) for v in (WLO + min((k + 1) << 27, P) - 1 + d, WHI + (k << 27) - 1 + d, (k << 27) + d)] + [0, P - 1]
                    rnd.shuffle(edge)
                    for u in range(0, len(edge) - c + 1, c) if chals == (0,) else (0,):     # values at the ends of the window
                        d = mul((arr(edge[u:u + c]) - pr.v) % P, pow(X, -1, P))
                        passes('window', fg({j: (v + mul(d, (X - pt(j)) % P)) % P for j, v in e.items()}, G))
                return
            for j in range(len(pr.parts)):
                y = pr.check_inp(a, j, pr.parts[j])
                check('check', w.call(q0, 'phase', y)[0] == bytes(32 * len(G)))
                v = decP(y[3:], 11 * len(G))
                for k in range(len(v)) if j == 0 else (0, len(v) - 1):
                    o = w.call(q0, 'phase', y[:3] + encP((v + (np.arange(len(v)) == k)) % P))[0]
                    check('ticket', [u for u in range(len(G)) if any(o[32 * u:32 * u + 32])] == [k // 11])
            for j in range(3):
                for xs in (0, 1, P - 1, 12345):
                    for dr in (0, 1):
                        o = w.call(q0, 'phase', t1 + bytes([3, j]) + encP(cat(*[cat([xs], term(q0.k[k], q0.rid, *((a, k), (k, a))[dr], p, j, xs)) for k in G])))[0]
                        check('check on any x', len(o) == 32 * len(G) * (j < n) and any(o) == (dr and j < n))
            for z in (y[:-1], y + b'\0', y[:3], y[:2], y[:2] + y[3:], y[:2] + bytes([n]) + y[3:], y[:2] + b'\3' + y[3:], y[:2] + b'\x80' + y[3:], y[:2] + b'\xff' + y[3:], y[:3] + encP([P, 0]) + y[12:],
                      y[:3] + encP([0, P]) + y[12:], flip(y, 11, 128), y[:-5] + b'\xff' * 5, flip(y, len(y) - 1, 128)): none('check, form', 'phase', z)
            w.call(q0, 'phase', y[:3] + bytes(len(y) - 3))
            for g in range(2 * n):
                one('key of challenge', t1 + bytes([g, g % 2 ^ full]) + encP(keys[g]), 1, g // 2, pr.encresps[a][g] * (g % 2 ^ full))
                one('key of the twin', t1 + bytes([g, g % 2]) + encP(keys[g ^ 1]), 2, 9)
            if chals != (0,): return
            for k in range(10): one('false key', x[:2] + bytes([k % 2]) + encP((keys[g0] + (np.arange(10) == k)) % P), 2, 9)
            for what, v in (('another holder', pr.keys[b]), ('another challenge', keys[2]), ('a part', q0.key(p, 0, 0)), ('another phase', q0.chal_key((p + 1) % 24, 0)), ('zeros', keys[0] * 0)):
                one('key of ' + what, x[:2] + b'\1' + encP(v), 2, 9)
        check('same end', trial(I, m, A, faults).sig == true.sig)
        print(name, I, 'challenge', g0, len(w.calls), 'calls, %.0f s' % (time.time() - t0), flush=True)

    # four phases side by side, in changing orders, begun in another order at each holder; replies under the number of another phase
    Is, a = [[0, 1, 2, 1040], [3, 4, 5, 1024], [6, 1031], [7, 8, 1025]], W[1]
    prs = [PhaseCoord(rl, ps[a].pk, I, M + bytes([u]), A=(W + W)[u:u + T.T]) for u, I in enumerate(Is)]
    msgs, ask = {u: {} for u in range(4)}, lambda i, e, x: w.call(ps[i], e, x)[0]
    for i in W:
        for u in rnd.sample(range(4), 4): msgs[u][i] = w.call(ps[i], 'begin' if i in prs[u].A else 'assist', prs[u].inp, prs[u].M)[0]
    rl.unused -= {c for I in Is for c in I}
    for u in (0, 1, 3, 2, 1, 3, 3, 0, 2, 1, 0, 2):
        r, rep = prs[u].r, prs[u].round(msgs[u], ask)
        for v in range(4):
            if v != u and r < 3: check('crossed', w.call(ps[a], 'phase', bytes([prs[v].p]) + rep[a][1:]) == EMPTY)
            if v != u and r == 3 and a in rep: q = w.copy(ps[a]); w.call(q, 'free', bytes([prs[v].p]) + rep[a][1:]); w.call(q, 'begin', rq([20, 1039]), M)
            w.call(ps[a], 'phase', bytes([prs[v].p, 0]) + b''.join(msgs[v].get(j, bytes(128))[64 * prs[v].G(j).index(a):][:64].ljust(64) for j in prs[v].G(a)))
        msgs[u] = {i: w.call(ps[i], 'free' if r == 3 else 'phase', rep.get(i, prs[u].notice()))[0] for i in W}
        if r == 3:
            good(prs[u])
            rl.unused |= set(prs[u].back)
            good(w.online(ps, rl, next_codes(rl, 2), M))    # reclaimed nonces sign while other phases stand
    check('same codes', all(ps[i].unused == rl.unused and not ps[i].dead for i in W))
    chals = [pr.j for pr in prs]
    # the rest of the batch: notices in place of replies and keys, then one holder gets a false key
    for n in range(40):
        I = next_codes(rl, 1 + n % 3)
        def cut(r, rep, pr):
            if r == n + 1: rep.clear()
            if r == 3 and n > 3 and pr.back: rep[a] = flip(rep[a], 3)
        pr = w.online(ps, rl, I, M + b'rest', watch=cut)
        good(pr); chals.append(pr.j)
        check('codes', ps[W[0]].unused == rl.unused)
        if ps[a].dead: break
    check('after a false key', (w.online(ps, rl, next_codes(rl, 2), M).j is not None) == (T.w > t))
    w.close()
    print('phases', name, chals, len(w.calls), 'calls, %.0f s' % (time.time() - t0), flush=True)

def nopair(name):
    """Lists without a pair, or with the first pair at the last candidates. A request alone gives this once in some 10^8, so holder 0 (f = 1) gets an
    echo loaded under forged tags whose w_a are moved by small steps, each of which changes one of the 32 candidates."""
    w, ps, msgs, rl = resume(name, 'nopair', False)
    T, F, M, q = rl.T, rl.T.form(20), b'\0\0no pair', ps[0]
    W, r2, mu = T.W, copy.copy(rl), H(H(q.pk) + b'\0\0no pair')
    x, (t0, t1) = r2.round(msgs)[0], mldsa.pick_tables(T.rho)
    seeds = lambda p: {i: ps[i].uni[10 * p:10 * p + 10] for i in W}
    def first(v):
        """The number of the candidate that closes the first pair (32: none), and the candidates."""
        base = mldsa.rd14(v % Q).astype(np.uint16)
        top = [int(k) for k in np.argsort(scores(base, t0, t1, mldsa._COST), kind='stable')[:32]]
        got = moulin._pick(T.rho, mu, base.tobytes())
        return 32 if got is None else top.index(got[1][0]), np.array([(base.astype(I64) + t0[k % 512] + t1[k // 512] + 512) % 1024 for k in top])
    R, move, cases = F.read_CV(Reader(x), 0), np.zeros((32, 1024), I64), ((0, 1, 32), (0, 3, 32), (1, 3, 32), (2, 3, 32), (1, 2, 31), (0, 1, 31), (2, 3, 30))
    for p, (j, n, aim) in enumerate(cases):
        v = r2.w[3 * p + j] + mldsa.mul_a(T.rho, shift_d(fit({i: vec(y) for i, y in seeds(p).items()}, W, 1), j))
        now, c = first(v)
        while now != aim:
            k = now if now < aim else aim
            u = w.rnd.choice(np.flatnonzero((c[k] < 12) | (c[k] > 1011)))
            d = 512 * (-c[k, u] - 1 if c[k, u] < 12 else 1024 - c[k, u]) * (1 if u % 2 else -1)
            y = v.copy()
            y[u | 1] += d; y[u & ~1] -= d
            new, c2 = first(y)
            if now <= new or new == aim: v, now, c = y, new, c2; move[3 * p + j, u // 2] += d
    e = {i: (y[0], (y[1] + arr(move) * (pt(i) - 1)) % Q) for i, y in R['e'].items()}
    V, L = bytes(22) + encT({i: q.etag(F, q.th, i, 0, e[i]) for i in W[1:]}), len(x) - 64 * T.w
    w.call(q, 'step', encV(NONE) + encE(e) + b'\0' + V + x[L - 64:L] + C(85, b'', b'\x40' + x[L - 64:L] + V) + x[L + 64:])
    for p, (j, n, aim) in enumerate(cases):
        own = q.seed[p]
        check('begin', w.call(q, 'begin', request(W, W, [*range(3 * p, 3 * p + n), 1024 + p]), M)[0])
        y, e = dict(q.phases[p]), {i: ps[i].uni[10 * p:10 * p + 10] if i else own for i in W}
        rep = lambda e: bytes([p, 1]) + forge(q, None, e, W, y['th'], b'\15') + y['sum']
        for _ in range(2 if aim == 32 else 1): check('no pair', bool(w.call(q, 'phase', rep(e))[0]) == (aim < 32))
        if aim < 32: continue
        gone = lambda: all(w.call(q, 'begin', request(W, W, I), M) == EMPTY for c in range(3 * p, 3 * p + n) for I in ([c + 32, 1040], [c, 1040], [30, 1024 + p]))
        check('no item returns', gone())
        check('still at turn 1', len(w.call(q, 'phase', bytes([p, 0]) + b''.join(q.vt(y['th1'], i, 0) for i in W[1:]))[0]) == 80)
        if p % 2: w.call(q, 'free', bytes([p, 6, 0]) + bytes(45))
        check('no item returns', gone())
        check('another seed', bool(w.call(q, 'phase', rep({i: (v + pt(i) - 1) % P for i, v in e.items()}))[0]) == (p % 2 == 0))
    check('alive', w.call(q, 'begin', request(W, W, [30, 1040]), M)[0])
    w.close()
    print('nopair', name, 'steps', np.count_nonzero(move, axis=1), flush=True)

def hears():
    """All kinds of hear, on stored shares with chosen keys (the values in a stored share are not tested)."""
    w = World(77, at('hears.bin'))
    rnd = w.rnd
    put = lambda x, o, b: x[:o] + bytes(b) + x[o + len(b):]
    for hd, i, j in (((7, 3, 1, 5, 3), 3, 1), ((1 << 63 | 5, 2, 1, 3, 2), 0, 2), ((258, 5, 2, 7, 4), 2, 6), ((0, 127, 63, 128, 127), 127, 64), ((3, 128, 1, 128, 128), 9, 127)):
        d, _, f, N, _ = hd
        big, name, junk, salt = N > 9, rnd.randbytes(64), rnd.randbytes(8736), rnd.randbytes(8)
        key = lambda a, b: H(salt + lohi(a, b))             # also for the own slot and for slots from N on, which are never read
        F = lambda l: (name + junk + head(hd) + bytes([l]), b'\xff' * 23232 + b''.join(key(l, u) for u in range(128)))
        ask = lambda l, kind, rest=b'': w.hear(l, name + bytes([l, kind]) + rest, *F(l))
        nt = lambda dg, a, b, who: note(key(a, b), d, name, dg, a, b, who)
        rest = [l for l in range(N) if l not in (i, j)]
        l0, y = rest[0], rnd.randbytes(64)
        slots = lambda dg, L, who=i, to=j: b''.join(nt(dg, l, to, who) if l in L else bytes(32) for l in range(N))
        for l in (i, j, l0): check('row', len(ask(l, 0)) == 96 * (N - 1))
        check('row, long', not ask(i, 0, b'\0'))
        row = ask(i, 0)
        dg = C(71, b'', b'\2' + name + bytes([i]) + row[:64 * (N - 1)])
        check('note of a row', ask(j, 4, bytes([i]) + dg + put(bytes(32 * N), 32 * i, row[64 * (N - 1) + 32 * (j - (j > i)):][:32])) == b'\1')
        def claim(ty, X, true, a=i, b=j):
            """st and the ticket; true: tau is the value."""
            pre, z = b'\5' + name + bytes([a, b]) + prog_hash(key(a, b), name, a, b)[:64] + bytes([ty]) + y + X, (64, 32, 192, 45)[ty]
            if ty == 0: v = C(83, C(81, key(a, b), y + bytes([b, a]) + X, 64), y + bytes([b, a]))
            if ty == 1: v = C(74, key(a, b), y + bytes([b, a]) + X, 32)
            if ty == 2: v = prog_hash(key(a, b), y, a, b)
            if ty == 3:
                base = (1 << 18) * (1 if a < b else 2) + 8192 * X[0] + 7680
                az = values(75, key(a, b), y + lohi(a, b) + b'\0', 80 + 20 * X[1], 0, base)[-20:]
                v = encP((mul(az[:10], num(X[2:]) % P) + az[10:]) % P)
            tau = v if true is True else flip(v, true % z, 1) if isinstance(true, int) else true(v)
            vals = decP(tau, 10) if ty == 3 else None
            return pre + tau, (ticket(key(a, b), y, a, b, X[0], X[1], cat([num(X[2:])], vals)) if vals is not None else bytes(32 * (ty == 3)))
        def both(what, ok, ty, X, edit=lambda s: s):
            """A claim of this form is accused if tau is false and shown if it is true, or (not ok) neither."""
            for true in (True, 0):
                st, tk = claim(ty, X, true)
                st = edit(st)
                dg = C(71, b'', st)
                check('accuse %s ty %d' % (what, ty), ask(i, 1, st + tk) == b''.join(nt(dg, i, l, i) for l in range(N) if l != i) * (ok and not true))
                check('show %s ty %d' % (what, ty), ask(j, 3, st + slots(dg, [i])) == key(i, j) * (ok and true))
        ch = lambda n: bytes(rnd.choice((0, 1, 255)) for _ in range(256 * n))
        v3 = encV(vec([1, P - 1, 0], [Q - 1, 5]))
        forms = ((0, b'\2'), (1, b'\15' + v3), (2, b''), (3, b'\5\1' + le(5, 12345)))
        for ty, X in forms:
            both('true', True, ty, X)
            for what, ed in [('first byte', lambda s, u=u: put(s, 0, [u])) for u in (1, 2, 0, 255)] + [('name', lambda s: flip(s, 1)), ('name', lambda s: flip(s, 64, 128)), ('fp', lambda s: flip(s, 67)),
                    ('fp', lambda s: flip(s, 130, 128)), ('short', lambda s: s[:-1]), ('long', lambda s: s + b'\0'), ('i + 128', lambda s: put(s, 65, [i + 128])), ('j + 128', lambda s: put(s, 66, [j + 128])),
                    ('swapped', lambda s: put(s, 65, [j, i])), ('cut', lambda s: s[:131]), ('cut', lambda s: s[:132]), ('empty', lambda s: b'')] \
                    + [('ty', lambda s, u=u: put(s, 131, [u])) for u in (0, 1, 2, 3, 4, 4 + ty, 128 + ty, 255) if u != ty]: both(what, False, ty, X, ed)
            for k in range((64, 32, 192, 45)[ty]) if not big else (-1,):
                st, tk = claim(ty, X, k)
                ok = ty < 3 or decP(st[-45:], 10) is not None
                check('each byte of tau', bool(ask(i, 1, st + tk)) == ok and not ask(j, 3, st + slots(C(71, b'', st), [i])))
            st, tk = claim(ty, X, 0)
            check('accuse elsewhere', not ask(j, 1, st + tk) and not ask(l0, 1, st + tk) and not ask(i, 1, st + (b'' if tk else bytes(32))))
            check('accuse oneself', not ask(i, 1, b''.join(claim(ty, X, 0, i, i))))
            if N < 128: check('accuse N', not ask(i, 1, b''.join(claim(ty, X, 0, i, N))))
            check('the other way', ask(j, 1, b''.join(claim(ty, X, 0, j, i))))
            st2, tk2 = claim(ty, X, lambda v: claim(ty, X, True, j, i)[0][-len(v):])
            check('value of the other way', bool(ask(i, 1, st2 + tk2)) == (ty != 2) == (not ask(j, 3, st2 + slots(C(71, b'', st2), [i]))))
            st = claim(ty, X, True)[0]
            dg = C(71, b'', st)
            check('show elsewhere', not ask(i, 3, st + slots(dg, range(N), to=i)) and not ask(l0, 3, st + slots(dg, range(N), to=l0)))
            s2 = claim(ty, X, True, j, j)[0]
            check('show oneself', not ask(j, 3, s2 + slots(C(71, b'', s2), range(N), who=j)))
            if N < 128: s2 = claim(ty, X, True, N, j)[0]; check('show N', not ask(j, 3, s2 + slots(C(71, b'', s2), range(N), who=N)))
            cases = [(slots(dg, L), i in L or len(set(L) - {j}) > f) for L in (subsets(rnd, range(N), 40 if ty == 0 else 6) if not big else [])
                     + [rest[:f], rest[-f:], rest[:f] + [j], rest[:f + 1], rest[-f - 1:], rest, [i], [], range(N)]]
            cases += [(slots(dg, range(N), who=j), 0), (slots(dg, range(N), who=l0), 0), (slots(flip(dg, 63), range(N)), 0), (b''.join(nt(dg, j, l, i) for l in range(N)), 0),
                      (b''.join(nt(dg, l, j, l) if l != i else bytes(32) for l in range(N)), 0), (put(nt(dg, i, j, i) * N, 32 * i, bytes(32)), 0), (nt(dg, l0, j, i) * N, 0),
                      (b''.join(note(key(l, j), d ^ 1 << 56, name, dg, l, j, i) for l in range(N)), 0)]
            cases += [(flip(slots(dg, [i]), 32 * i + k, 1 << k % 8), 0) for k in (range(32) if ty == 0 else (31,))] + [(flip(slots(dg, rest[:f + 1]), 32 * l0 + k), 0) for k in (0, 31)]
            for sl, ok in cases: check('slots', ask(j, 3, st + sl) == key(i, j) * ok and ask(j, 4, bytes([i]) + dg + sl) == bytes([ok]))
            sl = slots(dg, range(N))
            for x in (sl[:-1], sl + b'\0', sl[:-32], sl + bytes(32), b''): check('slots, length', not ask(j, 3, st + x) and not ask(j, 4, bytes([i]) + dg + x))
        for u in (0, 1, 2, 3, 4, 128, 255): both('w', u <= 2, 0, bytes([u]))
        for u in (*range(19), 141, 255): both('echo name %d' % u, u < 16 and u != 14, 1, bytes([u]) + v3)
        for n in range(9): both('gv count', n <= 6, 1, bytes([16, n]) + ch(n) + v3)
        for n, k, u in ((1, 0, 2), (1, 255, 254), (6, 1535, 128), (2, 256, 3), (3, 300, 127), (2, 7, 129)): both('gv byte', False, 1, bytes([16, n]) + put(ch(n), k, [u]) + v3)
        both('gv count, not the length', False, 1, b'\20\1' + ch(2) + v3); both('gv count, not the length', False, 1, b'\20\2' + ch(1) + v3)
        for v in (NONE, vec([7]), vec(q=[7]), vec([1, 2]), vec([i]), vec(range(14))): both('encV', True, 1, b'\0' + encV(v)); both('name 14', False, 1, b'\16' + encV(v))
        for v in (vec([P]), vec([0, P]), vec([P, 0]), vec([0, 0, 1 << 34]), vec(q=[Q]), vec([1], [0, 1 << 23])): both('range', False, 1, b'\1' + encV(v))
        both('top bits', False, 1, b'\1' + flip(v3, 16, 16))
        for k in range(8): both('counts', False, 1, b'\1' + flip(v3, k)); both('counts', False, 1, b'\1' + flip(v3, k, 128))
        for a, b in ((32768, 0), (0, 32768), (32768, 32768), (32769, 0), (0, 32769), (32767, 32769), (65536, 0)) if N in (5, 128) and f == 1 else ():
            both('size', max(a, b) <= 32768, 1, b'\20\6' + ch(6) + encV(vec(np.arange(a), np.arange(b))))
        for p, h, x in ((0, 0, 0), (23, 2, P - 1), (24, 0, 1), (31, 0, 1), (32, 0, 1), (255, 0, 1), (0, 3, 1), (0, 128, 1), (1, 255, 1), (0, 0, P), (0, 0, P + 1), (0, 0, 1 << 34), (0, 0, 1 << 39)):
            both('p, h, x', p < 24 and h < 3 and x < P, 3, bytes([p, h]) + le(5, x))
        X = forms[3][1]
        for ed in (lambda v: flip(v, 8, 128), lambda v: encP([P, 0]) + v[9:], lambda v: v[:36] + encP([0, P])):
            st = claim(3, X, ed)[0]
            xy = [12345] + [u & (1 << 34) - 1 for k in range(5) for u in (num(st[9 * k - 45:][:9]), num(st[9 * k - 45:][:9]) >> 34)]
            check('tau, range', not ask(i, 1, st + ticket(key(i, j), y, i, j, 5, 1, xy)) and not ask(i, 1, st + ticket(key(i, j), y, i, j, 5, 1, arr(xy) % P)))
        st, tk = claim(3, X, 0)
        xy = cat([12345], decP(st[-45:], 10))
        for x in [flip(tk, k, 1 << k % 8) for k in range(32)] + [bytes(32), tk[:-1], tk + b'\0', claim(3, X, True)[1], claim(3, X, 1)[1]] + [ticket(key(i, j), *z) for z in (
                (y, j, i, 5, 1, xy), (y, j, j, 5, 1, xy), (y, i, i, 5, 1, xy), (name, i, j, 5, 1, xy), (y, i, j, 1, 5, xy), (y, i, j, 5, 0, xy), (y, i, j, 4, 1, xy), (y, i, j, 5, 1, cat([1], xy[1:])))]:
            check('ticket', not ask(i, 1, st + x))
        dg = rnd.randbytes(64)
        for me in (l0, j):
            x = nt(dg, i, me, i)
            wt = lambda a, b, g=dg, z=x: ask(me, 2, bytes([a, b]) + g + z)
            check('witness', wt(i, j) == b'\1' + nt(dg, me, j, i) * (me != j))
            for z in [flip(x, k, 1 << k % 8) for k in range(32)] + [bytes(32), nt(dg, me, i, i), nt(dg, i, me, me), nt(dg, i, me, j), nt(dg, i, l0 + j - me, i)]: check('witness, false', wt(i, j, z=z) == b'\0')
            check('witness, dg', wt(i, j, flip(dg, 0)) == wt(i, j, flip(dg, 63)) == b'\0')
            check('witness, tests', not any((wt(i, i), wt(me, i, z=nt(dg, me, me, me)), wt(me, me), wt(i, N), wt(i, 128 + j), wt(i + 128, j), wt(N, j, z=nt(dg, N, me, N)), wt(i, 255), wt(i, j, z=x[:-1]),
                                             wt(i, j, z=x + b'\0'), wt(i, j, z=b''), ask(me, 2))))
            check('held, tests', not any(ask(me, 4, bytes([u]) + dg + slots(dg, range(N), u, me)) for u in (me, N, 128 + i, 255)) and not ask(me, 4) and not ask(me, 4, bytes([i])))
        st = claim(0, b'\0', True)[0]
        for kind, me, x in ((0, i, b''), (1, i, claim(0, b'\0', 0)[0]), (2, j, bytes([i, j]) + dg + bytes(32)), (3, j, st + slots(C(71, b'', st), [i])), (4, j, bytes([i]) + dg + bytes(32 * N))):
            a, (m, s) = name + bytes([me, kind]) + x, F(me)
            check('true', w.hear(me, a, m, s))
            for u in {0, 1, 2, 3, 4, 5, 8 + kind, 128 + kind, 255} - {kind}: check('kind', not ask(me, u, x) or (N, u, kind) == (1, 2, 4))
            for z in ((flip(a, 0), m, s), (flip(a, 63), m, s), (a, flip(m, 5), s), (put(a, 64, [l0]), m, s), (put(a, 64, [me + 128]), m, s), (a, put(m, 8812, [l0]), s), (put(a, 64, [N]), put(m, 8812, [N]), s),
                      (put(a, 64, [me + 128]), put(m, 8812, [me + 128]), s), (a[:65], m, s), (a[:64], m, s), (b'', m, s), (a, m[:-1], s), (a, m + b'\0', s), (a, b'', s), (a, m, s[:-1]), (a, m, s + b'\0'), (a, m, b''),
                      (a, bytes(1568) + m, bytes(1632) + s)): check('file', not w.hear(me, *z))
            for h in heads(*hd[1:]): check('head %s' % (h,), not w.hear(me, a, put(m, 8808, h), s))
    w.close()
    print('hears', len(w.calls), 'calls', flush=True)

def heads(T, f, N, b):
    """Bytes of heads that fail: with the same N, then some that change N."""
    n0, g = max(T, 2 * f + 1), 192 + f
    return [(T, f, N, b), (T, 192, N, b), (T, 0, N, b), (T, 127, N, b), (min(128 + T, 255), f, N, b), (f, g, N, min(b, 2 * f + 1)), (0, g, N, f + 1), (N + 1, g, N, b), (255, g, N, b), (T, g, N, f), (T, g, N, 0),
            (T, g, N, n0 + 1), (T, g, N, 255), (T, g, N, min(128 + b, 255)), (N, (192 + (N + 1) // 2) % 256, N, N), (T, 191, N, b), (T, 128 + f, N, b), *[(N, 255, N, N), (128, 255, N, 128)] * (N < 127), (min(128 + T, 255), g, N, b),
            (T, g, n0 - 1, b), (T, g, 129, b), (T, g, 255, b), (T, g, 0, b), (255, 255, 255, 255)]

def shifts():
    """A dealer adds 1 to a value that it sends; the check must stop the run before locked.
    The last value of round 5 of a packed batch is the top digit product of a candidate: by the data, the test of the bits may stop the run at 11."""
    c = com('2of7')
    for kind, r_bad, part, n, stop in (('keygen', 6, 'sum', 0, [22]), ('keygen', 5, 'sum', 3900, [22]), ('keygen', 24, 'sum', 5, [27]), ('keygen', 26, 'entry', 0, [26]), ('packed', 5, 'give', 0, [17]), ('packed', 5, 'give', -1, [11, 17]),
                                       ('packed', 7, 'sum', 0, [17]), ('packed', 11, 'give', -1, [17])):
        name = 'emit_' + kind
        good = getattr(Proc, name)
        def cheat(s, r):
            o = good(s, r)
            if r == r_bad and s.i == 1: m = int(r == 26); o[part][m][n] = (o[part][m][n] + 1) % (Q if m else P)
            return o
        setattr(Proc, name, cheat)
        w = World(9)
        try:
            if kind == 'keygen' and r_bad == 24:
                st = {i: w.start(i, 'keygen', b'', ek + bytes([i]) + w.description(c), sec, w.coins()) for i, (ek, sec) in enumerate(c['parties'])}
                w.drive(st[0][0].T, st, dict(c, files={}))
            elif kind == 'keygen': w.keygen(dict(c))
            else: w.batch(c, list(range(7)), 3, 3)
        except AssertionError: pass
        setattr(Proc, name, good)
        check('shift in %s round %d' % (kind, r_bad), getattr(w, 'failed', 0) in stop)
        print('shift', kind, r_bad, 'stopped at', getattr(w, 'failed', None), flush=True)

def committees():
    """One party is given a description that differs in T, in b or in the key of a third party; the coordinator cannot open round 3."""
    c = com('2of7')
    for kind, who in (('keygen', 4), ('reshare', 0), ('reshare', 129)):
        for what in ('none', 'threshold', 'overlap', 'key'):
            w = World(11, os.path.join(OUT, 'committee-%s-%d-%s.bin' % (kind, who, what)) if what != 'none' else None)
            new = dict(c, files={}) if kind == 'keygen' else w.committee(c['head'][0] + 1, 3, 1, 5, 3)
            true, odd = World.description(new), bytearray(World.description(new))
            if what == 'threshold': odd[8] = 4
            if what == 'overlap': odd[11] = 2
            if what == 'key': odd[12 + 1568 * 3:12 + 1568 * 4] = w.committee(0, 3, 1, 1, 2)['parties'][0][0]
            start = w.start
            w.start = lambda m, e, inp, msg, *a: start(m, e, inp, msg.replace(true, bytes(odd)) if m == who else msg, *a)
            last = []
            def watch(r, ps, msgs, rl):
                last.append(r)
                if r > 3: raise Stop()
            try: w.keygen(new, watch=watch) if kind == 'keygen' else w.reshare(c, [0, 1, 2, 3], new, watch=watch)
            except (Stop, AssertionError, AttributeError): pass
            w.close()
            check('committee %s %d %s' % (kind, who, what), last[-1] == (4 if what == 'none' else 3))
            print('committee', kind, who, what, 'last round', last[-1], flush=True)

def kem_test():
    import mlkem as slow
    r = random.Random(5)
    for _ in range(5):
        ek, dk = slow.keygen(r.randbytes(32), r.randbytes(32))
        m, junk = r.randbytes(32), r.randbytes(1568)
        key, ct = slow.encaps(ek, m)
        check('kem', mlkem.encaps(ek, m) == (key, ct) and mlkem.decaps(dk, ct) == key and mlkem.decaps(dk, junk) == slow.decaps(dk, junk))
        check('kem check', mlkem.check_ek(ek) and not mlkem.check_ek(b'\xff\xff' + ek[2:]) and not slow.check_ek(b'\xff\xff' + ek[2:]))

def hint_test():
    """The verifier takes signatures of a stock library, and no other encoding of their hints."""
    from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA87PrivateKey as Key
    key = Key.from_seed_bytes(bytes(32)); pk = key.public_key().public_bytes_raw(); mu, K, seen = H(H(pk) + b'\0\0m'), mldsa.KAY, [0, 0]
    while min(seen) < 3:
        sig = key.sign(b'm'); at = len(sig) - K - mldsa.OMEGA; other = [sig[:-1], sig[:99], sig + b'\0', sig[:-1] + bytes([mldsa.OMEGA + 1]), sig[:-1] + b'\xff']
        if sig[-K] > 1: seen[0] += 1; other.append(sig[:at] + sig[at + 1:at + 2] + sig[at:at + 1] + sig[at + 2:])      # falling indices
        if sig[-1] < mldsa.OMEGA: seen[1] += 1; other.append(sig[:-K - 1] + b'\1' + sig[-K:])      # padding that is not zero
        check('hints', moulin.verify(pk, mu, sig) and not any(moulin.verify(pk, mu, x) for x in other))

if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    parts = dict(kem=lambda: (kem_test(), hint_test()), starts=starts, firsts=firsts, faults=faults, committees=committees, shifts=shifts, hears=hears)
    parts.update({n: functools.partial(com, n) for n in [*KEYS, *MOVES]})
    parts.update({'%s@%s' % (n, g.__name__): functools.partial(g, n) for n in BATCHES for g in (honest, plays, loaded, phases)})
    parts.update({n + '@nopair': functools.partial(nopair, n) for n in ('3of4-w4', '2of6-gaps')})
    for a in sys.argv[1:] or parts: parts[a]()
    if SIGS and os.environ.get('BC_JAR'): check('second verifier', all(stock.bouncy(SIGS))); print(len(SIGS), 'signatures under both verifiers')
    print('FAILED %s' % bad if bad else 'all passed')
    sys.exit(bool(bad))
