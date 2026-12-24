"""Self-test of moulin.py. Arguments: parts to run, as name or name:step (steps keygen, packed, reshare, after); default all.
Committees are kept between calls in the folder of the traces (TRACES, or one under ~/.cache), so that steps can run one at a time."""
import glob, hashlib, os, pickle, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE]
from moulin import *
import moulin, stock

OUT = os.environ.get('TRACES') or os.path.join(os.environ.get('XDG_CACHE_HOME') or os.path.expanduser('~/.cache'), 'threshold-ml-dsa', 'traces-' + hashlib.sha256(b''.join(open(f, 'rb').read() for f in sorted(glob.glob(HERE + '/*.py')))).hexdigest()[:12])
CASES = {   # T, f, N; packed (kappa, w, S); resharing (S, new committee); batch after it
    '3of5': dict(c=(3, 1, 5), six=True, packed=(2, 3, None), new=([1, 2, 4], (5, 2, 7)), after=dict(kappa=2, w=5)),
    '3of7': dict(c=(3, 1, 7), packed=(3, 5, None), new=(None, (3, 1, 5)), after=dict(kappa=2, w=4)),
    '5of9': dict(c=(5, 2, 9), packed=(3, 6, None), new=([0, 1, 2, 3, 4], (3, 1, 11)), after=dict(kappa=4, w=5, S=[0, 1, 2, 4, 5, 6, 7, 9, 10])),
    '3of15': dict(c=(3, 1, 15), packed=(7, 4, None), new=(None, (3, 1, 3))),
    '17of25': dict(c=(17, 8, 25), packed=(5, 17, None), new=(list(range(3, 22)), (17, 8, 25)), after=dict(kappa=5, w=17)),
}
bad, SIGS = [], []
def check(what, ok):
    if not ok: bad.append(what); print('FAIL', what, flush=True)

def step(name, st):
    k, path = CASES[name], lambda e: os.path.join(OUT, '%s-%s.%s' % (name, st if e == 'bin' else e, 'bin' if e == 'bin' else 'pickle'))
    load = lambda e: pickle.load(open(path(e), 'rb'))
    if st not in ('keygen', 'reshare') and st not in k: return
    t, seed = time.time(), sum(map(ord, name + st))
    if st == 'keygen':
        o = run('keygen', dict(zip('TfN', k['c']), path=path('bin')), seed)
        pickle.dump(o['committee'], open(path('old'), 'wb'))
        ps = o['procs']
        s = cen(fit({i: p.share for i, p in ps.items()}, list(ps), k['c'][1]), P)
        check('key', abs(s[:2048]).max() == 2 and (mldsa.img(ps[0].rho, s[:2048]) == ps[0].t).all() and len(set(o['world'].reports.values())) == 1)
    if st == 'packed': o = run('packed', dict(committee=load('old'), kappa=k['packed'][0], w=k['packed'][1], S=k['packed'][2], K=k.get('K', 4), path=path('bin')), seed)
    if st == 'reshare':
        o = run('reshare', dict(committee=load('old'), S=k['new'][0], new=k['new'][1], path=path('bin')), seed)
        check('resharing', o['coord'] is not None and len(set(o['world'].reports.values())) == 1)
        pickle.dump(o['committee'], open(path('new'), 'wb'))
    if st == 'after':
        o = run('packed', dict(k['after'], committee=load('new'), path=path('bin')), seed)
        check('same key', all(pk == load('old')['files'][0][0][64:1376] for pk, _, _ in o['sigs']))
    if st == 'packed' and k.get('six'):
        check('six phases', len(o['ends']) >= 6 and any(c >= 32 for I, *_ in o['ends'] for c in I[:-1]))
        check('signature on a returned nonce', any(ok and I[j // 2] >= 32 for I, _, j, ok, _ in o['ends']))
    SIGS.extend(o['sigs'])
    for pk, M, sg in o['sigs']: check('stock verifier', stock.pyca(pk, M, sg) and not stock.pyca(pk, M + b'!', sg))
    print(name, st, '%.1f s' % (time.time() - t), o['ends'], flush=True)

def faults():
    """Calls off the honest path at 3 of 7, on clones of processes; each clone replays nothing and is not traced but close and handed."""
    c = pickle.load(open(os.path.join(OUT, '3of7-old.pickle'), 'rb'))
    for r_end in (2, 3, 6):
        w = World(r_end, os.path.join(OUT, '3of7-close-handed-%d.bin' % r_end))
        class Stop(Exception): pass
        def watch(r, ps, msgs, rl):
            if r < r_end: return
            G = rl.T.places
            if r >= 3:
                tags = lambda j: b''.join(msgs[i][48 * [x for x in G if x != i].index(j):][:48] for i in G if i != j)
                check('handed, true tags', ps[0].copy().call('handed', tags(0)) == EMPTY)
                check('handed, false tag', w.call(ps[4], 'handed', tags(4)[:48] + bytes(48) + tags(4)[96:]) == (b'\1', b''))
                rep = copy.copy(rl).round(msgs)[1]
                p = ps[1].copy()
                check('short reply', p.call('step', rep[:-1]) == EMPTY and not p.dead)
                check('false list', p.call('step', rep[:-448] + bytes(448)) == EMPTY and p.dead)
            out = {i: (ps[i].copy().call('close') if i == 4 else w.call(ps[i], 'close'))[0] for i in G}
            if r < 3:
                _, inside = Coord.unseal(out, G, rl.rid, 1, G)
                check('close', all(inside[i] == b''.join(ps[i].seeds) + b''.join(ps[i].rk[j] for j in sorted(ps[i].rk)) for i in G))
            raise Stop()
        try: w.batch(c, list(range(7)), 32, 3, 5, watch=watch)
        except Stop: w.close()
    print('faults done', flush=True)

def phases(packed):
    """Online calls off the honest path at 3 of 7; faults that end a process run on clones."""
    c = pickle.load(open(os.path.join(OUT, '3of7-old.pickle'), 'rb'))
    w = World(21 + packed, os.path.join(OUT, '3of7-phases-%d.bin' % packed))
    ps, rl = w.batch(c, list(range(7)), 32, 3, 4)
    W, M = rl.T.W, b'\0\0phase'
    a, b = W[0], W[1]
    flip = lambda x, o: x[:o] + bytes([x[o] ^ 1]) + x[o + 1:]
    state = lambda p: (p.dead, sorted(p.unused), sorted(p.nonces), [x['r'] for x in p.phases])
    s0 = state(ps[a])
    for I in ([], [0], [1024], [0, 1], [1, 0, 1024], [0, 0, 1024], [0, 32, 1024], [0, 1024, 1025], [0, 1, 2, 3, 1024], [32, 1024], [0, 1048], [0, 1056]):
        check('begin %s' % I, w.call(ps[a], 'begin', enc_codes(I), M) == EMPTY and state(ps[a]) == s0)
    check('begin, odd length', w.call(ps[a], 'begin', enc_codes([0, 1024])[:-1], M) == EMPTY and state(ps[a]) == s0)
    check('begin, 255', w.call(ps[a], 'begin', enc_codes([0, 1024]), b'\xff') == EMPTY and state(ps[a]) == s0)
    check('free, no phase', w.call(ps[a], 'free', bytes([0, 6]) + bytes(45)) == EMPTY and state(ps[a]) == s0)
    def on_copy(what, entry, inp, reply, dead):
        p = ps[a].copy()
        before = state(p)
        check(what, p.call(entry, inp) == (reply, b'') and p.dead == dead and (dead or state(p) == before))
    def faults(r, rep, pr, t):
        x = t + rep[a]
        if r < 3:
            tail = 48 if r == 1 else 0
            on_copy('short reply', 'phase', x[:-1], b'', False)
            on_copy('long reply', 'phase', x + b'\0', b'', False)
            on_copy('other phase', 'phase', b'\x09' + x[1:], b'', False)
            on_copy('false tag', 'phase', flip(x, len(x) - tail - 1), bytes([W[-1]]), True)
            on_copy('own entry', 'phase', flip(x, 1 + 8 + 2 + 9), b'', True)
            on_copy('key before message 3', 'free', t + bytes([0]) + bytes(45), b'', False)
        if r == 1:
            on_copy('false sum', 'phase', flip(x, len(x) - 1), b'', True)
            on_copy('false sum and tag', 'phase', flip(flip(x, len(x) - 1), len(x) - 49), b'', True)
        if r == 3:
            on_copy('reply to message 3', 'phase', x, b'', False)
            on_copy('short free', 'free', x[:-1], b'', False)
            on_copy('free out of range', 'free', t + bytes([6]) + b'\xff' * 45, b'', False)
            for j in range(2 * len(pr.I)):
                true = (pr.keys[a][j] == ps[a].phases[t[0]]['keys'][j]).all()
                check('only the first accepted key opens', true == (j == pr.j))
                if j != pr.j: on_copy('sum at another position', 'free', t + bytes([j]) + encP(pr.keys[a][j]), b'', True)
            if pr.j < 6:
                on_copy('false key', 'free', flip(x, 2), b'', True)
                on_copy('key of another place', 'free', t + rep[b], b'', True)
                p = ps[a].copy()
                p.call('free', flip(x, 2)); v0 = p.verdict
                p.call('free', x)
                check('true key after a false one', not set(pr.back) & p.unused)
                p = ps[a].copy()
                p.call('free', x); v1, s1 = p.verdict, state(p)
                p.call('free', x)
                check('verdicts', (v0, v1, p.verdict) == (0, 1, None) and state(p) == s1 and set(pr.back) <= p.unused)
    seen = []
    def run_one(I, watch):
        pr, end = w.online(ps, rl, I, M, watch)
        seen.append((I, end, pr.j, pr.sig is not None))
        if pr.sig: SIGS.append((ps[a].pk, M, pr.sig)); check('stock verifier', stock.pyca(ps[a].pk, M, pr.sig))
        return pr
    run_one(next_codes(rl, 3), faults)
    check('same codes', all(ps[i].unused == rl.unused for i in W))
    # a notice after message 1, and one in place of the keys: no item returns
    class Stop(Exception): pass
    def early(r, rep, pr, t):
        for i in W: w.call(ps[i], 'free', t + pr.notice()[i])
        check('phase after a notice', all(w.call(ps[i], 'phase', t + rep[i]) == EMPTY and not ps[i].dead for i in W))
        raise Stop()
    I = next_codes(rl, 1)
    try: run_one(I, early)
    except Stop: pass
    check('notice after message 1', all(ps[i].unused == rl.unused and I[0] % 32 not in ps[i].nonces for i in W))
    def late(r, rep, pr, t):
        if r == 3:
            true = dict(rep)
            rep.update(pr.notice()); pr.back = []
            p = ps[a].copy()
            p.call('free', t + rep[a]); s1 = state(p)
            p.call('free', t + true[a])
            check('key after a notice', state(p) == s1)
    I = next_codes(rl, 2)
    run_one(I, late)
    check('notice after message 3', all(ps[i].unused == rl.unused and not {x % 32 for x in I[:-1]} & set(ps[i].nonces) for i in W))
    # one party gets a false key: it ends, the others take the items back
    while True:
        I = next_codes(rl, 2)
        if I is None or len(I) < 3: print('no phase left for the false key'); break
        def one(r, rep, pr, t):
            if r == 3 and pr.j < 2: rep[a] = flip(rep[a], 2)
        pr = run_one(I, one)
        if pr.j < 2:
            check('false key to one', not set(pr.back) & ps[a].unused and set(pr.back) <= ps[b].unused and ps[a].verdict == 0 and ps[a].dead)
            break
    w.close()
    print('phases', 'packed' if packed else 'plain', seen, flush=True)

def overlap():
    """Two phases of one batch run side by side; a signer that shifts v or psi stops the others."""
    c = pickle.load(open(os.path.join(OUT, '3of7-old.pickle'), 'rb'))
    w = World(31, os.path.join(OUT, '3of7-overlap.bin'))
    ps, rl = w.batch(c, list(range(7)), 32, 3, 4)
    inner = []
    def watch(r, rep, pr, t):
        if r == 2: inner.append(w.online(ps, rl, [2, 3, 1024], b'\0\0inner')[0])
    outer = w.online(ps, rl, [0, 1, 1026], b'\0\0outer', watch)[0]
    for pr in (outer, inner[0]):
        check('overlap', pr.j is not None)
        if pr.sig: SIGS.append((ps[0].pk, pr.M, pr.sig)); check('stock verifier', stock.pyca(ps[0].pk, pr.M, pr.sig))
    w.close()
    for part in ('psi', 'v'):
        w = World(32)
        qs, rl = w.batch(c, list(range(7)), 32, 3, 4)
        if part == 'psi': qs[1].uni[0][3] = (qs[1].uni[0][3] + 1) % P
        else: qs[1].kits[0][1][0] = (qs[1].kits[0][1][0] + 1) % P
        good, fits = moulin.fit, []
        if part == 'psi':                                   # the coordinator passes the entries on without its own test
            moulin.fit = lambda e, G, d, *x, **k: good(e, G, d, *x, **k) if fits else good(e, G[:d + 1], d, *x, **k)
        pr = PhaseCoord(rl, qs[0].pk, [0, 1024], b'\0\0')
        rep = pr.round({i: p.call('begin', enc_codes([0, 1024]), b'\0\0')[0] for i, p in qs.items() if i < 4})
        moulin.fit = good
        out = {i: p.call('phase', b'\0' + rep[i])[0] for i, p in qs.items() if i < 4}
        if part == 'v': rep = pr.round(out); out = {i: p.call('phase', b'\0' + rep[i])[0] for i, p in qs.items() if i < 4}
        check('shift of ' + part, not any(out.values()) and all(p.dead for p in qs.values()))
    print('overlap', outer.j, inner[0].j, flush=True)

def shifts():
    """A dealer adds 1 to a value that it sends; the check must stop the run before locked.
    The last value of round 5 of a packed batch is the top digit product of a candidate: by the data, the test of the bits may stop the run at 11."""
    c = pickle.load(open(os.path.join(OUT, '3of7-old.pickle'), 'rb'))
    for kind, r_bad, part, n, stop in (('keygen', 6, 'sum', 0, [22]), ('keygen', 5, 'sum', 2100, [22]), ('keygen', 24, 'sum', 5, [27]), ('keygen', 26, 'entry', 0, [26]), ('packed', 5, 'give', 0, [17]), ('packed', 5, 'give', -1, [11, 17]),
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
            else: w.batch(c, list(range(7)), 32, 3, 3)
        except AssertionError: pass
        setattr(Proc, name, good)
        check('shift in %s round %d' % (kind, r_bad), getattr(w, 'failed', 0) in stop)
        print('shift', kind, r_bad, 'stopped at', getattr(w, 'failed', None), flush=True)

def committees():
    """One party is given a description that differs in the threshold or in the key of a third party; the coordinator cannot open round 3."""
    c = pickle.load(open(os.path.join(OUT, '3of7-old.pickle'), 'rb'))
    for kind, who in (('keygen', 4), ('reshare', 0), ('reshare', 129)):
        for what in ('none', 'threshold', 'key'):
            w = World(11, os.path.join(OUT, '3of7-committee-%s-%d-%s.bin' % (kind, who, what)) if what != 'none' else None)
            new = dict(c, files={}) if kind == 'keygen' else w.committee(c['head'][0] + 1, 3, 1, 5)
            true, odd = World.description(new), bytearray(World.description(new))
            if what == 'threshold': odd[8] = 4
            if what == 'key': odd[11 + 1184 * 3:11 + 1184 * 4] = w.committee(0, 3, 1, 1)['parties'][0][0]
            start = w.start
            w.start = lambda m, e, inp, msg, *a: start(m, e, inp, msg.replace(true, bytes(odd)) if m == who else msg, *a)
            last = []
            class Stop(Exception): pass
            def watch(r, ps, msgs, rl):
                last.append(r)
                if r > 3: raise Stop()
            try: w.keygen(new, watch=watch) if kind == 'keygen' else w.reshare(c, [0, 1, 2, 3], new, watch=watch)
            except (Stop, AssertionError, AttributeError): pass
            w.close()
            check('committee %s %d %s' % (kind, who, what), last[-1] == (4 if what == 'none' else 3))
            print('committee', kind, who, what, 'last round', last[-1], flush=True)
    w = World(12, os.path.join(OUT, '3of7-committee-blank.bin')); true, (ek, sec) = World.description(c), c['parties'][1]
    for key, ok in ((bytes(1184), False), (bytes(1152), False), (b'\x01\x1d\xd0' * 384, False), (bytes(1151) + b'\1', True)):
        check('blank line', bool(w.start(1, 'keygen', b'', ek + b'\1' + true[:11] + key + true[11 + len(key):], sec, w.coins())[1][0]) == ok)
    new, f = w.committee(c['head'][0] + 1, 3, 1, 5), c['files'][1]; inp = f[0][:64] + bytes([0, 0, 0, 4, 0, 1, 2, 3]) + f[0][64:-12]; (nek, nsec), aim = new['parties'][1], World.description(new)
    blank = lambda x, k: x if k is None else x[:11 + 1184 * k] + bytes(1184) + x[11 + 1184 * (k + 1):]
    for k, ok in ((None, True), (0, False), (1, False), (4, False)): check('blank new line, leave', bool(w.start(1, 'leave', inp, ek + f[0] + blank(aim, k), sec + f[1], w.coins())[1][0]) == ok)
    for k, j, ok in ((None, None, True), (0, None, False), (None, 3, False), (None, 4, True)):
        check('blank line, join', bool(w.start(129, 'join', inp, nek + b'\1' + blank(aim, k) + blank(true, j), nsec, w.coins())[1][0]) == ok)
    w.close()

def kem_test():
    import mlkem as slow
    r = random.Random(5)
    for _ in range(5):
        ek, dk = slow.keygen(r.randbytes(32), r.randbytes(32))
        m, junk = r.randbytes(32), r.randbytes(1088)
        key, ct = slow.encaps(ek, m)
        check('kem', mlkem.encaps(ek, m) == (key, ct) and mlkem.decaps(dk, ct) == key and mlkem.decaps(dk, junk) == slow.decaps(dk, junk))
        check('kem check', mlkem.check_ek(ek) and not mlkem.check_ek(b'\xff\xff' + ek[2:]) and not slow.check_ek(b'\xff\xff' + ek[2:]))

def empty():
    """Phases on the empty M': it is taken, and the signature passes Verify_internal."""
    c = pickle.load(open(os.path.join(OUT, '3of7-old.pickle'), 'rb'))
    w = World(77, os.path.join(OUT, '3of7-empty.bin')); ps, rl = w.batch(c, list(range(7)), 32, 3, 4); n = 0; pk = ps[rl.T.W[0]].pk
    for _ in range(3):
        pr, end = w.online(ps, rl, next_codes(rl, 3), b'', None)
        if pr.sig: n += 1; check('empty message verifies', moulin.verify(pk, H(H(pk) + b''), pr.sig) and not moulin.verify(pk, H(H(pk) + b'\0'), pr.sig))
    check('empty message signs', n > 0); w.close(); print('empty', n, flush=True)

def hint_test():
    """The verifier takes signatures of a stock library, and no other encoding of their hints."""
    from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA44PrivateKey as Key
    key = Key.from_seed_bytes(bytes(32)); pk = key.public_key().public_bytes_raw(); mu, K, seen = H(H(pk) + b'\0\0m'), mldsa.KAY, [0, 0]
    while min(seen) < 3:
        sig = key.sign(b'm'); at = len(sig) - K - mldsa.OMEGA; other = [sig[:-1], sig[:99], sig + b'\0', sig[:-1] + bytes([mldsa.OMEGA + 1]), sig[:-1] + b'\xff']
        if sig[-K] > 1: seen[0] += 1; other.append(sig[:at] + sig[at + 1:at + 2] + sig[at:at + 1] + sig[at + 2:])      # falling indices
        if sig[-1] < mldsa.OMEGA: seen[1] += 1; other.append(sig[:-K - 1] + b'\1' + sig[-K:])      # padding that is not zero
        check('hints', moulin.verify(pk, mu, sig) and not any(moulin.verify(pk, mu, x) for x in other))

if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    for a in sys.argv[1:] or ['kem'] + list(CASES) + ['faults', 'phases', 'overlap', 'committees', 'shifts', 'empty']:
        if a == 'phases': phases(1); continue
        if a == 'overlap': overlap(); continue
        if a == 'shifts': shifts(); continue
        if a == 'committees': committees(); continue
        if a == 'kem': kem_test(); hint_test(); continue
        if a == 'empty': empty(); continue
        if a == 'faults': faults(); continue
        name, _, st = a.partition(':')
        for s in [st] if st else ['keygen', 'packed', 'reshare', 'after']: step(name, s)
    if SIGS and os.environ.get('BC_JAR'): check('second verifier', all(stock.bouncy(SIGS))); print(len(SIGS), 'signatures under both verifiers')
    print('FAILED %s' % bad if bad else 'all passed')
    sys.exit(bool(bad))
