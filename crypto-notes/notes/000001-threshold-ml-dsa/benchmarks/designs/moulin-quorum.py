#!/usr/bin/env python3
"""Costs of Moulin on a quorum and of chained Moulin, on the x86-64 binaries of the parties.

  moulin-quorum.py build PROGRAM WORK       link binary and coordinator of ../../machine/PROGRAM into WORK/PROGRAM
  moulin-quorum.py run PROGRAM WORK T f N OVERLAP M PACKING ABSENT BATCHES SEED
                                            one fresh key, whole batches used up by messages, one resharing; prints one JSON line
  moulin-quorum.py table FILE               pools the JSON lines of FILE by setting, and scales them to the yields pooled from moulin-quorum-yields.tsv
  moulin-quorum.py all WORK [CORES]         builds, makes all runs of PLAN and prints lines and tables

M parties make each batch of 32 nonces. On a quorum all M hold it; in chained Moulin (OVERLAP 0) the first T sign
and the others help.
ABSENT is 0, outK (K holders are not called) or muteK (K holders are called and never answer).
Needs gcc, as, make, numpy and the package cryptography with ML-DSA, which verifies each signature.
MACHINE names another folder of programs, THREADS the threads for the parties of a batch or key run."""
import json, os, re, resource, shutil, statistics, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
MACHINE = os.environ.get('MACHINE', HERE + '/../../machine')
ALL = Q65, Q87, C65, C44 = 'quorum-65', 'quorum-87', 'chained-65', 'chained-44'
# program, T, f, N, overlap, M, packing, absent, batches for each key, keys, threads
PLAN = [(p, 67, 33, 100, o, 100, 16, '0', 1, 1, 1) for p, o in ((Q65, 67), (C65, 0))] + [
    (p, 17, 8, 25, o, 25, 5, '0', 1, 1, 1) for p, o in ((Q65, 17), (C65, 0), (Q87, 17))] + [(C44, 17, 8, 25, 0, 25, 5, '0', 2, 2, 1)] + [
    (Q65, 17, 8, 25, o, 25, 5, a, 1, 1, 1) for o, a in ((17, 'out4'), (17, 'mute4'), (9, 'out8'))] + [
    (C65, 3, 1, 5, 0, 5, 2, '0', 4, 1, 1), (C44, 3, 1, 5, 0, 5, 2, '0', 2, 1, 1)]

def build(program, work):
    out = os.path.abspath(work) + '/' + program
    subprocess.run(['make', '-s', '-C', MACHINE + '/' + program + '/moulin/binary', 'OUT=' + out, out + '/lib.so', out + '/coord.so'], check=True)

def run(program, work, T, f, N, overlap, m, kap, absent, batches, seed):
    sys.dont_write_bytecode = True
    sys.path.insert(0, MACHINE + '/' + program + '/moulin/tests')
    import world as w
    out = os.path.abspath(work) + '/' + program
    back, coord, local = w.CBack(out, inplace=True), w.Coord(out + '/coord.so'), threading.local()
    threading.stack_size(64 << 20)
    pool = ThreadPoolExecutor(int(os.environ.get('THREADS', 1)))
    def lib():      # the wrapper of the binary keeps one reply, so each thread loads a copy
        if not hasattr(local, 'L'):
            n = 'lib-%d-%d.so' % (os.getpid(), threading.get_ident())
            shutil.copy(out + '/lib.so', out + '/' + n); local.L = w.Lib(out, n); os.remove(out + '/' + n)
        return local.L
    wave, path, least = [], [0.0], [0.0]
    def call(s, e, *a):
        L = lib(); r = L.entry(back.name(e), s.store, *a, inplace=True)
        s.time += L.time; s.last = L.time; wave.append(L.time); return r
    w.CProc._c = call
    def timed(step):      # the slowest party of each round, then the coordinator
        def g(*a, **k):
            t = coord.time; path[0] += max(wave, default=0); least[0] += min(wave, default=0); wave.clear(); r = step(*a, **k); path[0] += coord.time - t; return r
        return g
    if overlap: coord.wave = timed(coord.wave)
    else: coord.phase = timed(coord.phase)
    class World(w.World):
        tries = 0
        def run(s, h, procs, msgs, tamper=None):
            s.tries += 1; s.up, s.down, s.nrounds = [len(x) for x in msgs], [0] * len(msgs), s.r.l.coord_rounds(h)
            D = procs[:2 * f + 1]; s.least, s.steps = [min(p.last for p in D)], []      # the dealers do the same work, so each call has 2f + 1 timings
            for n in range(1, s.nrounds + 1):
                t = s.r.time; c, rep, blame = s.r.round(h, msgs); s.steps.append(round(s.r.time - t, 4))
                if c: return n, c, blame
                msgs = list(pool.map(lambda a: s.call(a[0], 'first' if n == 1 else 'step', a[1]) if a[1] is not None else None, zip(procs, rep)))
                s.least.append(round(min(p.last for p in D), 5) if rep[0] is not None else 0)
                s.up = [u + len(x or b'') for u, x in zip(s.up, msgs)]; s.down = [u + len(x or b'') for u, x in zip(s.down, rep)]
            s.last = msgs
    W = World(back, coord, seed=('%s %s' % (program, seed)).encode())
    for d in (1, 2): W.committee(d, T, f, N, *([overlap] if overlap else []))
    mean = lambda procs: sum(p.time for p in procs) / len(procs)
    R = dict(program=program, T=T, f=f, N=N, overlap=overlap, m=m, packing=kap, absent=absent, seed=seed, load=os.getloadavg()[0])
    fp = W.keygen(1); assert isinstance(fp, bytes), fp
    R['keygen'] = dict(sent=max(W.up), received=max(W.down), rounds=W.nrounds, tries=W.tries, party=mean(W.procs), least=sum(W.least))
    R['share'] = sum(map(len, W.files[1, 0][0])) + len(W.sk[1, 0])
    k = int(absent.lstrip('outmute')); away = list(range(1, 1 + k)); R['batches'], spent = [], 0
    how = {} if not k else dict(skip=away) if absent[0] == 'o' else dict(silent=away)
    for b in range(batches):
        coord.time = 0
        B = W.batch(1, fp, list(range(m)), kap) if overlap else W.batch(1, fp, 32, list(range(m)), kap, T)
        assert isinstance(B, dict), B
        P = [p for j, p in enumerate(B['procs']) if j not in away]; h = len(B['procs'])
        X = dict(sent=W.up, received=W.down, rounds=W.nrounds, party=mean(P), least=W.least, coordinator=coord.time, steps=W.steps, quorum=B.get('t', h),
                 store=max(sum(x.size for x in p.store) for p in P), phases=[])
        up, down, t0, coord.time, M, least[0] = [0] * h, [0] * h, mean(P), 0, None, 0
        while B['left'] and B['ph']:
            M = M or b'\0\0' + W.rnd(32); wave.clear(); path[0] = 0; W.pos = W.chal = 9
            if absent[0] == 'm': how['U'] = B['W']
            s = W.sign(B, M, **how); assert s is not None and all(w.verify(B['pk'], M, y) for y in s)
            up, down = [u + v for u, v in zip(up, W.pup)], [u + v for u, v in zip(down, W.pdown)]
            X['phases'].append((len(s), W.rounds, W.chal, round(path[0] + (0 if s else max(wave, default=0)), 5)))
            least[0] += min(wave, default=0)
            if s and 'first' not in R: R['first'] = spent + max(u + v for u, v in zip(W.up, up))
            if s: M = None
        X.update(sent_online=up, received_online=down, party_online=mean(P) - t0, least_online=least[0], coordinator_online=coord.time)
        spent += max(u + v for u, v in zip(W.up, up))
        R['batches'].append(X); coord.l.coord_free(B['h']); del B, P; W.procs = W.last = None
    n0 = max(T, 2 * f + 1); fp2 = W.reshare(1, 2, fp, list(range(n0))); assert isinstance(fp2, bytes), fp2
    R['resharing'] = dict(sent_old=max(W.up[:n0]), sent_new=max(W.up[n0:]), rounds=W.nrounds, old=mean(W.procs[:n0]), new=mean(W.procs[n0:]))
    R['load'] = [round(R['load'], 1), round(os.getloadavg()[0], 1)]
    for X in R['batches']:      # keep the busiest party of each column
        pad = lambda l: l + [0] * (len(X['sent']) - len(l))
        X['sent_all'] = [u + v for u, v in zip(X['sent'], pad(X['sent_online']))]
        X['received_all'] = [u + v for u, v in zip(X['received'], pad(X['received_online']))]
    for key in ('sent', 'received', 'sent_online', 'received_online', 'sent_all', 'received_all'):
        R[key] = max(map(sum, zip(*[X.pop(key) for X in R['batches']])))
    print(json.dumps(R, separators=(',', ':')), flush=True)

def table(lines):
    G, pool, own = {}, {}, {}      # pool: batches, phases, signatures and refusals of whole batches with nobody absent, by parameter set
    key = lambda p, f: ('ML-DSA-' + p[-2:], ', f >= 8' if f > 1 else ', f = 1')
    def add(program, f, nb, n, s, x):      # the last entry counts the signatures of runs whose refusals are known
        pool[key(program, f)] = [u + int(v) for u, v in zip(pool.get(key(program, f), [0] * 5), (nb, n, s) + ((0, 0) if x == '-' else (x, s)))]
    for R in map(json.loads, lines):
        G.setdefault(tuple(R[k] for k in 'program T N f overlap m packing absent'.split()), []).append(R)
        for X in R['batches'] * (R['absent'] == '0'): own.setdefault(key(R['program'], R['f']), []).append(sum(p[0] for p in X['phases']))
    for l in open(HERE + '/moulin-quorum-yields.tsv'):
        if l[0] != '#': x = l.split(); add(x[0], int(x[3]), *x[5:9])
    for (p, big), (nb, n, s, x, sx) in sorted(pool.items()):
        print('pool, %s%s: %d batches, %d phases, %d signatures, %d refused by Assemble (%.1f%%); %.2f a batch, %.3f phases each' % (
            p, big, nb, n, s, x, 100 * x / (sx + x), s / nb, n / s))
        y = own.get((p, big), []); print('  the runs above, not pooled: %s; with them %.2f a batch' % (y, (s + sum(y)) / (nb + len(y))))
    for g in sorted(G, key=lambda g: (g[2], ALL.index(g[0]), g[7] != '0', -g[5], g[7])):
        L = G[g]; B = [X for R in L for X in R['batches']]; ph = [p for X in B for p in X['phases']]; nb, n, s = len(B), len(ph), sum(p[0] for p in ph)
        tot = lambda k: sum(R[k] for R in L); bt = lambda k: sum(X[k] for X in B); med = lambda a, k: statistics.median(R[a][k] for R in L)
        y = [sum(p[0] for p in X['phases']) for X in B]; r = sum(p[1] for p in ph)
        print('%s, %d of %d, f %d, overlap %d, %d prepare, packing %d, absent %s, quorum %d: %d keys, %d batches, load %.0f to %.0f' % (
            *g, B[0]['quorum'], len(L), nb, min(min(R['load']) for R in L), max(max(R['load']) for R in L)))
        print('  yield     %d signatures in %d phases; %.2f a batch (%d to %d), %.3f phases each; no pass %d, refused by Assemble %d' % (
            s, n, s / nb, min(y), max(y), n / s, sum(p[2] > 5 for p in ph), sum(p[2] < 6 and not p[0] for p in ph)))
        print('  batch     sent %.3f MB, received %.3f MB, %d rounds, party %.2f s, coordinator %.2f s, store %.1f MB' % (
            tot('sent') / nb / 1e6, tot('received') / nb / 1e6, B[0]['rounds'], bt('party') / nb, bt('coordinator') / nb, B[0]['store'] / 1e6))
        print('  phase     sent %.2f kB, received %.2f kB, %.3f rounds, party %.1f ms, coordinator %.1f ms' % (
            tot('sent_online') / n / 1e3, tot('received_online') / n / 1e3, r / n, bt('party_online') / n * 1e3, bt('coordinator_online') / n * 1e3))
        print('  signature sent %.1f kB (online %.1f), received %.1f kB (online %.1f), first %.2f MB; party %.0f ms, coordinator %.0f ms, path online %.1f ms' % (
            tot('sent_all') / s / 1e3, tot('sent_online') / s / 1e3, tot('received_all') / s / 1e3, tot('received_online') / s / 1e3, statistics.mean(R['first'] for R in L if 'first' in R) / 1e6,
            (bt('party') + bt('party_online')) / s * 1e3, (bt('coordinator') + bt('coordinator_online')) / s * 1e3, sum(p[3] for p in ph) / s * 1e3))
        by_call = lambda k: sum(map(min, zip(*[X[k] for X in B]))); each = lambda k: min(X[k] / len(X['phases']) for X in B)
        q = by_call('least'), each('least_online'), by_call('steps'), each('coordinator_online')
        print('  least     of each call: a dealer %.2f s a batch, %.1f ms a phase, %.2f s a key; the coordinator %.2f s a batch, %.1f ms a phase' % (
            q[0], q[1] * 1e3, min(R['keygen']['least'] for R in L), q[2], q[3] * 1e3))
        print('  rounds    %.2f a signature; %.2f with %s' % (r / s, *(((r + n) / s, 'the poll before each phase') if g[4] else
            ((r + n - s) / s, 'the reclaim that is awaited after a phase with no signature'))))
        pb, pn, ps, px, sx = pool[key(g[0], g[3])]; sc = lambda a, b: a / nb * pb / ps + b / n * pn / ps      # a part of the batch and the phases, at the pooled yield
        x = sum(p[2] < 6 and not p[0] for p in ph) if g[4] else 0; base = (r - x) / n * pn / ps + (px / sx if g[4] else 0)      # a refusal costs a quorum one round more
        print('  scaled    sent %.0f kB (online %.1f), received %.0f kB (online %.1f); party %.0f ms (least %.0f), coordinator %.0f ms (least %.0f), path online %.0f ms; rounds %.2f, %.2f' % (
            sc(tot('sent_all') - tot('sent_online'), tot('sent_online')) / 1e3, sc(0, tot('sent_online')) / 1e3,
            sc(tot('received_all') - tot('received_online'), tot('received_online')) / 1e3, sc(0, tot('received_online')) / 1e3,
            sc(bt('party'), bt('party_online')) * 1e3, sc(q[0] * nb, q[1] * n) * 1e3,
            sc(bt('coordinator'), bt('coordinator_online')) * 1e3, sc(q[2] * nb, q[3] * n) * 1e3,
            sc(0, sum(p[3] for p in ph)) * 1e3, base, base + (pn / ps if g[4] else pn / ps - 1)))
        print('  keys      generation sent %.0f kB, received %.0f kB, %d rounds, party %.2f s, %d runs for %d keys; share %.1f kB' % (
            med('keygen', 'sent') / 1e3, med('keygen', 'received') / 1e3, med('keygen', 'rounds'), med('keygen', 'party'), sum(R['keygen']['tries'] for R in L), len(L), L[0]['share'] / 1e3))
        print('  resharing old sent %.0f kB, %.0f ms; new sent %.0f kB, %.0f ms; %d rounds' % (
            med('resharing', 'sent_old') / 1e3, med('resharing', 'old') * 1e3, med('resharing', 'sent_new') / 1e3, med('resharing', 'new') * 1e3, med('resharing', 'rounds')))

    print('a signature by moulin-quorum-replays.txt, at the pooled yields')
    for head, body in re.findall(r'^## (.*)\n((?:[^#].*\n)+)', open(HERE + '/moulin-quorum-replays.txt').read(), re.M):
        program, size = head.split()[0], head.split()[3]; nb, n, s, x, sx = pool[key(program, 1 if size == '3of5' else 8)]
        batch, phase = float(re.search(r'batch (\S+) s', body)[1]), float(re.search(r'clean (?:\(0\): phase )?([0-9.]+)', body)[1])
        line = '  %s: batch %.2f s, phase %.1f ms, signature %.0f ms' % (head, batch, phase, (1e3 * batch * nb + phase * n) / s)
        if 'party binary' in head:
            a, b = re.search(r'batch [^|\n]*', body)[0], re.search(r'clean .*', body)[0]; get = lambda k, x: [float(y) / 1e3 for y in re.findall(k + r' (\d+)', x)]
            for k, u, v in (('sent', get('most', a), get('most', b)), ('received', get('received', a), get('received', b))):
                if u and v: line += '; %s %.0f kB (online %.1f)' % (k, (u[0] * nb + v[0] * n) / s, v[0] * n / s)
            r = 3 * n / s + (x / sx if 'quorum' in head else 0)
            line += '; rounds %.2f, %.2f' % (r, r + n / s - ('quorum' not in head))
        print(line)

def everything(work, cores):
    for p in ALL: build(p, work)
    jobs = [(j[:9] + (k,), j[10]) for j in PLAN for k in range(j[9])]; live, lines = [], []
    while jobs or live:
        while jobs and sum(t for _, t in live) + jobs[0][1] <= cores:
            a, t = jobs.pop(0)
            live.append((subprocess.Popen([sys.executable, '-B', __file__, 'run', a[0], work, *map(str, a[1:])], stdout=subprocess.PIPE, text=True,
                                          env=dict(os.environ, THREADS=str(t))), t))
        for x in [x for x in live if x[0].poll() is not None]:
            live.remove(x); l = x[0].stdout.read().strip(); print(l or 'failed: %s' % x[0].args[4:], flush=True); lines += [l] * bool(l)
        time.sleep(0.5)
    table(lines)

if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'run' and os.environ.get('OMP_NUM_THREADS') != '1':      # one thread for the coordinator, room on the stack
        resource.setrlimit(resource.RLIMIT_STACK, (1 << 28, resource.getrlimit(resource.RLIMIT_STACK)[1]))
        os.execve(sys.executable, [sys.executable, '-B', __file__] + a, dict(os.environ, OMP_NUM_THREADS='1'))
    if a[0] == 'build': build(a[1], a[2])
    if a[0] == 'run': run(a[1], a[2], *map(int, a[3:9]), a[9], int(a[10]), a[11])
    if a[0] == 'table': table(l for l in open(a[1]) if l[0] == '{')
    if a[0] == 'all': everything(a[1], int(a[2]) if a[2:] else 8)
