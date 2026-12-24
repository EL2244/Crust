"""Releases of Moulin under the sealed layer (proofs/moulin-strong.md, "The sealed layer under copies").

Run: python3 resets-strong-moulin-majority.py (under ten minutes of processor time, on up to 4 processes)
It runs the model of resets-adaptive-moulin-majority.py: five parties, f = 2, three signers in a helped batch, and random
oracles for hashes, tags, seals and KEM. Phases have three messages, a release is read at the last one, and its mark is
the opened commitment. The model has no accept bit, so each attempt counts as accepted. It has no approval, no clock, no
packed batch and no phase of three rounds, and fallen parties keep to their code.
1. Random schedules with copies, repeated draws and falls, where the reduction answers for the processes. One move joins
   those of the model: a whole phase on a spent attempt, where messages from another phase on this attempt stand in for
   a party that refuses six rounds. A refusal leaves the batch, and the good party gets no such reply, so that it lives
   on. A release of the processes is read from their messages alone: in six rounds the last message of a process of a
   standing party, and in four rounds the closing of the last round. A release of the base game is read from its runs in
   the same way. After each step of a phase and each fall, an attempt has one release at the processes at most, and each
   release in the base game must equal it. The check is on the order of steps. It compares no shares and no
   distribution. Three controls change the processes or the good party, and let the base runs spend an attempt again, so
   that the schedule goes on. Set schedules add releases at a fall.
2. Copies of a ready batch, on processes that run the honest code with no reduction. The coordinator asks for one attempt
   on two messages, and replays the messages of a party that refuses. A commitment of the model is the nonce itself and
   hides nothing. So the test is whether two responses leave on one nonce, and the key is read from these two alone.
"""
import importlib.util, itertools, os, random, sys
from collections import Counter
from multiprocessing import Pool
spec = importlib.util.spec_from_file_location('model', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'resets-adaptive-moulin-majority.py'))
M = importlib.util.module_from_spec(spec); sys.modules['model'] = M; spec.loader.exec_module(M)
send, six, verdict, phase, begin, auth, fall = M.Proc.psend, M.Red.six, M.Red.verdict, M.Base.phase, M.Proc.begin, M.Proc.auth, M.Red.fall
def moved(s, i, rid, ph, rep):
    s.moved = True
    if s.loose: s.run[(i, rid)]['used'].discard(ph[1])  # control: the runs of the base game spend an attempt again
    return phase(s, i, rid, ph, rep)
def psend(s, ph):  # the log of last messages that processes of standing parties send
    f = s.ph[ph]; r, th, rep = f['r'], f['th'], list(f['rep']); out = send(s, ph)
    if s.B and ph[0] == 'six': s.B.said[(s.rid, s.i, ph[1], r)] = out
    if s.B and r == 3: s.B.base.moved = True; s.B.last.setdefault(th, dict(rid=s.rid, ph=ph, batch=s.ths[7], rep=rep, task=s.task, by=set()))['by'].add(s.i)
    return out
def eager_six(s, P, ph):  # control: the runs get the reply to round 2 before a process has passed it
    out = six(s, P, ph); q = ph + (P.ths[7],); up = s.up(M.OLD)
    if 'eager six' in s.ctl and P.ph[ph]['r'] == 2:
        com = tuple((s.base.run[(k, P.rid)]['ph'][q]['sent'][0] if k in up else M.online(P.task, k, ph, 2, s.ghost(k, q[3]), []),) for k in M.OLD)
        for k in up: s.base.phase(k, P.rid, q, [com])
        s.stat['early'] += 1
    return out
def eager_four(s, P, ph, com):  # control: the runs get the reply with verdicts at the first pass of one signer
    ok = verdict(s, P, ph, com)
    if ok and 'eager four' in s.ctl:
        f = P.ph[ph]; th = s.O('th', f['th'], com)
        X = s.fr.setdefault(th, dict(rid=P.rid, q=ph + (P.ths[7],), r=3, rep=f['rep'] + [com], prev=f['th'], task=P.task, W=M.signers(P.task), m={}, keys={}))
        if 'b' not in X: s.close(th); s.stat['early'] += len(s.up(X['W'])) > 1  # with one standing signer this is its time
    return ok
def eager_fall(s, j):  # control: a fall closes the last round while a standing signer has not sent
    fall(s, j)
    for th, X in s.fr.items():
        if 'eager fall' in s.ctl and X['r'] == 3 and 'b' not in X: s.close(th)
def lax_begin(s, ph):  # control: a process spends an attempt again
    if 'no Fresh' in M.Proc.lax: s.used.discard(ph[1])
    return begin(s, ph)
def lax_auth(s, ec, th, com, tags):  # control: no test of tags in phases
    if not ('no Auth' in M.Proc.lax and s.ready): auth(s, ec, th, com, tags)
M.Base.phase, M.Base.moved, M.Base.loose = moved, False, False
M.Proc.psend, M.Proc.begin, M.Proc.auth, M.Proc.lax = psend, lax_begin, lax_auth, ()
M.Red.six, M.Red.verdict, M.Red.fall = M.strict(eager_six), M.strict(eager_four), M.strict(eager_fall)
def extra(A, r):  # the move that joins those of the model: a whole phase on an attempt that some process has spent
    live = [P for P in A.B.procs if P.ready and P.live and P.i not in A.w.fallen]; spent = [P for P in live if P.used]
    if not spent: return
    P = r.choice(spent); ph = (r.choice(('four', 'six')) if P.task[-1] == 'helped' else 'six', r.choice(sorted(P.used)), r.randrange(2))
    G, good = [j for j in (M.OLD if ph[0] == 'six' else M.signers(P.task)) if j not in A.w.fallen], A.good(P.task)
    ps = {Q.i: Q if Q.i in good else Q.copy() for Q in live if Q.ths[7] == P.ths[7] and ph not in Q.ph and Q.i in G}
    A.B.procs += [Q for i, Q in ps.items() if i not in good]
    def step(Q, *inp): out = Q.step(*inp); watch(A, False); return out
    th, out = A.O('ph', P.ths[7], ph), {i: step(Q, 'begin', ph) for i, Q in ps.items()}
    for i, Q in ps.items(): Q.live = True; A.B.stat['requests refused on a spent attempt'] += not out[i]  # a refusal leaves the batch
    for k in (1, 2, 3):
        own = {i: m for i, m in out.items() if m and m != 'zeros'}; A.msg.update({(i, th): m for i, m in own.items()})
        old = {(j, th): A.B.said.get((P.rid, j, ph[1], k)) for j in G if (j, th) not in A.msg and ph[0] == 'six'}
        if k == 3 or not own or not all(old.values()): return
        A.msg.update(old); com, tags = A.pbuild(ps[min(own)], ph, False); [A.msg.pop(x) for x in old]
        A.B.stat['replies with messages of another phase'] += bool(old); th = A.O('th', th, com)
        out = {i: step(ps[i], 'preply', ph, com, tags and tags[i]) for i in own if i not in good or not old}
def watch(A, fell):
    B, up = A.B, lambda G: [j for j in G if j not in A.w.fallen]
    for th, X in B.last.items():  # the mark of a release: kind, message, the batch's hash and the opened commitment
        kind, t, msg = X['ph']
        if kind == 'six': mark = (kind, msg, X['batch'], M.fit(M.OLD, [e[0] for e in X['rep'][1]]))
        elif all(j in X['by'] for j in up(M.signers(X['task']))): mark = (kind, msg, X['batch'], X['rep'][0][0])
        else: continue
        if A.real.setdefault((X['rid'], t), mark) != mark: raise M.Broken('two releases of one attempt')
    for (i, rid), R in B.base.run.items():
        for q, f in R['ph'].items():
            kind, t, msg, batch = q
            if kind == 'six':
                if 1 not in f['sent']: continue
                mark = (kind, msg, batch, M.fit(M.OLD, [e[0] for e in f['rep'][0]]))
            else:
                if not all(2 in B.base.run[(j, rid)]['ph'].get(q, dict(sent={}))['sent'] for j in up(M.signers(R['task']))): continue
                if 2 not in f['sent']: continue
                mark = (kind, msg, batch, f['rep'][0][0])
            if A.real.get((rid, t)) != mark: raise M.Broken('a release with no partner')
            if (rid, t) not in A.seen: A.seen[(rid, t)] = '%s rounds, %s batch, %d standing signers' % (kind, R['task'][-1], len(up(M.signers(R['task'])))); B.stat['released at a fall'] += fell
def forked(A, rid, t):  # processes of one party began this attempt on two starting hashes, or took two replies in one round
    at = {}
    for P in A.B.procs:
        for ph, f in P.ph.items():
            if P.rid == rid and ph[1] == t: at.setdefault((P.i, 0), set()).add((ph, P.ths[7])); at.setdefault((P.i, f['r']), set()).add(f['th'])
    return any(len(v) > 1 for v in at.values())
def play(seed, ctl=(), steps=6000):
    good = lambda task: {5} if 'helper good' in ctl and task[0] == 'bt' else {1}
    A = M.Adv(seed, good, ctl); r = A.rng; A.B.last, A.B.said, A.real, A.seen, M.Proc.lax, more = {}, {}, {}, {}, ctl, random.Random(-seed)
    A.plan = r.choice(([2, 3], [3, 2], [2, 4], [4, 3], [4, 5], [4], [2], [])); A.rate = 0.0001; plain = seed % 3 == 0 and not set(ctl) & {'eager four', 'helper good'}
    if 'helper good' in ctl: A.plan = [j for j in A.plan if j != 5]
    A.B.base.loose = bool(set(ctl) & {'helper good', 'no Fresh', 'no Auth'})
    A.aim, A.lvl = r.choice(('close', 'after')), r.randint(1, 3)
    try:
        for _ in range(steps):
            n, m = len(A.msg), len(A.fell)
            if plain and A.tasks[-1][-1] == 'helped': A.tasks[-2:] = A.tasks[:-3:-1]
            try: extra(A, more) if more.random() < 0.01 else A.act()
            except (M.Skip, M.Drop): pass
            A.idle = A.idle + 1 if len(A.msg) == n else max(0, A.idle - 3)
            if A.B.base.moved or len(A.fell) != m: A.B.base.moved = False; watch(A, len(A.fell) != m)
    except M.Broken as e: return str(e), Counter(early=A.B.stat['early'] > 0)
    st = Counter('released in ' + k for k in A.seen.values())
    st['released by the processes alone'] = len(A.real) - len(A.seen)
    st['released beside a second branch'] = sum(forked(A, *k) for k in A.seen)
    st['schedules with a ready batch'], st['early'] = any(P.ready for P in A.B.procs), A.B.stat['early'] > 0
    for k in ('falls', 'copies', 'zeros', 'closed by a fall', 'released at a fall', 'requests refused on a spent attempt', 'replies with messages of another phase'): st[k] = A.B.stat[k]
    return None, st
def plays(n, ctl=()):
    bad, stat = Counter(), Counter()
    with Pool(min(4, os.cpu_count())) as pool: res = pool.starmap(play, [(seed, ctl) for seed in range(n)], 4)
    for b, st in res:
        stat.update(st)
        if b: bad[b] += 1
    return bad, stat

# ---- set schedules
def ready(seed, form, reduced=False, ctl=()):  # a key generation and a batch with true replies; it gives the key if the processes hold one
    for k in itertools.count():
        A = M.Adv(1000 * seed + k, lambda task: set(M.OLD), ctl); A.plan, A.B.last, A.B.said, A.real, A.seen = [], {}, {}, {}, {}
        def lead(task):
            ps = [M.Proc(A.w, i, A.stores[i][-1], A.B if reduced else None) for i in M.OLD]; A.B.procs += ps
            for P in ps: A.n += 1; out = P.step('start', task, A.n); A.first[(P.i, out[0], task)] = out[1]
            for _ in range(M.last(task) - (task[-1] == 'helped')):
                rep = A.build(ps[0], False)
                for P in ps: A.deliver(P, rep)
            return ps
        try: lead(('kg',))
        except M.Skip: continue  # the model's coordinator changed a ciphertext, which ends the run
        name = A.tasks[-1][1]
        return A, lead(('bt', name, form)), None if reduced else M.fit(M.OLD, [A.w.real[(i, name)] for i in M.OLD])
def online(A, ps, ph, old=None, held=()):  # the messages and replies of each round; old stands in for a party that sends nothing
    th, out, log = A.O('ph', ps[0].ths[7], ph), {P.i: P.step('begin', ph) for P in ps}, []
    for r in (1, 2, 3):
        own = {i: m for i, m in out.items() if m and m != 'zeros'}
        if r == 3 or not own: return log + [(own, None)]
        for P in ps: A.msg[(P.i, th)] = own.get(P.i) or old[r - 1][0][P.i]
        com, tags = A.pbuild(next(P for P in ps if P.i in own), ph, False)
        if old and ph[0] == 'four' and r == 1: com = old[0][1]  # the true commitment, which the first phase showed
        log.append((own, com)); th = A.O('th', th, com)
        out = {P.i: P.step('preply', ph, com, tags and tags[P.i]) for P in ps if P.i in own and not (r == 2 and P.i in held)}
def at_fall(seed, ctl=()):  # signers that have not had the last reply of four rounds fall, beside copies on another message
    A, ps, _ = ready(seed, 'helped', True, ctl); held = ([2, 3], [3, 2], [2], [3])[seed % (2 if ctl else 4)]; more = [P.copy() for P in ps[1:3]]; A.B.procs += more
    for P in more: out = P.step('begin', ('four', 0, 1)); A.msg[(P.i, P.ph[('four', 0, 1)]['th'])] = out
    try:
        online(A, ps[:3], ('four', 0, 0), held=held); watch(A, False)
        for j in held: early = len(A.real); A.fell.append(j); A.B.fall(j); watch(A, True)
    except M.Broken: return False
    return early == 0 and len(A.real) == len(A.seen) == A.B.stat['released at a fall'] == 1
def twice(seed, form, kind, single):  # the parties in single keep one process; gives the count of releases, whether the key came and how the copies end
    A, ps, key = ready(seed, form); ps = [P for P in ps if kind == 'six' or P.i in M.signers(P.task)]
    more = [P if P.i in single else P.copy() for P in ps]
    one = online(A, ps, (kind, 0, 0)); two = online(A, more, (kind, 0, 1), one)
    last = [log[2][0] if len(log) == 3 else {} for log in (one, two)]
    end = {'response' if P.i in last[1] else 'zeros' if P.log[-1][1] else 'false tag' for P in more if P.i not in single}.pop()
    if kind == 'four':
        z = [sum({**last[0], **{P.i: {0: 0} for P in more if P.i not in single}, **x}[P.i][0] for P in ps) for x in last]
        return sum(len(x) == len(ps) for x in last), (z[1] - z[0] - key) % M.p == 0, end
    z = [M.lag([(i, m[0][0]) for i, m in x.items()][:3], 0) if len(x) > 2 else 0 for x in last]
    return sum(len(x) > 0 for x in last), (z[1] - z[0] - key) % M.p == 0, end
if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 360
    bad, stat = plays(n)
    print('1. broken:', sum(bad.values()), 'of', n, dict(bad))
    for k in sorted(stat.keys() - {'early'}): print('     ', k, stat[k])
    for c in ('eager six', 'eager four'):
        bad, stat = plays(n // 4, (c,)); print('   control,', c + ':', sum(bad.values()), 'of the', stat['early'], 'schedules in', n // 4, 'that hold the early move', dict(sorted(bad.items())))
    for c in ('helper good', 'no Fresh', 'no Auth'):
        bad, _ = plays(n // 4, (c,)); print('   control,', c + ':', sum(bad.values()), 'of', n // 4, dict(sorted(bad.items())))
    print('   set schedules in which the last fall closes the last round, a release on both sides at this fall:', sum(at_fall(s) for s in range(20)), 'of 20')
    print('   control, eager fall, on two falls:', sum(at_fall(s, ('eager fall',)) for s in range(20)), 'of 20')
    print('2. one attempt on two messages, 20 runs each')
    for text, *case in (('helped batch, four rounds, all signers copied and both helpers good', 'helped', 'four', (4, 5)),
                        ('control, signer 1 good', 'helped', 'four', (1,)), ('control, six rounds, helper 5 good', 'helped', 'six', (5,)),
                        ('plain batch, six rounds, all parties copied', 'plain', 'six', ()), ('control, party 1 good', 'plain', 'six', (1,))):
        res = [twice(seed, *case) for seed in range(20)]
        print('   %s: two releases in %d, one in %d, the key from two responses in %d; the copies end on %s' % (text, *(sum(x[0] == c for x in res) for c in (2, 1)), sum(x[1] for x in res), dict(Counter(x[2] for x in res))))
