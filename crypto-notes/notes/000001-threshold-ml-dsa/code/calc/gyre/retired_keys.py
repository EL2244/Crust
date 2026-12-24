#!/usr/bin/env python3
# python3 code/calc/gyre/retired_keys.py
# An exhaustive search on the rule that a master seed of Gyre serves one label and goes with its link seed (B.1, B.6, B.7).
# The claims hold here almost by construction. The search serves to show what each clause of the rule guards.
# Records have N = 4, T = 3 and f = 1 unless a row says otherwise. A place is one machine's line in one record. The adversary is the coordinator
# and the network, and it reads a machine at any time. A read counts against each record in which the machine has a
# place that is born and not yet erased, and at most f reads count against a record. Signatures and checks are sound.
# Record 0 holds the key, and the others are named by their labels. Each control drops or splits the clauses that it names.
# In a control a place counts as erased from the first write of the step that erases it. Each control runs again under the
# count of B.8, by keys: a read counts until the master seed has left the disk, against each record that lists its key then or later.
# The search judges secrecy by counting. Each schedule that it finds is then played on one coefficient, with values as linear
# forms in the coins of honest parties, and the key shows if it lies in the span of what the adversary sees. There KEM, streams and
# signatures are ideal, a dealt value stands for the nonce, and one message is approved. The same steps then run under the rule.
# Left out: the run of key generation, two keys under one record, approvals of joins and takes, the words on which a caller gives up
# (a place with no share gives up at any time), the comparison of a purpose among callers, restarts, restored disks and hedged draws.
import itertools
from collections import deque
# A place is (master seed, link seed, share, process, half-done step, erased, identity key known, 1 if the share is known or 2 if the link seed is).
# Seeds: 0 not drawn, 1 on disk, 2 gone. Share: 0 none, 1 true, 2 planted, 3 gone after its acknowledgement.
# Process: 0 none, 1 holds the master seed, 2 both seeds, 3 the share alone. X is a place against which a read has counted.
X, UNBORN, BORN, HOLDS = (9,) * 8, (0,) * 8, (1, 1, 0, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0, 0, 0)
RULE = dict(master='goes', test='joined', ends='all', order='one', shared=False, careless=False, replay=False, old_keys='refused', count='places')
Q = 8380417

def model(scene, claim, **change):
    R = dict(RULE, **change)
    parent, groups, memory = scene['parent'], scene['groups'], scene.get('memory')
    T, F = scene.get('bounds', (3, 1))
    records, by_keys = [0] + sorted(parent), R['count'] == 'keys'
    def view(ms):  # for each record: its places, keys that the adversary holds, able holders of true and of planted shares
        out = {}
        for c in records:
            ps = [m[g[0].index(c)] for g, row in zip(groups, ms) if c in g[0] for m in row]
            out[c] = (ps, sum(p[6] > 0 for p in ps), sum(p[:3] == (1, 1, 1) and not p[6] for p in ps), sum(p[:3] == (1, 1, 2) and not p[6] for p in ps))
        return out
    def wipe(p, first=True):
        m, l, s, pr, _, _, k, q = p
        stays = {'goes': False, 'stays after a share': s > 0, 'stays after a give-up': s == 0 and l > 0, 'stays with no link seed': l == 0}
        m = 1 if m == 1 and stays[R['master']] else 2
        pr = pr if (R['ends'], pr) in (('link', 1), ('seeds', 3)) else 0
        at = ', at a share' if s else ', at a nameless seed'
        if first and p[0] == 1 and R['order'] == 'master first' + at: return (m, l, s, pr, 2, 1, k, q)
        if first and p[0] == 1 and R['order'] == 'master last' + at: return (1, 2 if l else 0, 3 if s else 0, pr, 2, 1, k, q)
        return (m, 2 if l else 0, 3 if s else 0, pr, 0, 1, k, q)
    def steps(state, v):
        ms, gifts, off = state
        proofs = {d for d in parent if (d in gifts or v[parent[d]][1] > F) and all(p[2] or p[6] for p in v[d][0])}
        posed = {c for c in records if R['careless'] and v[c][1] > F}  # f + 1 keys show a move from c to strangers
        full = {c for c in records if v[c][0].count(X) >= F}
        for d, c in parent.items():
            valid = all(p[1] or (p[0] and p[6]) for p in v[d][0])
            if R['shared'] and R['old_keys'] == 'refused' and any(c in g[0] and d in g[0] for g in groups): valid = False
            if d not in gifts and d not in off and valid and (c == 0 or c in proofs) and v[c][2] and v[c][2] + v[c][1] >= T:
                yield f'gifts to {d}', ((ms, gifts | {d}, off), None)
            if d not in off and any(e < d and parent[e] == c for e in proofs): yield f'withdraw {d}', ((ms, gifts, off | {d}), None)
        for gi, (g, row) in enumerate(zip(groups, ms)):
            for mi, m in enumerate(row):
                if mi and row[mi - 1] == m: continue
                def put(new): return (ms[:gi] + (tuple(sorted(row[:mi] + (new,) + row[mi + 1:])),) + ms[gi + 1:], gifts, off), (gi, m, new)
                same = R['shared'] == 'goes last' and any(p[0] in (1, 9) for p in m)
                live = [i for i, p in enumerate(m) if p != X and p[0] and (not p[5] or by_keys and (p[0] == 1 or same))]
                if not any(g[0][i] in full for i in live):
                    new = tuple(X if i in live or p == X else
                                p[:6] + (int(p[6] or p[0] == 1 or p[3] in (1, 2) or (same and p[5])), max(p[7], 2 if p[1] == 1 or p[3] == 2 else p[2] == 1 or p[3] == 3))
                                for i, p in enumerate(m))
                    if new != m: yield f'read a machine of {g[0]}', put(new)
                for i, p in enumerate(m):
                    if p == X: continue
                    c, (master, link, share, pr, half, erased, k, q) = g[0][i], p
                    def to(new):
                        both = R['shared'] == 'goes first' and master == 1 and new[0] == 2
                        return put(tuple(new if j == i else (2,) + o[1:] if both and o[0] == 1 else o for j, o in enumerate(m)))
                    if half == 1: yield f'{c}: erase after the test', to((2, 2 if link else 0, share, 0, 0, 1, k, q))
                    if half == 2: yield f'{c}: second write', to(wipe(p, False) if master == 2 else (2,) + p[1:4] + (0,) + p[5:])
                    known = bool(R['shared']) and X in m  # the seed that serves both labels was read before this birth
                    if master == 0 and not (known and by_keys and c in full):
                        yield f'{c}: draw a master seed', to(X if known and by_keys else (1, 0, 0, 0, 0, 0, int(known), 0))
                    if master == 0 and R['replay'] and any(o == X and (g[0][j] != parent[c] or R['old_keys'] == 'taken') for j, o in enumerate(m)):
                        if not (by_keys and c in full): yield f'{c}: a stolen key is listed', to(X if by_keys else (2, 0, 0, 0, 0, 1, 1, 0))
                    if memory and master == 1:
                        if pr == 0: yield f'{c}: a process reads the master seed', to(p[:3] + (1,) + p[4:])
                        if pr == 0 and share == 1: yield f'{c}: a process reads the share', to(p[:3] + (3,) + p[4:])
                        if pr < 2 and link == 1: yield f'{c}: a process reads both seeds', to(p[:3] + (2,) + p[4:])
                    if master == 1 and link == 0 and (pr or not memory) and not erased and all(o[0] == 1 or o[1] or o[6] for o in v[c][0]):
                        yield f'{c}: store a link seed', to((1, 1) + p[2:])
                    if c in gifts and c not in off and link == 1 and share == 0 and (pr == 2 if memory else master == 1):
                        yield f'{c}: take kept gifts', to((master, 1, 1, 0) + p[4:])
                        if v[parent[c]][1] > 2 * F: yield f'{c}: take planted gifts', to((master, 1, 2, 0) + p[4:])
                    if erased or half or not master: continue
                    if share == 0:  # a give-up, or a proof that reaches a nameless seed
                        if scene.get('give_up', True): yield f'{c}: give up', to(wipe(p) if R['test'] == 'joined' else p[:4] + (1,) + p[5:])
                    elif c in posed or any(parent[d] == c for d in proofs): yield f'{c}: erase an old name', to(wipe(p))
                    elif c and (parent[c] in posed or any(parent[d] == parent[c] and d > c for d in proofs)):
                        yield f'{c}: erase an abandoned name', to(wipe(p))
    def broken(state, v):
        if claim in ('secret', 'planted', 'all'):
            for c in [0] + list(state[1]):
                ps, played, honest, planted = v[c]
                known = sum(p[7] > 0 or (c > 0 and p[6] > 0 and p[1] == 0) for p in ps)
                # A batch in which f + 1 members are played, or hold a planted share, shows the shares of the others.
                if played + planted > F and played + planted + honest >= T and (claim != 'planted' or played <= F): known += sum(p[:3] == (1, 1, 1) and not p[6] and not p[7] for p in ps)
                if known > F: return True
        if claim in ('signs', 'all') and scene['whole'] and all(v[c][2] < T for c in records): return True
        if claim in ('left', 'all') and all(sum(p[2] == 1 and not p[6] for p in v[c][0]) <= F for c in records): return True
        if claim in ('whole', 'all') and scene['whole'] and all(v[c][2] + v[c][0].count(X) < len(v[c][0]) for c in records): return True
        if claim in ('paired', 'all') and any(p[2] in (1, 2) and p[0] != 1 and p[4] != 2 for c in records for p in v[c][0]): return True
        if claim in ('kept', 'all') and any(p[2] == 3 for c in records for p in v[c][0]):
            return all(v[c][2] + v[c][0].count(X) < len(v[c][0]) for c in records)
    return (tuple((first,) * n for _, first, n in groups), frozenset(), frozenset()), view, steps, broken

def search(scene, claim, **change):
    start, view, steps, broken = model(scene, claim, **change)
    seen, todo = {start: None}, deque([start])
    while todo:
        state = todo.popleft()
        v = view(state[0])
        if broken(state, v):
            path = []
            while seen[state]: state, name, at = seen[state]; path.append((name, at))
            return False, path[::-1]
        for name, (nxt, at) in steps(state, v):
            if nxt not in seen: seen[nxt] = (state, name, at); todo.append(nxt)
    return True, len(seen)

def add(*terms):
    out = {}
    for c, form in terms:
        for k, x in form.items(): out[k] = (out.get(k, 0) + c * x) % Q
    return out

class World:
    """Key generation, moves and batches of B.2 and B.6 on one coefficient. A place is (record, point), and variable 0 is the key."""
    def __init__(w, scene):
        w.T, w.F = scene.get('bounds', (3, 1))
        w.vars, w.seen, w.opens, w.seeds, w.keys, w.share, w.gifts = 1, [], {}, set(), set(), {}, {}
        first = [p for g in scene['groups'] if 0 in g[0] for p in [g[1][g[0].index(0)]] * g[2]]
        w.true = {0: [{0: 1}] + w.poly()[1:]}
        for i, p in enumerate(first, 1):  # a listed party that stored nothing was still sent its points
            w.under((0, i), w.at(w.true[0], i))
            if p[2]: w.share[0, i] = w.at(w.true[0], i)
    def poly(w): w.vars += w.F + 1; return [{k: 1} for k in range(w.vars - w.F - 1, w.vars)]
    def at(w, poly, x): return add(*[(x ** k, c) for k, c in enumerate(poly)])
    def under(w, place, *forms):  # recorded traffic that the link seed of this place opens
        w.opens.setdefault(place, []).extend(forms)
        if place in w.seeds: w.seen += forms
    def read(w, place, key, share, seed):
        if key: w.keys.add(place)
        if share and place in w.share: w.seen.append(w.share[place])
        if seed: w.seeds.add(place); w.seen += w.opens.get(place, [])
    def batch(w, c, honest):
        """The holder of an identity key greets, objects and so receives points. Gives the honest members and one row of values."""
        played = sorted(i for d, i in w.keys if d == c)
        honest = honest[:w.T + w.F - len(played)]
        if not honest or len(played) + len(honest) < w.T: return [], None
        dealt = {i: w.poly() for i in played + honest}
        for i, p in dealt.items():
            if i in played: w.seen += p
            else: w.under((c, i), *p); w.seen += [w.at(p, l) for l in played]
            for l in honest: w.under((c, l), w.at(p, l))
        return honest, lambda g, x: add(*[(i ** g, w.at(p, x)) for i, p in dealt.items()])
    def move(w, c, d, honest, n):
        honest, row = w.batch(c, honest)
        w.true[d] = [{0: 1}] + [row(k, 0) for k in range(w.F)]
        w.gifts[d] = (c, honest)
        for i, j in itertools.product(honest, range(1, n + 1)):
            gift = add((1, w.share[c, i]), *[(j ** (k + 1), row(k, i)) for k in range(w.F)])
            w.under((c, i), gift); w.under((d, j), gift)
    def take(w, d, j, planted):
        c, honest = w.gifts[d]
        signers = {i for e, i in w.keys if e == c and (planted or (e, i) in w.seeds)} | set(() if planted else honest)
        assert len(signers) > 2 * w.F, 'too few gifts'
        w.share[d, j] = {} if planted else w.at(w.true[d], j)
    def sign(w, c, honest):  # step 2 of A.7
        honest, row = w.batch(c, honest)
        for i in honest: w.seen.append(add((1, row(0, i)), (8 * 7, w.share[c, i])))
    def shows(w):
        rows = [[f.get(k, 0) for k in range(1, w.vars)] + [f.get(0, 0)] for f in w.seen]
        for k in range(w.vars - 1):
            p = next((r for r in rows if r[k]), None)
            if p is None: continue
            rows.remove(p); inv = pow(p[k], -1, Q)
            rows = [[(a - r[k] * inv * b) % Q for a, b in zip(r, p)] if r[k] else r for r in rows]
        return any(r[-1] for r in rows)

def play(scene, moves, **change):
    """Runs named steps at named machines, and skips each step that the rules in force refuse. Where they refuse a stolen key,
    the machine draws its own and takes its share. Gives the steps and whether the key shows."""
    state, view, steps, _ = model(scene, '', **change)
    w, groups, done = World(scene), scene['groups'], []
    now = [list(row) for row in state[0]]
    def point(gi, k, c): return 1 + k + sum(g[2] for g in groups[:gi] if c in g[0])
    def holders(c, shares): return [point(gi, k, c) for gi, g in enumerate(groups) if c in g[0] for k, m in enumerate(now[gi])
                                    for p in [m[g[0].index(c)]] if p[:2] == (1, 1) and p[2] in shares and not p[6]]
    todo, own = deque(moves), []
    while todo:
        name, at, *more = todo.popleft()
        if at and len(at) == 3: at = (at[0], now[at[0]].index(at[1]))
        hit = next((s for n, s in steps(state, view(state[0])) if n == name and (not at or s[1][:2] == (at[0], now[at[0]][at[1]]))), None)
        if not hit and 'stolen' in name:
            own = [(name.split()[0] + ' ' + act, at, 0) for act in ('draw a master seed', 'a process reads the master seed', 'store a link seed',
                                                                    'a process reads both seeds', 'take kept gifts')]
        if not more: done.append((name, at)); todo.extendleft(own[::-1])
        if not hit: continue
        state = hit[0]
        if name.startswith('gifts'):
            d = int(name.split()[-1]); c = scene['parent'][d]
            w.seeds |= {(d, point(gi, k, d)) for gi, g in enumerate(groups) if d in g[0] for k, m in enumerate(now[gi]) if not m[g[0].index(d)][1]}  # link keys of the adversary
            w.move(c, d, holders(c, (1,)), sum(g[2] for g in groups if d in g[0]))
        if not at: continue
        (gi, k), new = at, hit[1][2]
        for c, a, b in zip(groups[gi][0], now[gi][k], new):
            place = (c, point(gi, k, c))
            if b != X and a[2] == 0 and b[2]: w.take(*place, b[2] == 2)
            if b == X != a: w.read(place, True, a[2] == 1 or a[3] == 3, a[1] < 2 or a[3] == 2)
            elif b != X: w.read(place, b[6], b[7] > a[7] and (a[2] == 1 or a[3] == 3), b[7] == 2 > a[7])
        now[gi][k] = new
    for c in [0] + sorted(state[1]): w.sign(c, holders(c, (1, 2)))
    return done, w.shows()

def bound(scene, extra):
    """All moves run, a batch signs in each record, and f places of each record are read in full first, with extra more in the last.
    At f = 1 each choice of these places is tried, and at f = 2 each set once in each record."""
    T, F = scene.get('bounds', (3, 1))
    size = {c: sum(g[2] for g in scene['groups'] if c in g[0]) for c in [0] + sorted(scene['parent'])}
    sets = [list(itertools.combinations(range(1, n + 1), F + extra * (c == max(size)))) for c, n in size.items()]
    got = []
    for pick in itertools.product(*sets) if F == 1 else zip(*[s[k:] + s[:k] for k, s in enumerate(sets)]):
        w, rest = World(scene), {}
        for c, s in zip(size, pick):
            for i in s: w.read((c, i), 1, 1, 1)
            rest[c] = [i for i in range(1, size[c] + 1) if i not in s and (c or (c, i) in w.share)]
        for d in sorted(scene['parent']):
            w.move(scene['parent'][d], d, rest[scene['parent'][d]], size[d])
            for j in rest[d]: w.take(d, j, False)
        for c in size: w.sign(c, rest[c])
        got.append(w.shows())
    return sum(got), len(got)

def named(link):
    """One opening at 3 of 4 (B.7). The coordinator decodes on three agreeing points and names each member off that line. Member 1 is
    corrupt, and reads the replies of 3 and 4 on the network. Member 2 has erased, and the adversary may hold its link."""
    true, false = lambda x: (5 + 11 * x) % Q, lambda x: (5 + 11 * x + 9 * (x - 3)) % Q
    sent = {1: false(1), 3: true(3), 4: true(4), **({2: false(2)} if link else {})}
    for a, b in itertools.combinations(sent, 2):
        on = {x for x, y in sent.items() if ((y - sent[a]) * (b - a) - (sent[b] - sent[a]) * (x - a)) % Q == 0}
        if len(on) >= 3: return set(sent) - on
    return set()

def ends(mode, claim):
    """An honest coordinator runs batches under a name with three honest holders and one corrupt one, at T = 3. Another
    coordinator holds a proof that erases the name, and shows it to whom it likes. What an honest host sends arrives before
    a wait ends, unless the row says that it is lost. A place is (share held, hello sent, notice due or sent, keys of its link,
    copy of the proof, fallen after its erasure, lasting host key known, mark). A link that stays outlives its process too (B.8)."""
    # Also: whether holders may erase, whether the new callers have the proof, and whether all four have dealt in one batch.
    seen = {(((1, 0, 0, 0, 0, 0, 0, ''),) * 3, approved, 0, 0) for approved in (0, 1)}
    todo = deque(seen)
    while todo:
        ps, approved, told, dealt = todo.popleft()
        for mark in ('silent', 'liar'):
            if claim in (mark, 'all') and any(p[7] == mark and not p[5] for p in ps): return False, None
        if claim in ('listed', 'all') and any(p[7] == 'gone' and not p[2] for p in ps): return False, None
        if claim in ('frozen', 'all') and not any(p[2] for p in ps) and sum(not p[7] for p in ps) < 3: return False, None
        if claim in ('moves', 'all') and any(not p[0] for p in ps) and not told and not any(p[4] for p in ps): return False, None
        nxt = [(tuple(p[:7] + ('gone',) for p in ps), approved, told, dealt)] if mode == 'a proof from anyone closes the name' else []
        if all(p[0] and p[1] and not p[7] for p in ps): nxt.append((ps, approved, told, 1))
        for i, (held, hello, end, link, copy, fallen, host, mark) in enumerate(ps):
            def put(*p, told=told): nxt.append((ps[:i] + (p,) + ps[i + 1:], approved, told, dealt))
            if held and not mark and (not end or mode == 'hellos are not barred'): put(1, 1, end, 1, copy, 0, host, mark)
            if held and approved and not end:
                put(1, hello, 1, link, 0, 0, host, 'gone' if hello and 'notice is lost' not in mode else mark, told=told or 'proof is lost' not in mode)
            if held and end: put(0, hello, 1, link and 'links stay' in mode, 1, 0, host, mark)
            if copy: nxt.append((ps, approved, 1, dealt))
            if not held: put(0, hello, 1, link, 0, 1, host, mark)
            if mode == 'notices under a lasting host key': put(held, hello, end, link, copy, fallen, 1, mark)  # read before the birth
            if mark or not hello: continue
            if host or mode == 'notices from anyone': put(held, hello, end, link, copy, fallen, host, 'gone')
            if not held and not link: put(held, hello, end, link, copy, fallen, host, 'silent')
            # The corrupt member, a link that a fall gave away and one true vector agree on a false opening.
            rest = ps[:i] + ps[i + 1:]
            if held and dealt and any(p[0] and not p[7] for p in rest) and named(any(p[3] and p[5] and not p[7] for p in rest)):
                put(held, hello, end, link, copy, fallen, host, 'liar')
        for s in nxt:
            if s not in seen: seen.add(s); todo.append(s)
    return True, len(seen)

def scene(parent, groups, whole=True, **more): return dict(parent=parent, groups=groups, whole=whole, **more)
def siblings(n, **more):
    return scene({7: 0, 9: 0}, [((0,), (HOLDS,), n), ((7, 9), (BORN, BORN), n - 1), ((7,), (BORN,), 1), ((9,), (BORN,), 1)], **more)
def chain(n, **more): return scene({7: 0, 11: 7}, [((0,), (HOLDS,), n), ((7,), (BORN,), n), ((11,), (BORN,), n)], **more)
# Groups give the records in which a machine sits, its first places, and the number of such machines.
SAME = scene({7: 0}, [((0, 7), (HOLDS, UNBORN), 4)], memory=True)
OUTSIDE = scene({7: 0}, [((0,), (HOLDS,), 3), ((0, 7), (BORN, BORN), 1), ((7,), (BORN,), 3)], whole=False, memory=True)
APART = scene({7: 0}, [((0,), (HOLDS,), 4), ((7,), (UNBORN,), 4)])
WHOLE = dict(SAME, give_up=False)
LATE = scene({7: 0, 9: 0}, [((0,), (HOLDS,), 4), ((7, 9), (BORN, UNBORN), 4)])
SCENES = {'a move among the same machines': SAME, 'two targets of one name': siblings(4), 'a chain of two moves': chain(4), 'a move to new machines': APART,
          'a party outside key generation': OUTSIDE, 'two targets, the second born late': LATE, 'two targets, 3 of 5': siblings(5), 'a chain, 5 of 7': chain(7, bounds=(5, 2))}
CONTROLS = [
    ('late holders beside a kept key', chain(4), 'secret', dict(master='stays after a share')),
    ('a late newcomer takes a planted share', siblings(4), 'planted', dict(master='stays after a share')),
    ('kept keys show a move to strangers, no approval', chain(4), 'left', dict(master='stays after a share', careless=True)),
    ('kept keys complete a record that was given up', chain(4), 'left', dict(master='stays after a give-up')),
    ('kept keys plant shares at a later target', siblings(4), 'left', dict(master='stays after a share')),
    ('a kept key of a party outside key generation', OUTSIDE, 'secret', dict(master='stays after a give-up')),
    ('a master seed with no link seed stays', APART, 'secret', dict(master='stays with no link seed')),
    ('one master seed for two targets goes with the last', siblings(4), 'secret', dict(shared='goes last')),
    ('one for two targets goes with the first', siblings(4), 'signs', dict(shared='goes first')),
    ('one for old and new record, no test on old keys', WHOLE, 'secret', dict(shared='goes last', old_keys='taken')),
    ('a stolen key is listed under a new label', LATE, 'secret', dict(replay=True)),
    ('a stolen old key is listed, no test on old keys', WHOLE, 'secret', dict(replay=True, old_keys='taken')),
    ('a process with the master seed alone goes on', WHOLE, 'secret', dict(ends='link')),
    ('a process with the share alone goes on', OUTSIDE, 'secret', dict(ends='seeds')),
    ('the master seed goes after share and link seed', chain(4), 'secret', dict(order='master last, at a share')),
    ('share and link seed go after the master seed', chain(4), 'secret', dict(order='master first, at a share')),
    ('the master seed goes after a nameless seed', chain(4), 'secret', dict(order='master last, at a nameless seed')),
    ('a nameless seed goes after the master seed', chain(4), 'secret', dict(order='master first, at a nameless seed')),
    ('test and erasure apart: a share with no master seed', chain(4), 'paired', dict(test='apart')),
    ('test and erasure apart: too few can sign', chain(4), 'signs', dict(test='apart')),
    ('test and erasure apart: the share is read later', chain(4), 'secret', dict(test='apart')),
    ('5 of 7: late holders beside kept keys', chain(7, bounds=(5, 2)), 'secret', dict(master='stays after a share')),
    ('5 of 7: share and link seed go after the master seed', chain(7, bounds=(5, 2)), 'secret', dict(order='master first, at a share')),
    ('3 of 5: one master seed for two targets', siblings(5), 'secret', dict(shared='goes last')),
]
print('The rule. Claims: the key stays secret, no share lacks its master seed, and some record is whole with both seeds')
print('at each place (where key generation left a party out, once a share has gone).')
for name, s in SCENES.items():
    ok, states = search(s, 'all', careless=True)
    assert ok, (name, states)
    print(f'  {name:52s} holds in {states} states')
print('On linear forms, with all moves run and a batch in each record')
for name, s in SCENES.items():
    (a, n), (b, m) = bound(s, 0), bound(s, 1)
    assert a == 0 and b == m, name
    print(f'  {name:52s} f read in each record: key shown in {a} of {n}; one more in the last: {b} of {m}')
print('Controls. Left: f + 1 honest places of one record store true shares. Signs: T of them hold both seeds too.')
for text, s, claim, change in CONTROLS:
    ok, path = search(s, claim, **change)
    assert not ok, text
    print(f'  {text:52s} breaks "{claim}" in {len(path)} steps: {"; ".join(name for name, _ in path[-3:])}')
    more = ''
    if claim in ('secret', 'planted'):
        moves, shown = play(s, path, **change)
        assert shown and not play(s, moves)[1], text
        more = 'on linear forms the key shows, and under the rule it does not; '
    ok, path = search(s, claim, count='keys', **change)
    assert ok or not more or play(s, path, count='keys', **change)[1], text
    print(f'  {"":52s} {more}counted by keys it {"holds" if ok else "breaks"}')
print('A second clause refuses these moves')
for text, s, claim, change in (('kept keys in a chain, with approved erasures', chain(4), 'left', dict(master='stays after a share')),
                               ('one master seed for old and new record', SAME, 'secret', dict(shared='goes last')),
                               ('a stolen old key is listed', SAME, 'secret', dict(replay=True))):
    ok, states = search(s, claim, **change)
    assert ok, text
    print(f'  {text:52s} holds "{claim}" in {states} states')
print('Batches under an erased name. Claims: no honest party is named silent or a liar, a holder that does not erase')
print('stays listed, T honest holders stay listed until one begins to erase, and a copy of the proof is left.')
for mode, claim, want in (('the rule', 'all', True), ('hellos are not barred', 'silent', False),
                          ('links stay', 'all', True), ('the notice is lost', 'liar', True), ('the notice is lost, and links stay', 'liar', False),
                          ('notices from anyone', 'frozen', False), ('notices under a lasting host key', 'frozen', False),
                          ('a proof from anyone closes the name', 'frozen', False),
                          ('limit: the notice is lost', 'silent', False), ('limit: the proof is lost, and later falls take each copy', 'moves', False)):
    ok, states = ends(mode, claim)
    assert ok == want, mode
    print(f'  {mode:56s} {"holds" if ok else "breaks"} "{claim}"' + (f' in {states} states' if ok else ''))
