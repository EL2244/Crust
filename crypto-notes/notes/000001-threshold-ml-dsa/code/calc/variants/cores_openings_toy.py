"""Items and openings on cores (proofs/cores.md, sections 1, 2 and 4): what dropped rules give away, on messages.

Run:  python3 cores_openings_toy.py        (numpy, about three minutes)

Three holders, f = 1: parties 0 and 1 are honest, and party 2 and the coordinator are corrupt.
Part 1 searches the schedules of one block and three batches for two openings, or for an opening beside a spoil. Batch 0 makes the block, batches 1 and 2 carry it, and each has one attempt.
Part 2 runs a shortest schedule of each fault on messages, with the rules dropped and under all rules. Points of the block and of s2, pads, digests and challenges are real, on 256 places.
Batches and Top are the ideal steps 1 to 6 of the functionality. So a spoil hands the block over, and a fault that needs a spoil is one over the functionality: no message of this toy shows the block.
Voids, nonces, tags and releases are left out.
Part 3 plays step 8 by points with no MACs before them, on the wire of psi' alone, for three blocks of 512 places and for blocks of 8, 764 and 764, which rows A2 and A7 admit too.
"""
import hashlib, itertools, sys
from collections import deque
import numpy as np
from _fips204 import Q, challenge, intt, ntt, sample_in_ball

bad = []
def check(text, good): print("ok  " if good else "FAIL", text, flush=True); bad.extend([] if good else [text])
RULES = dict(lock="a locked block is refused (I2)", drop="a dropped block is refused (I1)", bind="a pass binds what is still locked to it (I2)", final="a pass leaves a spent or dropped block (I1)",
             signers="a block keeps its S (I2, I5)", kept="a block keeps its openers (I2, I5, A7)", helpers="helpers keep and test S and openers (I5)", held="a helper's block counts as spent (I5)",
             memory="openers come from memory (B3)", pads="pads in step 7")
SETS = [(0, 1), (0, 2), (1, 2), (0, 1, 2)]
put = lambda t, k, v: t[:k] + (v,) + t[k + 1:]
START = (('none', ('-',) * 3, ('-',) * 3, (0,) * 3),) * 2, (None,) * 3, (0,) * 3


def step(state, act, off):
    """One act under all rules but those in off. It gives the next state, or the name of the test that refuses. A party holds the block, its batches, its attempts and what it sent."""
    P, asked, spoiled = state; kind, i, b, arg = act
    if kind == 'spoil':
        return (P, asked, put(spoiled, b, 1)) if not spoiled[b] and all(p[1][b] not in ('-', 'pass') for p in P) else 'order'
    item, batch, att, sent = P[i]; shut = lambda at: tuple('closed' if x == 'ready' else x for x in at); lost = {'joined': 'fail', 'in': 'fail after entry'}
    if kind == 'join':
        S, O = arg
        if batch[b] != '-' or asked[b] not in (None, arg): return 'order'
        if b:
            if item == 'none' or i not in S and item in ('spent', 'drop'): return 'not held'
            if 'helpers' not in off or i in S and i in asked[0][0]:      # without this rule a party that helps now, or helped to make the block, makes neither test
                if S != asked[0][0] and 'signers' not in off: return 'signers'
                if O != asked[0][1] and 'kept' not in off: return 'kept'
            if i in S:
                for name, hit in (('lock', item[0] == 'lock'), ('drop', item == 'drop'), ('spent', item == 'spent'), ('held', item == 'help')):
                    if hit and name not in off: return name
                if item[0] == 'bound': att = put(att, item[1], 'closed')
                item = ('lock', b)
        batch, asked = put(batch, b, 'joined'), put(asked, b, arg)
    elif kind == 'enter':
        if batch[b] != 'joined' or i not in asked[b][0] or att[b] == 'closed' or any(p[1][b] == '-' for p in P): return 'order'
        batch = put(batch, b, 'in')
    elif kind == 'fail':
        if batch[b] not in ('joined', 'in'): return 'order'
        batch = put(batch, b, lost[batch[b]])
        if b and i in asked[b][0] and item not in ('none', 'spent'): item, att = 'drop', shut(att)
    elif kind == 'pass':      # it needs all honest parties in the batch, the entries of all honest signers and no spoil
        signer = batch[b] != '-' and i in asked[b][0]
        if batch[b] != ('in' if signer else 'joined') or spoiled[b] or any(p[1][b] == '-' or j in asked[b][0] and p[1][b] in ('joined', 'fail') for j, p in enumerate(P)): return 'order'
        batch = put(batch, b, 'pass')
        if not signer: item = 'help' if b == 0 else item
        else:
            if b == 0 or item == ('lock', b) or 'bind' in off and item != 'none' and (item not in ('spent', 'drop') or 'final' in off): item = ('bound', b)
            att = put(att, b, 'closed' if item == 'drop' or att[b] == 'closed' else 'ready')
    elif kind == 'drop':
        if item in ('none', 'spent', 'drop'): return 'order'
        item, att = 'drop', shut(put(att, item[1], 'closed') if item[0] == 'lock' else att)
    elif kind == 'restart': item, batch, att = 'none', tuple(lost.get(x, x) for x in batch), shut(att)
    elif att[b] != 'ready': return 'order'
    elif kind == 'open':
        if arg[1] != asked[b][1] and 'memory' not in off: return 'memory'
        if sent[b] or i not in arg[1] or item != ('bound', b): return 'not bound'
        item, sent = 'spent', put(sent, b, arg)
    elif kind == 'check':
        if i in asked[b][1] and not sent[b]: return 'order'
        item, att = item if item in ('none', 'drop') else 'spent', put(att, b, 'closed')
    elif kind == 'close': item, att = 'free' if item == ('bound', b) else item, put(att, b, 'closed')
    return put(P, i, (item, batch, att, sent)), asked, spoiled


def acts(state, first):
    """A request names S and the openers. The first one stands for the profile, which fixes the number of signers."""
    P, asked, _ = state
    for b in range(3):
        yield 'spoil', 0, b, None
        free = [(S, O) for S in SETS for O in SETS if set(O) <= set(S) and (len(S) == len(asked[0][0]) if b and asked[0] else first in (None, (S, O)))]
        yield from (('join', i, b, arg) for i in (0, 1) if P[i][1][b] == '-' and (b == 0 or asked[0]) for arg in ([asked[b]] if asked[b] else free))
        for i in (0, 1):
            if P[i][1][b] in ('joined', 'in'): yield 'enter', i, b, None; yield 'pass', i, b, None; yield 'fail', i, b, None
            if P[i][2][b] == 'ready': yield from (('open', i, b, (v, O)) for O in SETS if set(O) <= set(asked[b][0]) | {2} for v in (1, 2)); yield 'check', i, b, None; yield 'close', i, b, None
    for i in (0, 1): yield 'drop', i, 0, None; yield 'restart', i, 0, None


TWO, SHOWN = 'two openings', 'a spoil and an opening'
reads = lambda P, off: {(a, p[3][a][0]) for a in range(3) for p in P if p[3][a] and ('pads' in off or all(P[j][3][a] == p[3][a] for j in p[3][a][1] if j < 2))}
def search(off, wants, first=None):
    """It gives a shortest schedule for each of the wanted events that can be reached, and the number of states seen."""
    seen, todo, found = {START: None}, deque([START]), {}
    while todo and len(found) < len(wants):
        s = todo.popleft(); r = reads(s[0], off)
        for name in [x for x in wants if x not in found and wants[x](r, s[2])]:
            found[name], at = [], s
            while seen[at]: at, act = seen[at]; found[name].insert(0, act)
        for act in acts(s, first):
            t = step(s, act, off)
            if not isinstance(t, str) and t not in seen: seen[t] = (s, act); todo.append(t)
    return found, len(seen)
FAULT = {TWO: lambda r, spoiled: len(r) > 1, SHOWN: lambda r, spoiled: r and any(spoiled)}


H = lambda *parts, size=64: hashlib.shake_256(b"".join(len(x).to_bytes(4, "little") + x for x in (p if isinstance(p, bytes) else p.tobytes() if isinstance(p, np.ndarray) else repr(p).encode() for p in parts))).digest(size)
def residues(n, *label):
    x = np.frombuffer(H(*label, size=3 * (n + n // 200 + 32)), np.uint8).astype(np.int64); x = x[0::3] + (x[1::3] << 8) + ((x[2::3] & 127) << 16); return x[x < Q][:n]
weight = lambda i, O: int(np.prod([(j + 1) * pow(j - i, -1, Q) % Q for j in O if j != i], dtype=object) % Q)
times = lambda c, s: intt(ntt(c) * ntt(s.reshape(-1, 256)) % Q).ravel()


class World:
    """Points of degree 1, pair keys and the messages of step 7."""
    def __init__(w, n, seed):
        rng = np.random.default_rng(seed); w.s2, w.xi = rng.integers(-4, 5, n), rng.integers(0, Q, n)
        w.pts = {k: [(v + r * (j + 1)) % Q for j in range(3)] for k, v, r in (('s2', w.s2, rng.integers(0, Q, n)), ('xi', w.xi, rng.integers(0, Q, n)))}
        w.key = {p: rng.bytes(32) for p in SETS[:3]}; w.rid = [rng.bytes(64) for _ in range(3)]; w.top = rng.integers(0, 16, (3, 1536)); w.shift = 16 * ((Q - 1) >> 11) * (rng.integers(0, 512, n) << 2) % Q
    def view(w, b, v):      # digest and challenge; view 2 holds a false reply to Top
        top = w.top[b].copy(); top[0] ^= v - 1; return H(H(w.rid[b], b, b"m"), top), sample_in_ball(challenge(H(b"mu"), top))
    def pad(w, i, O, d, item, n): return sum((1 if i < j else -1) * residues(n, w.key[min(i, j), max(i, j)], "kid", d, 7, item, Q, min(i, j), max(i, j)) for j in O if j != i)
    def point(w, i, c): return (w.pts['xi'][i] - 16 * times(c, w.pts['s2'][i])) % Q
    def send(w, i, b, v, O, pads, at=slice(None), item=0):
        d, c = w.view(b, v); x = w.point(i, c)[at]; return (weight(i, O) * x + (w.pad(i, O, d, item, len(x)) if pads else 0)) % Q
    def values(w, sent, pads, at=slice(None), item=0):
        """What the adversary forms from the messages on one item, the points of party 2 and its keys: each message beside its own point, and the sum over one list of openers."""
        out, bare = [], {}
        for (i, b, v, O), m in sent.items():
            d, c = w.view(b, v); bare[i, b, v, O] = u = (m - (w.pad(i, {2} & set(O), d, item, len(m)) if pads else 0)) % Q
            out.append((c, (weight(i, (i, 2)) * (u * pow(weight(i, O), -1, Q) % Q) + weight(2, (i, 2)) * w.point(2, c)[at]) % Q))
        for (x, u), (y, t) in itertools.permutations(bare.items(), 2):
            if x[1] == y[1] and x[3] == y[3]: c = w.view(*x[1:3])[1]; out.append((c, (u + t + (weight(2, x[3]) * w.point(2, c)[at] if 2 in x[3] else 0)) % Q))
        return out


def solve(values):
    """Each value may be xi' - 16 c s2, and a shown xi' has c = 0. It gives the first quotient of two values with all entries in [-4, 4]."""
    for (c, u), (e, t) in itertools.combinations(values, 2):
        den = ntt(16 * (e - c))
        if den.all():
            s = (intt(ntt(u - t) * np.array([pow(int(x), -1, Q) for x in den]) % Q) + 4) % Q - 4
            if (s <= 4).all(): return s


def replay(path, off, seed):
    w, state, sent, shown, first = World(256, seed), START, {}, [], None
    for kind, i, b, arg in path:
        if kind == 'open' and 'memory' not in off and state[1][b]: arg = (arg[0], state[1][b][1])      # under this rule the party reads its openers from memory
        t = step(state, (kind, i, b, arg), off)
        if isinstance(t, str): first = first or t; continue
        state = t
        if kind == 'open': sent[(i, b) + arg] = w.send(i, b, *arg, 'pads' not in off)
        if kind == 'spoil': shown = [(np.zeros(256, np.int64), w.xi)]
    s = solve(w.values(sent, 'pads' not in off) + shown)
    return s is not None and (s == w.s2).all(), first, len(sent)


word, named = lambda S: "".join(map(str, S)), lambda off: " + ".join(RULES[r] for r in off)
def told(act):
    kind, i, b, arg = act
    return f"spoil {b}" if kind == 'spoil' else f"P{i} {kind} {b}" + (f" (S {word(arg[0])}, openers {word(arg[1])})" if kind == 'join' else f" (view {arg[0]}, openers {word(arg[1])})" if kind == 'open' else "")


print("Part 1, the search")
found, count = search((), FAULT); check(f"all rules: no fault in {count} states", not found)
uses = {a: (lambda r, s, a=a: any(x[0] == a for x in r)) for a in range(3)} | {'spoil': lambda r, s: s[2]}
check("all rules: the block can open in each of the three attempts, and a batch that carries it can be spoiled", len(search((), uses)[0]) == 4)
FOUND = {('lock',): [SHOWN], ('drop',): [SHOWN], ('memory',): [TWO], ('pads',): [TWO], ('lock', 'drop'): [SHOWN], ('lock', 'bind'): [SHOWN], ('lock', 'bind', 'final'): [TWO, SHOWN], ('lock', 'kept'): [TWO, SHOWN],
         ('signers', 'kept'): [TWO, SHOWN], ('helpers', 'held'): [TWO, SHOWN]}
for off in [(r,) for r in RULES] + [k for k in FOUND if len(k) > 1]:
    got, count = search(off, FAULT); found = [x for x in FAULT if x in got]
    check(f"dropped: {named(off)} | " + (", or ".join(found) + ", and no other fault" * (len(found) < 2) if found else "no fault") + f" in {count} states" * (len(found) < 2), found == FOUND.get(off, []))

print("Part 2, shortest schedules on messages, on three keys each")
BOTH = ((0, 1), (0, 1))
for off, kind, first in ((('lock',), SHOWN, BOTH), (('drop',), SHOWN, BOTH), (('lock', 'bind', 'final'), TWO, BOTH), (('lock', 'kept'), TWO, None), (('signers', 'kept'), TWO, None), (('helpers', 'held'), TWO, None),
                         (('memory',), TWO, None), (('memory',), TWO, ((0, 1, 2), (0, 1))), (('pads',), TWO, None)):
    path = search(off, {kind: FAULT[kind]}, first)[0][kind]; a, b = ([replay(path, o, k) for k in range(3)] for o in (off, ()))
    print("     " + "; ".join(map(told, path)))
    check(f"dropped: {named(off)} | {'over the functionality, ' * (kind == SHOWN)}s2 of the block in {sum(x[0] for x in a)} of 3; under all rules in {sum(x[0] for x in b)}, " + (f"first refusal: {RULES[b[0][1]]}" if b[0][1] else f"with {b[0][2]} messages under pads on two views"),
          all(x[0] and x[1] is None for x in a) and not any(x[0] for x in b))

print("Part 3, step 8 by points, all three sign")
RUNS, LO, HI = SETS[:3], 129 + 3136, Q - 21 - 3136
def kernel(M):      # rows that span the left kernel modulo q
    n = len(M[0]); X, r = [[int(x) for x in row] + [int(i == j) for j in range(len(M))] for i, row in enumerate(M)], 0
    for col in range(n):
        p = next((k for k in range(r, len(X)) if X[k][col]), None)
        if p is not None:
            X[r], X[p] = X[p], X[r]; u = pow(X[r][col], -1, Q)
            for k in range(r + 1, len(X)): g = X[k][col] * u % Q; X[k] = [(x - g * y) % Q for x, y in zip(X[k], X[r])]
            r += 1
    return np.array([row[n:] for row in X[r:]], np.int64).reshape(-1, len(M))
def eight(views, macs, seed, a=512, key=None):
    """Signers 0 and 1 take these views and send on their blocks, of which they share the first, on a places. The coordinator replies with the true sum where it has one, and with a value inside the window elsewhere.
    An attempt with a reply outside the window closes, and the next one follows. Eleven sums modulo q stand for weights in the field of q^11 elements."""
    AT = [np.arange(a), np.arange(a, 768 + a // 2), np.arange(768 + a // 2, 1536)]
    for k in itertools.count():
        w = World(1536, 1000 * seed + k)
        if key: w.s2, w.pts['s2'] = key.s2, key.pts['s2']
        got = [w.values({(i, 0, views[i], O): w.send(i, 0, views[i], O, True, at, n) for i in O if i < 2}, True, at, n) for n, (O, at) in enumerate(zip(RUNS, AT))]
        reply = [np.concatenate([(got[n][-1][1] + w.shift[AT[n]]) % Q if all(views[j] == views[i] for j in O if j < 2) else np.full(len(AT[n]), Q // 2) for n, O in enumerate(RUNS)]) for i in (0, 1)]
        if all(((x >= LO) & (x < HI)).all() for x in reply): break
    digest = [H(w.view(0, views[i])[0], reply[i]) for i in (0, 1)]; chi = [residues(11 * 1536, "weights", d).reshape(11, 1536) for d in digest]; c = [w.view(0, v)[1] for v in views]
    mac = lambda d, i, j: H(w.key[0, 1], 8, d, i, j, size=32)
    form = lambda j, i: (chi[i] * ((w.point(j, c[i]) + w.shift - reply[i]) % Q) % Q).sum(1) % Q      # the point of party j under the view of signer i
    lists = {i: form(i, i) for i in (0, 1) if not macs or mac(digest[1 - i], 1 - i, i) == mac(digest[i], 1 - i, i)}      # the MAC that the other signer sent, against the own digest
    read = {i: (weight(i, (i, 2)) * x + weight(2, (i, 2)) * form(2, i)) % Q for i, x in lists.items()}
    if views[0] == views[1]: return len(lists), all((x == 0).all() for x in read.values())
    # The reader: sums[i] is chi_i times xi' - 16 c_i s2 on the shared block and on the block that signer i does not open. The latter has opened under the other challenge.
    on = lambda i, n, x: (chi[i][:, AT[n]] * x % Q).sum(1); sums = {i: (x + sum(on(i, n, (reply[i] - w.shift)[AT[n]] % Q) for n in (0, 2 - i))) % Q for i, x in read.items()}
    rows, back = [], lambda e, u, at: 16 * times(np.r_[e[0], -e[:0:-1]], np.bincount(at, u[at], 1536).astype(np.int64))      # u times 16 e s2 on these places, as a form in s2
    for v in kernel(np.r_[chi[0], chi[1]][:, AT[0]]) if len(sums) == 2 else []:
        u = [(v[11 * i:11 * i + 11, None] * chi[i] % Q).sum(0) % Q for i in (0, 1)]
        rows.append(np.r_[sum(back(c[1 - i] - c[i], u[i], AT[2 - i]) - back(c[i], u[i], AT[0]) for i in (0, 1)), sum((v[11 * i:11 * i + 11] * ((sums[i] - on(i, 2 - i, got[2 - i][-1][1])) % Q) % Q).sum() for i in (0, 1))] % Q)
    true = [(w.xi - 16 * times(e, w.s2)) % Q for e in c]; shut = not any((v == t[AT[0]]).any() for _, v in got[0] for t in true)
    return len(lists), shut, int((sums[0] == (on(0, 0, true[0][AT[0]]) + on(0, 2, true[0][AT[2]])) % Q).sum()) if sums else 0, rows, k + 1
got = eight((1, 1), True, 1); check(f"one view and true replies: {got[0]} honest lists leave, with value 0", got == (2, True))
a, b = ([eight((1, 2), m, k) for k in (2, 3, 4)] for m in (False, True))
check(f"two views, no MACs first: the list of signer 0 gives {[x[2] for x in a]} of 11 sums on the block of both honest signers, which stays shut, and on the block that signer 0 does not open", all(x[:3] == (2, True, 11) for x in a))
check(f"with 512 shut places the 22 sums of both signers leave {[len(x[3]) for x in a]} equations on s2", all(not x[3] for x in a))
check(f"control, MACs first: {sum(x[0] for x in b)} lists leave", all(x[0] == 0 for x in b))
key = World(1536, 5); runs = {m: [eight((1, 2), m, k, 8, key) for k in range(10, 120)] for m in (False, True)}; M = np.array(sum((x[3] for x in runs[False]), []))
for col in range(1536):
    p = col + int(np.flatnonzero(M[col:, col])[0]); M[[col, p]] = M[[p, col]]; M[col] = M[col] * pow(int(M[col, col]), -1, Q) % Q; M[col + 1:, col:] = (M[col + 1:, col:] - M[col + 1:, col:col + 1] * M[col, col:]) % Q
x = np.zeros(1536, np.int64)
for col in range(1535, -1, -1): x[col] = (M[col, -1] - (M[col, col + 1:1536] * x[col + 1:] % Q).sum()) % Q
right = int(((x + 4) % Q - 4 == key.s2).sum())
check(f"with 8 shut places they leave 14 an attempt: {right} of 1536 coefficients of s2 from 110 attempts that reach step 8, of {sum(x[4] for x in runs[False])}; control, MACs first: {sum(x[0] for x in runs[True])} lists leave",
      right == 1536 and all(len(x[3]) == 14 and x[1] for x in runs[False]) and not any(x[0] for x in runs[True]))
sys.exit(bool(bad))
