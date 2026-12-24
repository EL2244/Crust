# slots.py K [quick]: the mechanical checks of Lemma S2.4 on the chain's merge library at capacity K (LD = a folder made by build.sh).
# Each kind of child is laid into a slot, and the slot's equations are read off the prover one monomial at a time.
import os, re, sys, collections, random
HERE_ = os.path.dirname(os.path.abspath(__file__))
CHAIN = HERE_ + '/../../logged-design/chain'
sys.path.insert(1, CHAIN)
K_STEP, QUICK = int(sys.argv[1]), len(sys.argv) > 2
os.environ.update(E='64', LAG='4', LA='16', MD='3', BR='0:M:%d' % K_STEP, REAL='lan', T0=str(64 * 3 + 50), LIVE='3', THR='1')
from parties import *
import numpy as np
import gates, reference

rng, rnd = np.random.default_rng(1), random.Random(1)
U, M, ZE = np.uint16, gates.M, gates.ZE
P = lib(1)
N = C.CDLL(P.d + '/libnd_M_%d.so' % K_STEP)
N.slot_inputs.restype = C.POINTER(C.c_uint64)
ptr = lambda a: a.ctypes.data_as(C.c_void_p)
def aligned(n, dtype=U, width=8):
    raw = np.zeros(n * width * np.dtype(dtype).itemsize + 64, np.uint8)
    o = -raw.ctypes.data % 64
    return raw[o:o + n * width * np.dtype(dtype).itemsize].view(dtype).reshape(n, width)
rand = lambda n: rng.integers(0, 65536, (n, 8)).astype(U)
key = lambda x: x.tobytes()

# ---- coins: strips, groups and lanes, entries, constants (in, out), columns, scalars
WA, WB, UZ, UF, LQ, SC, COINS = 0, 64, 128, 192, 320, 384, 1280
JUNCTION, CAPACITY, PHASE, TIE = range(39), 39, range(48, 52), 852
def coins(c):
    a = aligned(COINS); a[:] = c; N.slot_coins(ptr(a))
def total(c):
    coins(c); o = aligned(1); N.slot_sum(ptr(o)); return o[0].copy()
def unit(*i):
    c = np.zeros((COINS, 8), U); c[list(i), 0] = 1; return c
group = lambda j: WB + (j if j < 32 else j + 26)

# ---- children
chain = Twin()
dev, other = Device(b'a' * 32), Device(b'b' * 32)
host = Host(dev, 4)
chain.mine(mint=[host.addr(G('h', i), 12) + (10**7,) for i in range(30)]); chain.mine(n=MD + BACK)
notes = host.notes(chain.F)
ring = host.pay(chain.F, [(other.addr(0, 1), 5, b'')], G('f', 0), ins=notes[:2], n=16)[0]      # eight groups under one stub, both epochs' names
assert len(ring.f.nf) == 2
groups = ring.fill(chain.F)
four = merge(chain.F, join([ring]), levels=1); one = merge(chain.F, join([ring]), ty=3)
ct = four.ct(chain.F)
KINDS = {'void': None, 'group': groups[5], 'group with approval': groups[1], 'four-slot merge': four.tops[0], 'one-slot merge': one.tops[3]}

def lay(node, child, body=None, approval=None):
    if child is None: return N.slot_open(node, None, None, 0, None, 0)
    if type(child) is Nd: rec, body = derive(P, child, ct, set())[0], body or child.body
    else: rec, body, approval = P.leafrec(child), body or child.body, approval or child.ab
    lay.keep = rec, body, approval
    return N.slot_open(node, C.c_void_p(rec.h), body, len(body), approval, len(approval or b''))
def layout():
    s, m = (C.c_int * 3)(), np.zeros(16384, np.int16); N.slot_layout(s, ptr(m)); return s[0], m[:s[1]].astype(int)
def fill():
    w = aligned(1664); N.slot_fill(ptr(w)); return w
inputs = lambda n: np.ctypeslib.as_array(N.slot_inputs(), (n, 25))

# ---- equations that carry the coins of a cell
def local_equations(j_max):
    """{(strip, group, coin, i): terms}: the part of one equation that the i-th basis element of K over B weighs. A term is (cell, side, gate)."""
    c = np.zeros((COINS, 8), U); c[UF:LQ] = rand(128); c[SC:] = rand(COINS - SC); coins(c)
    table = {key(w): (k, i) for i in range(8) for k, w in zip(range(UF, COINS), M(c[UF:], ZE[16 * i])) if w.any()}
    place, weight = np.zeros(4096, np.int32), aligned(4096)
    N.slot_local(-1, 0, None, None)
    eqs = collections.defaultdict(set)
    for j in range(j_max):
        for a in range(64):
            for p, w in zip(place, weight[:N.slot_local(a, j, ptr(place), ptr(weight))]):
                parts = [table[key(w)]] if key(w) in table else next(([v, table[key(w ^ np.frombuffer(y, U))]] for y, v in table.items() if key(w ^ np.frombuffer(y, U)) in table), None)
                assert parts, 'a weight is no sum of two monomials of degree 3'
                for k, i in parts: eqs[a, j, k, i].add((p // 144, p // 72 % 2, p % 72))
    return eqs

def census(eqs, cells):
    """Solves the equations call by call. Returns the free input gates and the equations left as tests."""
    known, free, done, order, users = set(), set(), set(), [], collections.defaultdict(list)
    for e, terms in eqs.items():
        for c, side, g in terms: users[c, side, g].append(e)
    unknown = lambda e: [t for t in eqs[e] if (t[0] not in done if t[1] else (t[0], t[2]) not in known)]
    used, todo = set(), set(range(cells))
    while todo:
        progress = False
        for c in sorted(todo):
            blocked = False
            for g in range(72):
                if (c, g) in known: continue
                open_ = [(e, unknown(e)) for e in users[c, 0, g] if e not in used]
                e = next((e for e, u in open_ if len(u) == 1), None)
                if e: used.add(e); known.add((c, g)); progress = True
                elif any(t[1] for _, u in open_ for t in u): blocked = True      # waits for an output
            if blocked: continue
            for g in range(72):
                if (c, g) in known: continue
                e = next((e for e in users[c, 0, g] if e not in used and len(unknown(e)) == 1), None)
                if e: used.add(e)
                else: free.add((c, g))
                known.add((c, g))
            todo.remove(c); done.add(c); order.append(c); progress = True
        assert progress, 'the calls depend on one another in a cycle'
    return free, [e for e in eqs if e not in used]

def strings(eqs, cell, states):
    """The strings that the slot hashes: chains of calls joined by the equations on capacities."""
    prev = {}
    for (a, j, k, i), terms in eqs.items():
        if SC + CAPACITY <= k < SC + CAPACITY + 4 and len(terms) == 2: prev[64 * j + a] = next(c for c, side, _ in terms if side)
    at = {c: s for c, s in zip(cell, states)}
    block = lambda c: (at[c][:17] ^ (gates.permute(at[prev[c]])[:17] if c in prev else 0)).tobytes()
    out = []
    for c in set(cell) - set(prev.values()):
        s = [c]
        while s[-1] in prev: s.append(prev[s[-1]])
        out.append(b''.join(map(block, s[::-1])))
    return out

# ---- equations without the coins of a cell
def global_values():
    """{monomial: value on the present rows} for scalars, columns, and columns times scalars; zero values are left out."""
    v = {(k,): total(unit(k)) for k in list(range(LQ, LQ + 64)) + list(range(SC, SC + 320))}
    c = np.zeros((COINS, 8), U); c[LQ:SC] = rand(64); alone = total(c)
    for k in range(SC, SC + 320):
        c[k, 0] = 1; mixed = (total(c) ^ alone ^ v[k,]).any(); c[k, 0] = 0
        if mixed: v.update({(q, k): total(unit(q, k)) ^ v[q,] ^ v[k,] for q in range(LQ, SC)})
    return {m: x for m, x in v.items() if x.any()}

def matched(values, defects):
    """One to one: every test of Check has a monomial whose equation takes its defect, and no other monomial is left."""
    a, b = collections.Counter(map(key, values.values())), collections.Counter(key(d) for d in defects if d.any())
    return len(defects) if a == b and len(values) == len(defects) else 'equations %d, tests %d, unmatched %d and %d' % (len(values), len(defects), len(a - b), len(b - a))

lean = lambda m: (next((k - LQ for k in m if k < SC), None), next((k - SC for k in m if k >= SC), None))      # (column coin, scalar)

def ties(wide):
    """Entries of the wide row that a tie fixes, each under a monomial of its own."""
    c = np.zeros((COINS, 8), U); c[WB + 32:WB + 58] = rand(26); c[UZ:UF] = rand(64); c[SC + TIE, 0] = 1
    if total(c).any(): return 'a tie fails on the filled row'
    n, entries = 0, range(0, 1640, 23 if QUICK else 1)
    for e in entries:
        w = aligned(1664); w[:] = wide; w[e, 0] ^= 1; N.slot_wide(ptr(w))
        n += (total(c) == M(c[WB + 32 + e // 64], c[UZ + e % 64])).all()
    N.slot_wide(ptr(wide))
    return '%d of %d' % (n, len(entries))

# Entries of the wide row that a kind leaves idle: the product gate's two and the second set of hints, unless there is a use for them
IDLE = {'group': slice(1622, 1664), 'group with approval': slice(1640, 1664), 'four-slot merge': slice(1640, 1664), 'one-slot merge': slice(1640, 1664)}
garbage = lambda b: rnd.randbytes(len(b))

# ---- the parts that all kinds share
failed = []
def say(text):      # a line fails if it holds False, 'unmatched', 'fails', a nonzero count of free capacities, or two counts 'a of b' that differ
    print('  ' + text, flush=True)
    failed.extend(p.strip() for p in text.split('|') if 'False' in p or 'unmatched' in p or 'fails' in p or re.search(r'capacities [1-9]', p) or any(a != b for a, b in re.findall(r'(\d+) of (\d+)', p)))

def shared(node):
    lay(node, KINDS['group']); j, cell = layout(); fill()
    v = rand(1664); v[1640:] = 0; row, out = aligned(1664), aligned(320); row[:] = v; N.gate_values(ptr(row), ptr(out))
    say('gates 0-241 equal the list of S2 at a random point:' + ' %s' % ((out[:242] == gates.gates(v)).all()))
    rows, state, good = np.zeros(104, np.uint64), inputs(len(cell)), True
    for i in rnd.sample(range(len(cell)), 5):
        N.call_rows(i, ptr(rows)); g = [gates.gates(gates.from_bits(rows[26 * s:26 * s + 26])) for s in range(4)]
        good &= (g[0][72:144] == gates.symbols(state[i])).all() and (g[3][:72] == gates.symbols(gates.permute(state[i]))).all()
        good &= all((g[s][:72] == g[s + 1][72:144]).all() for s in range(3)) and all(rows[26 * s + 25] & 15 == 1 << s for s in range(4))
    say('four rows hold a call:' + ' %s' % (good))
    # junctions: under each coin, Fw of row e and Bk of row e + 1 take the same basis weights; the 13 coins of a junction cover all 72 gates
    a, g, w, good = 9, j - 1, aligned(64 * 5 * 4 * j), True
    for e in range(3):
        seen = []
        for k in range(13):
            coins(unit(WA + a, group(g), SC + 13 * e + k)); N.slot_rows(a, ptr(w)); t = w.reshape(4 * j, 5, 64, 8)
            fw, bk = np.concatenate([t[4 * g + e, 0], t[4 * g + e, 1, :8]]), np.concatenate([t[4 * g + e + 1, 2], t[4 * g + e + 1, 3, :8]])
            on = np.nonzero(fw.any(1))[0]; good &= (fw == bk).all() and (fw[on] == ZE[::16][:len(on)]).all() and t.any(3).sum() == 2 * len(on); seen += list(on)
        good &= sorted(seen) == list(range(72))
    for s in range(4):
        coins(unit(WA + a, group(g), SC + PHASE[s])); N.slot_rows(a, ptr(w)); t = w.reshape(4 * j, 5, 64, 8)
        good &= t.any(3).sum() == 1 and (t[4 * g + s, 4, 14] == ZE[0]).all()      # weighs the sum of 2^i v_(1600 + i)
        N.slot_rows(0, ptr(w)); good &= t.any(3).sum() == 1 and (t[0, 4, 15] == ZE[s]).all()      # the constant 2^s stands in the first cell
    say('junctions and phases, one coin each:' + ' %s' % (good))
    mu = 2 if P.nt[node][0] == 4 else 1; rows, good = np.zeros(26 * 32, np.uint64), True
    for _ in range(4):
        k, x = rnd.randrange(64 * 2), rnd.randrange(2048 * mu)
        good &= N.packing(k, x, ptr(rows)) == gates.packed(rows.reshape(32, 26)[:16 * mu], mu, x)
    say('a committed value is the sum of beta_j X^p b_jp, %d rows a polynomial:' % (16 * mu) + ' %s' % (good))
    say('(Al): symbols of the tables that are gates' + ' %s' % (reference.symbols_are_gates(P)))

print('K', K_STEP, 'calls of Check:', {k: (lay(2, c), len(layout()[1]))[1] for k, c in KINDS.items()}, 'j', layout()[0], 'room', 64 * layout()[0])
for node, slots in ((2, 'four'), (3, 'one')):
    print(slots, 'slots'); shared(node)
    for kind, child in KINDS.items():
        if node == 3 and kind != 'four-slot merge' and QUICK: continue
        assert lay(node, child) & ~512 * (type(child) is not Nd) == 0
        j, cell = layout(); fill(); c = rand(COINS); z = [total(M(c, ZE[t])) for t in range(1, 6)]
        line = ['cells distinct', len(set(cell)) == len(cell) <= 64 * j, '| honest sum is 0', not any(x.any() for x in z)]
        eqs = local_equations(j); free, tests = census(eqs, 64 * j); used = set(cell)
        want = reference.expected(P, kind, child)
        line += ['| local equations', len({e[:3] for e in eqs}), '| free symbols', sum(c in used for c, _ in free), 'of', want[0], '| tested symbols', len(tests), 'of', want[1],
                 '| free capacities', sum(g > 67 for _, g in free)]
        if child is None:
            wide = fill(); line += ['| tied entries', ties(wide), '| idle entries are 0', not wide.any() and not global_values()]
        else:
            if type(child) is Nd:
                lay(node, child, garbage(child.body)); m, d = (C.c_int * 256)(), aligned(256); defects = list(d[:N.slot_defects(m, ptr(d))])
            else:
                body = garbage(child.body); lay(node, child, body); defects, hashed = reference.group(P, child, body)
                if child.ap: hashed += reference.approval(P, child, cell, inputs(len(cell)), defects, rng)
                mine_ = strings(eqs, cell, inputs(len(cell))); line += ['| strings as Check hashes them', reference.same_strings(mine_, hashed)]
            wide = fill()
            if type(child) is not Nd and child.ap: wide[1622:1640] = reference.approval.hints; N.slot_wide(ptr(wide))
            values = global_values()
            line += ['| cells and monomials as in Lean', (cell == reference.lean_cells(kind, j, cell)).all() and {lean(m) for m in values} == reference.lean_monomials(kind)]
            line += ['| tests matched', matched(values, defects), '| tied entries', ties(wide), '| idle entries are 0', not wide[IDLE[kind]].any()]
            c = rand(COINS); z = np.array([total(M(c, gates.kb(t))) for t in range(1, 6)]); line += ['| degree at most 3', gates.degree3(z)]
        say(kind + ': ' + ' '.join(map(str, line)))
if layout()[0] == 31:
    wider = np.zeros(16384, np.int16)
    same = all((wider[:N.type_cells(t, 35, ptr(wider))] == reference.lean_cells(k, 31, None)).all() for t, k in ((2, 'four-slot merge'), (3, 'one-slot merge')))
    say('merge proofs of j = 31 keep their cells in a slot of j = 35: %s' % same)
print('failed:', failed or 'none')
