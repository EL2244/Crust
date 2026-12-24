# reference.py: what Check reads and tests, from the chain's two Python verifiers, which share no code with the merge library
import os, subprocess, importlib.util, collections
import numpy as np
import gates
from gates import gc, M, ZE, U, xr
HERE = os.path.dirname(os.path.abspath(__file__))
CHAIN = HERE + '/../../logged-design/chain'

def module(name, path, edits=()):
    source = open(path).read()
    for a, b in edits:
        assert source.count(a) == 1, a
        source = source.replace(a, b)
    m = importlib.util.module_from_spec(importlib.util.spec_from_loader(name, None))
    exec(compile(source, path, 'exec'), m.__dict__)
    return m

# The group's Check, edited to record the strings that it hashes and the difference of the two sides of each sum
group_check = module('recording_check', CHAIN + '/payment/check.py', [
    ("hl=lambda t,d,w:TS.new(data=d+bytes(-(len(d)+8)%136)+le(w|t<<51,7),", "SEEN=[];DEF=[];hl=lambda t,d,w:TS.new(data=(SEEN.append(d+bytes(-(len(d)+8)%136)+le(w|t<<51,7)+b'\\x9f'),SEEN[-1][:-1])[1],"),
    ("t('1',(on(P[0],64)==y0).all());t('2',(on(P[1],32)==dot(P[0],xs(r[0],316))).all());t('2b',(on(P[2],m3)==dot(P[1],xs(r[1],156))).all())",
     "DEF.extend([on(P[0],64)^y0,on(P[1],32)^dot(P[0],xs(r[0],316)),on(P[2],m3)^dot(P[1],xs(r[1],156))])"),
    ("t('3',(dot(P[2],xs(r[2],n3))==", "DEF.append((dot(P[2],xs(r[2],n3))^"), ("dot(np.array(ps_),v0)).all())", "dot(np.array(ps_),v0)))"),
    ("t('4',(xr(XT*(z[3::4]&1)[:,None])==", "DEF.append((xr(XT*(z[3::4]&1)[:,None])^"), ("dot(v0,XT[:De]))).all())", "dot(v0,XT[:De]))))"),
    ("t('5',(xr(bm(R_,col.T))^bm(mth,om[:,0])==xr(bm(z[:,None],XX))).all())", "DEF.extend(kb(xr(bm(R_,col.T))^bm(mth,om[:,0])^xr(bm(z[:,None],XX))))"),
    ("    t('tie',", "    del SEEN[:n0];N_=len(SEEN);t('tie',"), ("    if bad and fast:return bad\n    ZE=", "    del SEEN[N_:]\n    ZE="),
    ("t('stm',sane(T,S));", "t('stm',sane(T,S));n0=len(SEEN);")])
approval_check = module('approval_check', CHAIN + '/approval/check.py')

def tables(P):
    if not hasattr(P, 'tables'):
        import primitives as pr
        path = P.d + '/tables.ser'
        subprocess.check_call([HERE + '/build/tables%d' % P.K, pr.P0.hex(), path]); P.tables = group_check.tabs(path)
    return P.tables

def group(P, c, wire):
    group.wire = wire
    del group_check.SEEN[:], group_check.DEF[:]
    group_check.check(tables(P), c.hd + c.tab.b.raw[784:P.nstm], c.stub, wire)
    return list(group_check.DEF), list(group_check.SEEN)

def approval(P, c, cell, states, defects, rng):
    """Replaces the approval's strings by random ones, writes their calls into the slot's inputs, and adds the defects of T1 to T4."""
    import primitives as pr
    a = approval_check
    ty = a.Ty([3, 7, 64, 4, 37, 5, 26, 4, 60], pr.P0, pr.HM[0], [0, 0, 0]); ty.ty = P.tya      # the type's digest on this branch
    T = ty.tests(ty.derive(c.f.m, c.g, c.ap)); L, E, hint, T1, T2 = T[:5]
    B = {n: rng.integers(0, 65536, v[1]).astype(U) for n, v in L.items()}
    for t, const, target, name in E:
        if name == 'fixed': B[target[0]][target[1]:target[1] + target[2]] = const[:target[2]]
    order = ['c%d' % q for q in range(37)] + ['n%d.%d' % (q, b) for q in range(37) for b in range(4)] + ['k0', 'm2', 'm3', 'rt', 'k1', 'k2']
    at = len(cell) - sum(len(B[n]) // 68 for n in order)
    port = states[port_call(P, c, cell, states)][:14].view(U).reshape(7, 8)
    for n in order:
        s = np.zeros(25, np.uint64)
        for k in range(len(B[n]) // 68):
            s[:17] ^= B[n][68 * k:68 * k + 68].view(np.uint64); states[at] = s; s = gates.permute(s); at += 1
    val = lambda t: ty.val(L, dict(B), t)
    for t, const, target, name in E:
        if name[0] == 'T': defects.append(val(t + [(target[0], target[1], a.KA[:target[2]])]) ^ const)
    Y = [val(t) for t in hint]; e, f, g = map(val, T2)
    defects += [xr(np.array([a.fr(y, j) for j, y in enumerate(Y)])) ^ val(T1), M(e, f) ^ g] + list(port ^ B['rt'][:56].reshape(7, 8))
    approval.hints = np.array([e, f] + [Y[(i + 8) % 16] for i in range(16)])
    return [B[n].tobytes() for n in order]

def port_call(P, c, cell, states):      # the first call of the group's string that starts with rk
    T = tables(P); o = 32 + 384 + 16 * T['NPW'] - 384 - 112
    rk = np.frombuffer(group.wire[o:o + 112], np.uint64)
    return next(i for i, s in enumerate(states) if (s[:14] == rk).all())

def same_strings(slot, hashed):
    """Every string that Check hashes is a string of the slot. The others hold hints."""
    a, b = collections.Counter(slot), collections.Counter(hashed)
    return '%d of %d, and %d more' % (sum((a & b).values()), sum(b.values()), sum((a - b).values()))

def expected(P, kind, child):
    """16-bit symbols that a body leaves free, and those that digests test"""
    if child is None: return 0, 0
    if 'merge' in kind:
        rounds = len(child.r)
        return len(child.body) // 2 + sum(32 * (8 - r[0]) for r in child.r), 32 * rounds      # idle siblings of the climbs are free
    free, tested = len(child.body) // 2 + 5 * 68, 7 * 30      # five calls hold the hints of test (5)
    if child.ap:      # the wire, rk, and what unpacking computes: 4 + 15 + 1 words of the messages, and a word and 26 symbols a column
        free, tested = free + len(child.ab) // 2 + 56 + 8 * 20 + 37 * (8 + 26), tested + 3 * 30
    return free, tested

def symbols_are_gates(P):
    """(Al): each symbol that the tables weigh, quarter by quarter, at a random point of K^1664"""
    rng = np.random.default_rng(3)
    v = rng.integers(0, 65536, (1664, 8)).astype(U); phase = v[1600:1604]
    rc = [xr(np.array([phase[s] * gates.RC[3 * s + j][:, None] for s in range(4)])) for j in range(3)]
    row = v.copy(); row[1620], row[1621] = v[1663], v[1662]
    g, symbols = gates.gates(row), gc.syms(v[:1600].reshape(25, 64, 8), v[1600:], rc)
    first = dict(list(zip([0, 1, 2, 3, 15, 16, 17, 18, 19, 20, 21, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22], range(144, 232, 4))) + [(26, 234), (27, 238)])
    used = sorted({t[3] for t in tables(P)['T']})
    same = lambda y: (np.array(gates.quarters(symbols[y])) == (g[first[y]:first[y] + 4] if y != 14 else M(g[232], xr(ZE[::8]))[None])).all()
    return '%d of %d' % (sum(y in first or y == 14 for y in used if same(y)), len(used))

# ---- the layouts of lean/systems/logged-ledger-theorems/Join: cell4, cell1 (SlotOverFourNode, SingleSlotNode and their wide forms), cellP, and sc4, sc1, scP
def lean_cells(kind, j, cell):
    if kind == 'four-slot merge':
        b, calls = (15, 1965) if j == 31 else (17, 2069)
        f = lambda n: (n // b, n % b) if n < 32 * b else (32 + n % 32, n // 32 - b) if n < 64 * b else (n % 64, n // 64)
    elif kind == 'one-slot merge':
        b, calls = (8, 1001) if j == 31 else (9, 1033)
        f = lambda n: (n // b, n % b) if n < 23 * b else (23 + (n - 23 * b) % 41, (n - 23 * b) // 41) if n < 64 * b else (n % 64, n // 64)
    else:
        # cellP is for columns of 8 blocks. Its rule, for b blocks: column q, block k at (q, k); the approval's columns in the next three groups; the rest rising
        b = next(n for n in range(1, 40) if cell[n] == 1)
        group = len(cell) - 351 * (kind != 'group')
        taken = {64 * g + q for q in range(40) for g in range(b)} | {64 * (b + g) + q for q in range(37) for g in range(3)}
        rest = (c for c in range(64 * j) if c not in taken)
        return np.array([64 * (n % b) + n // b if n < 40 * b else 64 * (b + (n - group) % 3) + (n - group) // 3 if group <= n < group + 111 else next(rest) for n in range(len(cell))])
    return np.array([64 * g + a for a, g in map(f, range(calls))])

def lean_monomials(kind):
    scalars = lambda *s: {(None, k) for k in s}
    columns = lambda n, s=None: {(q, s) for q in range(n)}
    if kind == 'four-slot merge': return scalars(*(64 + 5 * c + k for c in range(4) for k in (0, 2, 3, 4)), 104, 105, 106, 107, 62, 63) | columns(32)
    if kind == 'one-slot merge': return scalars(64, 104, 66, 67, 68, 63) | columns(23)
    group = scalars(64, 65, 66, 67, 63) | columns(40)
    return group if kind == 'group' else group.union(scalars(54, 78, 77, *range(80, 87)), *(columns(37, s) for s in range(72, 77)))
