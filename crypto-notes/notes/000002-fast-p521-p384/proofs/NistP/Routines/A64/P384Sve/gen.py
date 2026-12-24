#!/usr/bin/env python3
"""gen.py: functions, parts and certificates for routine.S (needs symx64, svex and stagex on PATH).  Only TOP, with the statement, is trusted."""
import os, shutil, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.realpath(HERE + '/../../../../tools-machine')]
sys.setrecursionlimit(100000)
import carve, jobs, outline as O, prove, stage_lean
from carve import Element, LIMB, WORD, M64, U, p
put, units = stage_lean.put, lambda a, b: (a << 44, b << 44)
FRESH, EXACT, ENTRY = units(-1, 17), (0, U - 1), (-(153 << 44) - 1, 153 << 44)
LEAF = [units(-20, 40), units(-320, 320), units(-256, 256)]
STATE, ROW = [units(-36, 36), units(-36, 36), units(-56, 56), units(-40, 56), FRESH], [units(-3, 51), ENTRY, 'sign']


def side(*items):
    out, at = [], 0
    for x in items:
        ws, rs = (WORD, [(0, M64)] * 6) if x == 6 else ([pow(255, -1, p)], [(0, 255)]) if x == 'sign' else ([-1], [(-1, 0)]) if x == 'mask' else (LIMB, [x] * 8)
        out.append((list(range(at, at + len(ws))), ws, rs))
        at += len(ws)
    return out


# name: arguments, results, the same in Lean, the chain
VIA = dict(three=(LEAF * 3, [FRESH] * 3, 'side (leaf ++ leaf ++ leaf), side [fresh, fresh, fresh]', 'products 3'), two=(LEAF * 2, [FRESH] * 2, 'side (leaf ++ leaf), side [fresh, fresh]', 'products 2'),
           one=(LEAF, [FRESH], 'side leaf, side [fresh]', 'products 1'), double=(STATE, STATE, 'side state, side state', 'doubleChain'), seam=(STATE + ROW, STATE, 'side (state ++ row), side state', 'seamChain'))
NET = dict(point=([6] * 3, [EXACT] * 3, 'side [.number, .number, .number], side [exact, exact, exact]', 'pointChain'),
           table=([EXACT] * 3, [FRESH] * 65, 'side [exact, exact, exact], side (List.replicate 65 fresh)', 'tableChain'),
           start=(ROW[:2] + [FRESH], STATE, 'side [units (-3) 51, entry, fresh], side state', 'startChain'),
           finish=([STATE[0], STATE[2], FRESH, FRESH, 'mask'], [FRESH] * 3, 'side [units (-36) 36, units (-56) 56, fresh, fresh, .mask], side [fresh, fresh, fresh]', 'finishChain'))
DELTA = 2**384 - p


def extract(first):
    open(HERE + '/code.jobs', 'w').write('first %d\n' % first + jobs.text())
    rc, out = prove.run('symx64', HERE + '/code.jobs', HERE + '/code', HERE + '/routine.S', limit=1200)
    if rc or 'check false' in out:
        sys.exit(out)
    for x in ('jobs', 'probes'):
        if os.path.exists(HERE + '/code.' + x):
            os.remove(HERE + '/code.' + x)
    C = O.read(HERE + '/code.fn')
    j = C['join']
    node = {tuple(x): 'n%d' % b for b, x in j.at.values()}
    ends = [j.stmt(a) for a in j.outs]
    top = next(a for x, a in node.items() if x[0] == 'cat' and len(x) == 2 and x[1].endswith(':48:16') and a in ends[2])
    low = [next(a for a in x[2:4] if a[0] == 'n' and a != top and j.stmt(a)[0] == 'cat' and not j.stmt(a)[1].endswith(':32:32')) for x in ends]
    C['carry'] = O.cut(j, 'carry', j.ins(), low + [top])
    return C


def main():
    C, P = extract(0), prove.Parts(os.environ.get('PARTS') or tempfile.mkdtemp())
    table, carved = {f.id: f for f in C.values() if hasattr(f, 'id')}, {}
    for n, (i, o, *_) in {**VIA, **NET}.items():
        c = carved[n] = carve.Carve(carve.flat(C[n], table, jobs.THREES), [Element(['n%d' % j for j in at], ws, rs) for at, ws, rs in side(*i)], leaf=([[r] * 8 for r in LEAF], [FRESH] * 8))
        c.sequence(side(*o))
        P.prove(c.calls)
        print(n, 'calls', len(c.calls), 'certificates', len(P.items), sum(len(x[3]) for x in P.items.values()), 'bytes', flush=True)
    e = Element(C['carry'].outs, WORD + [2**384], [(0, M64)] * 6 + [(0, 1)], 'carry')
    x = Element(C['carry'].ins(), LIMB, [FRESH] * 8)
    x.made, e.made, e.total, C['carry'].name = True, (C['carry'], [x]), (0, 2**384 + 8 * DELTA), 'part'
    P.prove([e])
    used = [e.key] + list(dict.fromkeys(e.key for x in carved.values() for e in x.calls if e.kind != 'call'))
    first, text, number = len(used), {k: t for t, k in P.fns.items()}, {k: i for i, k in enumerate(used)}
    for x in carved.values():
        for e in x.calls:
            if e.kind == 'call':
                e.site[0][1] = str(int(e.site[0][1]) + first)
    calls = {n: x.text(lambda e: number[e.key]) for n, x in carved.items()}
    C = extract(first)
    named = {n: f for n, f in C.items() if hasattr(f, 'id')}

    def new(g):
        g.id, named[g.name] = first + len(named), g
        return g
    recode, digits, N = C['recode'], C['digits'], {n: new(calls[n]) for n in NET}
    g = O.Fn('look', 70)
    d = g.call(digits, g.ins(0, 6))
    r = g.call(C['limb'], d + g.ins(6))
    g.outs = [x for i in range(64) for x in (r[i], r[64 + i], g.add(['cat', '%s:%d:8' % (d[16 + i // 8], 8 * (i % 8))])[0])]
    look, turn = new(g), O.Fn('turn', 57)
    s = turn.ins(0, 40)
    for _ in range(5):
        s = turn.call(C['double'], s)
    turn.outs = turn.call(C['seam'], s + turn.ins(40))
    pick, fold, top = O.Fn('pick', 518, outs=['0x0'] * 1088), O.Fn('fold', 7, outs=['0x0'] * 6), O.Fn('top', 24)      # the first two are written in Lean
    for g in (turn, pick, fold, top):
        new(g)
    T, u = top.call(N['table'], top.call(N['point'], top.ins(6))), top.call(recode, top.ins(0, 6))
    r = top.call(pick, u[:6] + T[:512])
    s = top.call(N['start'], r[:16] + T[512:])
    for j in range(1, 64):
        s = top.call(turn, s + r[17 * j:17 * j + 17])
    s = top.call(N['finish'], s[:8] + s[16:24] + s[32:] + T[512:] + u[6:])
    s = [top.add(['app', '0', '7'] + s[8 * k:8 * k + 8]) for k in range(3)]
    top.outs = [a for x in s for a in top.call(fold, x)]
    own = [calls[n] for n in VIA] + [*N.values(), look, turn, top]
    fns = [text[k].replace('fn 0 part', 'fn 0 f%d' % k) for k in sorted({k[0] for k in used})] + [(setattr(g, 'id', 0), g.text())[1] for g in own]
    put(HERE + '/parts.fn', ''.join(t.replace('fn 0 ', 'fn %d ' % j, 1) for j, t in enumerate(fns)))
    put(HERE + '/parts.spec', ''.join(prove.spec('p', 'f%d' % k[0], *P.items[k][1:3]) for k in used))
    put(HERE + '/parts.cert', '\n'.join(P.items[k][3] for k in used))
    lean(named, first)


HAND = dict(recode='.given recodeFn [([⟨0, 0, 1⟩], List.range 7)], baseIn params384.n fmt384, digitsOut', look='.given select selectCases, noSide, noSide', turn='.net turnChain, side (state ++ row), side state',
            pick='.words, pickIn, pickOut', fold='.words, foldIn, side [.number]', top='.top ids.steps Ids.res, scaledIn params384.p params384.n fmt384, looseOut 3 fmt384')
TOP = '''set_option maxRecDepth 100000

namespace NS
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Arith NistP.Arith.Whole NistP.Cores
open NistP.Cores.P384Sve (side exact digitsOut)
open NistP.Arith.Lanes (noSide)

def carved : P384Sve.Found := .read (include_str "parts.fn") (include_str "parts.cert") (include_str "parts.spec")

def ids : Ids := ⟨IDS⟩

def named : Plan := [
  ROWS]

def all : Plan := after FIRST carved.items named

theorem ok : mulOk all ids code.core_2.fn = true := by native_decide

theorem impl {i f} (h : all.table[i]? = some (some f)) : Impl all.calls i f :=
  ⟨fun x => (Plan.implements (mulOk_plan ok).1 _ f h x).1, fun x => (Plan.implements (mulOk_plan ok).1 _ f h x).2.1⟩

-- CERT fastp384_core_mul_sve2_int whole correct,constant-time,safe,abi NS.layer
/-- STATUS: fastp384_core_mul_sve2_int, called by the procedure call standard, touches only its buffers, its stack and its constants, runs in constant
time, and writes Jacobian coordinates of [k]P, for 1 ≤ k < n and a finite point of the curve in canonical Jacobian coordinates.
The buffers lie apart, the results are any six words each, and the vector length is any. -/
theorem layer : Isa.A64.Layer prog "Lm_fastp384_core_mul_sve2_int" code.core.sig false Shell.P384.CoreMulScaled :=
  code.core.layer (F := all.calls) IMPLS
    (Plan.pre (mulOk_plan ok).1 (mulOk_plan ok).2 (i := CORE) (by decide +kernel)) (Shell.P384.coreScaled (mul_sound ok))

theorem signature : code.core.sig.args.map (fun a => (a.size, a.out)) = [(144, true), (48, false), (144, false)] ∧ code.core.sig.stack = STACK ∧ code.core.sig.mx = none := by decide +kernel

end NS
'''


def lean(named, first):
    ns, head = 'NistP.Routines.A64.P384Sve', '-- Generated by gen.py. Do not edit.\n'
    digest, at = lambda *l: stage_lean.digest([HERE + '/' + x for x in l]), {n: k for k, n in enumerate(named)}
    put(HERE + '/Code.lean', head + digest('routine.S', 'code.con', 'code.fn', 'code.abi64') + ''.join('import %s\n' % m for m in (
        'Isa.Include', 'Isa.Sym.Extract', 'NistP.Machine.Compiled', 'Isa.A64.AbiExtract', 'Isa.A64.AbiJobsSound', 'Isa.A64.LayerSound')) +
        '/-! # The program and the contracts of its pieces -/\nnamespace %s\nopen Isa Isa.Core Isa.X86 Isa.Sym\n\na64_program prog "routine.S"\n\n'
        'sym_extract code prog "code"\n\nabi_extract64 code prog "code"\n\nend %s\n' % (ns, ns))
    rows = []
    for n in named:
        f = {'pick': 'pickFn ids.look', 'fold': 'foldFn'}.get(n) or ('code.%s.fn' if at[n] <= at['core_2'] else 'carved.fn "%s"') % n
        x = HAND.get(n) or n in VIA and '.via (carved.fn "%s_calls") (%s), %s' % (n, VIA[n][3], VIA[n][2]) or n[-6:] == '_calls' and '.net %s, %s' % NET[n[:-6]][:1:-1]
        rows.append('⟨%s, %s, %s⟩' % (f, x, 'tableKeep' if n == 'table_calls' else '[]') if x else '{ f := %s }' % f)
    t = TOP
    for a, b in dict(NS=ns, IDS=', '.join(str(first + at[n]) for n in 'three limb double seam point_calls table_calls start_calls finish_calls recode look turn pick fold'.split()) + ', %d' % (first + at['top']), ROWS=',\n  '.join(rows), FIRST=str(first),
                     IMPLS=' '.join('(impl (by decide +kernel))' for n in 'recode point digits three two one table limb start double seam finish join'.split()), STACK=open(HERE + '/routine.S').read().split('#@ stack ')[1].split()[0], CORE=str(first + at['core_2'])).items():
        t = t.replace(a, b)
    put(HERE + '/Top.lean', head + digest('parts.fn', 'parts.cert', 'parts.spec') + 'import %s.Code\nimport %s.Mul\n\n' % (ns, ns) + t)
    both = open(HERE + '/Code.lean').read().split('/-!')      # for faults.py
    put(HERE + '/whole.txt', 'import %s.Mul\n' % ns + both[0][both[0].index('import'):] + '/-!' + both[1] + t)


if __name__ == '__main__':
    main()
