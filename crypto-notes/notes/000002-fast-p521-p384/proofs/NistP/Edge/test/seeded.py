#!/usr/bin/env python3
"""seeded.py: faults put into the parser and into the meaning, one at a time; each is to show in TestReadC.lean, in small.py, on shake256.h or on random functions (fuzz.py),
as a difference from clang's reading or in the runs.  Those marked park lie in forms that no text of the proofs has; they and the unchanged case are not to show.  Exit status 1 if a case goes otherwise.  Needs lean and leanc of the package's toolchain, whose bin goes last on PATH (it has a clang of its own)."""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.realpath(here + '/../../..')
FAULTS = [l.split(' @ ') for l in r'''
none @ Core @ x @ x
Cpp @ Cpp @ hide := h ++ u.hide @ hide := ["ROL"] ++ h ++ u.hide
Cpp @ Cpp @ spaced t <$> if joined then pure a else full a @ spaced t <$> pure a
Cpp @ Cpp @ "&&" => x != 0 && y != 0 @ "&&" => x != 0 || y != 0
Cpp @ Cpp @ opened := (!done, true, true) :: o @ opened := (true, true, true) :: o
Cpp @ Cpp @ (if s.startsWith "0" then 8 else 10, s) @ (10, s)
ReadC @ ReadC @ ("^", 4, .xor), ("&", 5, .and) @ ("^", 5, .xor), ("&", 4, .and)
ReadC @ ReadC @ ("<<", 8, .shl), (">>", 8, .shr), ("+", 9, .add) @ ("<<", 9, .shl), (">>", 8, .shr), ("+", 8, .add)
ReadC @ ReadC @ a ← arith o a (← R.binary (level + 1)) @ a ← arith o a (← R.binary level)
ReadC @ ReadC @ s.bits == t.bits && !s.signed then u @ s.bits == t.bits && s.signed then u
ReadC @ ReadC @ .bits < 32 then pure { ty := i32 @ .bits < 16 then pure { ty := i32
ReadC @ ReadC @ (32, false, !l && (u || !dec)) @ (32, false, !l)
ReadC @ ReadC @ (64, false, u || !dec) @ (64, false, true), (32, true, false)
ReadC @ ReadC @ if union then 0 else (l.size + a - 1) / a * a @ if union then 0 else l.size
ReadC @ ReadC @ size := (l.size + l.align - 1) / l.align * l.align @ size := l.size
ReadC @ ReadC @ pure (.int 8 (!(← read).switches.contains "__CHAR_UNSIGNED__") true) @ pure (.int 8 false true)
ReadC @ ReadC @ return { ty := a.ty, code := op o (← intTy a.ty) a.code b.code } @ return { ty := b.ty, code := op o (← intTy b.ty) a.code b.code }
ReadC @ ReadC @ (.seq code (.get t))), drop @ code), drop
ReadC @ ReadC @ join (← truth a) (← zeroOne b) @ join (← truth a) (← truth b)
ReadC @ ReadC @ return .loop b (choice c .unset .brk) @ return .loop (guarded c b) .unset
ReadC @ ReadC @ let zeros := !whole && @ let zeros := false && !whole &&
ReadC @ ReadC @ let b := (← strings) ++ [0]\n    pure { ty := .arr @ let b := (← strings)\n    pure { ty := .arr
ReadC @ ReadC @ else do pure (.narrow e.code (.num (← sizeOf' e.ty))) } @ else pure e.code }
ReadC @ ReadC @ (p.restrict || q.restrict) && @ (p.restrict && q.restrict && p.len == q.len) &&
ReadC @ ReadC @ (c :: r).take 3 @ (c :: r).take 2
park @ ReadC @ (.set (x + 1) (.num 0)) @ (.set (x + 1) (.num 1))
ReadC @ ReadC @ pure (some (.set x (.get y))) @ pure (some (.set x (.get (y + 1))))
park @ ReadC @ pure (some (.set x e.code)) @ pure (some (.set x (shift e.code 8)))
park @ ReadC @ pure (some (.set x (.num 0))) else @ pure (some (.set x (.num 1))) else
ReadC @ ReadC @ let code := seqs (r.push (.get x)).toList @ let code := seqs ((r.extract 1).push (.get x)).toList
park @ ReadC @ saver := true })\n    return .unset @ saver := true })\n    return .stop
ReadC @ ReadC @ named := some e.ty @ named := some (if e.ty.isPtr then e.ty else .int 32 false)
Core @ Core @ then (n : Int) - 2 ^ t.bits else n @ then n else n
Core @ Core @ if t.wraps ∨ t.val (t.pat z) = z then @ if True then
Core @ Core @ | .div => if b = 0 then none else t.fit ((t.val a).tdiv @ | .div => if b = 0 then none else t.fit ((t.val a).fdiv
Core @ Core @ t.pat ((t.val a).tmod @ t.pat ((t.val a).fmod
Core @ Core @ some (t.pat (t.val a >>> b)) @ some (a >>> b)
Core @ Core @ if b < t.bits ∧ (t.wraps ∨ 0 ≤ t.val a) then @ if b < t.bits then
Core @ Core @ | .shr => if b < t.bits then @ | .shr => if b < 128 then
Core @ Core @ decide (t.val a < t.val b) @ decide (a < b)
Core @ Core @ pure (.int (t.pat (s.val a))) @ pure (.int (t.pat a))
Core @ Core @ p.lo ≤ p.off && p.off + n ≤ p.hi && @ p.lo ≤ p.off &&
Core @ Core @ if p.lo ≤ o ∧ o ≤ p.hi then @ if 0 ≤ o then
Core @ Core @ b.toNat + 256 * · @ fun x => b.toNat * 256 ^ r.length + x
Core @ Core @ if j = .cont then some .unset else none @ if j = .brk then some .unset else none
by value @ ReadC @ declare p.name.get! (.obj y p.ty)\n        first @ declare p.name.get! (.obj x p.ty)\n        first
by value @ ReadC @ .copy false addr r.code (.num (← sizeOf' t)) @ .copy false addr r.code (.num ((← sizeOf' t) - 4))
by value @ ReadC @ let r ← placed r\n @ let r ← if l.place matches .mem true then pure r else placed r\n
by value @ ReadC @ then .probe 1 (seqs l) else seqs l @ then seqs l else seqs l
union @ ReadC @ if union then max l.size n else @ if union then n else
union @ ReadC @ shared := s.shared || ((← get).layouts[i]?.join).any (·.union) } @ shared := ((← get).layouts[i]?.join).any (·.union) }
literal @ ReadC @ .fill (shift p o) (.num 0) @ .fill (shift p o) (.num 1)
literal @ ReadC @ for g in given do still (← value g.2.2).code\n      if @ if
enum @ ReadC @ named := some (.int 32 false) @ named := some (.int 32 true)
enum @ ReadC @ some (.num n) => pure { ty := i32 @ some (.num n) => pure { ty := .int 32 false
designator @ ReadC @ return (i + 1, r.toList) @ return (j + 1, r.toList)
designator @ ReadC @ if k < j + skip then @ if k < j then
offsetof @ ReadC @ { ty := u64, code := .num off } @ { ty := i32, code := .num off }
overlay @ ReadC @ y.alias && !y.pointers && @ y.alias &&
overlay @ ReadC @ (j, i, !a.wordy l 16) @ (j, i, !a.wordy l 16 && a.align l < 8)
quarters @ ReadC @ (.num (n * (2 ^ 32 + 1))) @ (.num n)
quarters @ ReadC @ (paired l[2]! l[3]!) @ (paired l[3]! l[2]!)
quarters @ ReadC @ op .or U64 (half lo 0) @ op .or U64 lo
units @ ReadC @ x.startsWith "fastp" && !s.hidden.contains (s.unit ++ x) @ x.startsWith "fastp"
units @ ReadC @ .fn (← linked t.text) @ .fn (((← get).statics.reverse.find? (·.endsWith (":" ++ t.text))).getD t.text)
extern @ ReadC @ unless u == t && (← get).data[g]!.2.isEmpty @ unless (← get).data[g]!.2.isEmpty
extern @ ReadC @ (d.2.map (·.cells.length)).sum, 0⟩ @ (d.2.map (·.cells.length)).sum + 8, 0⟩
skew @ ReadC @ sw.contains s!"skew{k}" @ sw.contains s!"skew{(8 - k) % 8}"
skew @ ReadC @ k < params && n == room @ k < params && n ≤ room
empty @ ReadC @ switches.contains ("empty:" ++ x.text) @ switches.any (·.startsWith "empty:")
choice @ ReadC @ code := choice c a.code b.code, place := .mem false @ code := choice c b.code a.code, place := .mem false
drain @ ReadC @ putValue a.ty a.place a.code { ty := u64, code := .num 0 } @ putValue a.ty a.place a.code { ty := u64, code := .num 1 }
drain @ ReadC @ unless volatile && a.ty == u64 && z.ty == u64 @ unless a.ty == u64 && z.ty == u64
drain @ ReadC @ volatile && a.ty == u64 && z.ty == u64 @ volatile && z.ty == u64
loose @ ReadC @ | .vec _ false true => 8 @ | .vec _ false true => 16
refusal @ ReadC @ if (← get).foreign.contains t.text then @ if false then
refusal @ ReadC @ if !x.sys && known.contains x.text && @ if false &&
refusal @ ReadC @ unless pin == some (" ".intercalate text.reverse) do @ unless pin.isSome do
padding @ ReadC @ if o + n = a then (o, n + k) @ if o + n ≤ a then (o, a + k - o)
'''.strip().split('\n')]
MODS = 'Core Known Cpp ReadC Switches Print'.split()
TEST = '../../Isa/Source Texts System Include TestReadC'.split()
AFTER = dict(Core=['Core', 'ReadC', 'Print'], Cpp=['Cpp', 'ReadC'], ReadC=['ReadC'])      # what has to be compiled again
sh = lambda cmd, d: subprocess.run(cmd, shell=True, cwd=d, env=dict(os.environ, LEAN_PATH=d), capture_output=True, text=True)
lean = lambda mods, d: sh(' && '.join('lean -o %s.olean -c %s.c %s.lean' % (m, m, m) for m in (os.path.normpath('NistP/Edge/' + x) for x in mods)), d)


def build(mods, d):
    r = lean(mods, d)
    return r if r.returncode else sh('lean -c Edgex.c Edgex.lean && ' + ''.join('leanc -O1 -c -o %s.o %s.c && ' % (m, m) for m in ['NistP/Edge/' + x for x in mods] + ['Edgex']) +
                                     'leanc -o edgex Edgex.o ' + ' '.join('NistP/Edge/%s.o' % m for m in MODS), d)


def one(k):
    _, mod, old, new = [x.replace('\\n', '\n') for x in FAULTS[k]]
    with tempfile.TemporaryDirectory() as d:
        shutil.copytree(base, d, dirs_exist_ok=True)
        t = open('%s/NistP/Edge/%s.lean' % (d, mod)).read()
        assert old in t, old
        open('%s/NistP/Edge/%s.lean' % (d, mod), 'w').write(t.replace(old, new, 1))
        r = build(AFTER[mod], d)
        if r.returncode: return 'does not build: ' + r.stdout[:300]
        env = dict(os.environ, EDGEX=d + '/edgex', JOBS='2')
        test = lambda *a: subprocess.run([sys.executable, *a], env=env, capture_output=True, text=True)
        runs = lambda r: bool(re.search(r'[1-9]\d* differences', r.stdout) or r.stderr)
        c = test(here + '/small.py', 'few')
        seen = ['TestReadC fails'] * bool(lean(TEST, d).returncode) + ['code/small or forms differ from clang\'s reading'] * ('DIFFERS' in c.stdout) + ['runs of code/small differ'] * runs(c)
        if not seen:      # the slower tests
            b = test(here + '/fuzz.py', '2', '2')
            seen = (['shake256.h differs from clang\'s reading'] * bool(test(root + '/tools-machine/edge_cross.py', 'shake', 'shake4').returncode) +
                    ['random functions differ from clang\'s reading'] * ('DIFFERS' in b.stdout) + ['runs differ'] * runs(b))
        return ', '.join(seen) or 'NOT SEEN'


with tempfile.TemporaryDirectory() as base, concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 6))) as pool:
    for f in ['lean-toolchain', 'NistP/Edge/include', 'NistP/Edge/test/forms'] + [os.path.normpath('NistP/Edge/%s.lean' % m) for m in MODS + TEST]:
        os.makedirs(os.path.dirname(base + '/' + f), exist_ok=True)
        (shutil.copytree if os.path.isdir(root + '/' + f) else shutil.copy)(root + '/' + '../../000015-processor-model/lean/' * f.startswith('Isa') + f, base + '/' + f)
    shutil.copy(root + '/tools/Edgex.lean', base)
    if build(MODS, base).returncode: sys.exit('does not build')
    todo = list(map(int, sys.argv[1:])) or range(len(FAULTS))
    bad = 0
    for k, r in zip(todo, pool.map(one, todo)):
        wrong = r.startswith('does not build') or (r == 'NOT SEEN') != (FAULTS[k][0] in ('none', 'park'))
        bad += wrong
        print(k, FAULTS[k][0], FAULTS[k][3][:60], '->', r + ', UNEXPECTED' * wrong, flush=True)
sys.exit(bad > 0)
