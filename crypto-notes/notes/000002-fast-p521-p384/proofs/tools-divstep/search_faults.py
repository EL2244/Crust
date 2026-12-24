#!/usr/bin/env python3
"""Seeds faults in the two backward searches; each has to break a proof (often only because the proof script no longer
fits the text; search_controls.lean tests behaviour).  Exit code 1 unless all faults are refused and the unchanged
files are accepted.  In proofs/, after a build:

    lake env python3 tools-divstep/search_faults.py [JOBS]
"""
import concurrent.futures, os, shutil, subprocess, sys, tempfile
SWEEP, TREE = ['Sweep', 'SweepSound'], ['Tree', 'TreeWordSound', 'TreeKnownSound', 'TreeSound', 'CountTree']
FAULTS = [(SWEEP, *x) for x in [
    ["drop the exchange","(Code.mk fun F G => pick% (odd% $A $B)","(Code.mk fun F G => pick% true"],
    ["mask one bit lower","(E * (2 ^ 72 - 2 ^ 67))","(E * (2 ^ 72 - 2 ^ 66))"],
    ["no slack for dropped bits","(ρ + max Z z * (2 ^ s - 1))","ρ"],
    ["wrong counter after exchange","forceZ (-y - bit off)","forceZ (-y)"],
    ["wrong sign of the addition","(three% F F) swapAdd) keepAdd)","(three% F (Nat.sub O₂ F)) swapAdd) keepAdd)"],
    ["halving without its offset","⟨fun F G => (next y₁).run F (Nat.sub (Nat.add G G) O)⟩","⟨fun F G => (next y₁).run F (Nat.add G G)⟩"],
    ["exchange only above zero","optional (decide (0 ≤ y₂))","optional (decide (0 < y₂))"],
    ["survivors accepted","⟨fun _ _ => false⟩","⟨fun _ _ => true⟩"],
    ["part by signed g","(Nat.add (Nat.sub G O) (Nat.sub O G))","G"],
    ["bound of the next step","force (C.T * (C.B ^ j * num) / (C.A ^ j * den))","force (C.T * (C.B ^ (j + 1) * num) / (C.A ^ (j + 1) * den))"],
    ["ends without negative g","[⟨(i : Int) - C.D, f, g⟩, ⟨(i : Int) - C.D, f, -g⟩]","[⟨(i : Int) - C.D, f, g⟩]"],
    ["boxes rounded up","(w.a.natAbs * C.T / w.c : Nat)","(w.a.natAbs * C.T / w.c + 1 : Nat)"],
    ["unchanged", "", ""]]] + [(TREE, *x) for x in [
    ["pairs without the change of unit", "* t ≤ 2 * c", "≤ 2 * c"],
    ["parallel normals as a pair", "0 < c && (cross a b r s", "(cross a b r s"],
    ["exchange not checked at counter 0", "(y₂ < 0 || implied", "(y₂ ≤ 0 || implied"],
    ["addition not checked", "(0 ≤ y₁ || implied", "(true || implied"],
    ["box of an addition as of a halving", "if y₁ < 0 then live B.1 ((B.1 + B.2) / 2)", "if y₁ < 0 then live B.1 (B.2 / 2)"],
    ["new bound rounded down", "(K.rho + t - 1) / t", "K.rho / t"],
    ["start checked at one end", " && (a * S.d + b * S.hi).natAbs * S.M ≤ rho * S.d", ""],
    ["no room for dropped bits", "0 * (E * (S - 1))) / S", "0 * 0) / S"],
    ["room that does not grow", "(e.level D S (2 * E) :: a, b)", "(e.level D S E :: a, b)"],
    ["blocks too long for a word", "min T.k 27 + 1", "min T.k 40 + 1"],
    ["bounds beyond a word", "if c₁ < 2 ^ 62 then ab₁ else #[]", "ab₁"],
    ["exchange lost at counter 0", "if Y + lv.off ≤ R && pass", "if Y + lv.off < R && pass"],
    ["large counters lose two predecessors", "      if Y ≤ R then\n", "      if Y + Y ≤ 0 then\n"],
    ["carry dropped", "(mul p q r s l (a >>> 32) (b >>> 32))", "(mul p q r s l 0 (b >>> 32))"],
    ["last chunk lost", "let w := o.size / n + 1", "let w := o.size / n"],
    ["ends of one sign", ", ⟨i, .top (.ofInt f) (.ofInt (-(g + 1)))⟩]", "]"],
    ["inputs of one sign", " || S.has (-s.f) (-s.g)", ""],
    ["long numbers on words", "if short a && short b && short c && short d then", "if short a && short b then"],
    ["standard inputs cut", "⟨0, 2 ^ b, 0, 65537, 65536⟩", "⟨0, 2 ^ b, 0, 65536, 65536⟩"],
    ["ends of any size", "B.1 * B.2 ≤ 2 ^ 20", "B.1 * B.2 ≤ 2 ^ 70"],
    ["a part lost", "s.n.g.natAbs % N = i", "s.n.g.natAbs % (N + 1) = i"],
    ["box from one normal", "(cross a b r s + cross p q a b) * rho / cross", "cross a b r s * rho / cross"],
    ["cut one limb short", "| j + 1, cons _ _ l => cutG r c j l", "| j + 1, cons _ _ l => cutG r c (j - 1) l"],
    ["matrix not rounded", "let q := (P + 2147483648) >>> 32", "let q := P >>> 32"],
    ["addition lost at counter 0", "if Y < R + lv.inc && pass", "if Y < R && pass"],
    ["unchanged", "", ""]]]
build = os.path.abspath('.lake/build/lib/lean')

def run(fault):
    mods, name, old, new = fault
    with tempfile.TemporaryDirectory(dir='.lake') as d:
        for m in ('Inversion', 'Spec'):
            shutil.copytree(build + '/NistP/' + m, d + '/NistP/' + m, copy_function=os.link)
        env = dict(os.environ, LEAN_PATH=d + ':' + os.environ['LEAN_PATH'].replace(build, d))
        for i, m in enumerate(mods):
            text = open('NistP/Inversion/%s.lean' % m).read()
            assert i or old in text, name
            open(d + '/M.lean', 'w').write(text if i else text.replace(old, new) if old else text)
            out = '%s/NistP/Inversion/%s.olean' % (d, m)
            os.unlink(out)
            r = subprocess.run(['lean', '-j2', '-o', out, d + '/M.lean'], env=env, capture_output=True, text=True)
            if r.returncode:
                line = [l for l in r.stdout.splitlines() if 'error' in l][:1]
                return '%s: %s in %s %s' % (name, 'refused' if i else 'DOES NOT COMPILE', m, line[0].split(':')[1] if line else 'NO MESSAGE')
    return name + ': accepted'

with concurrent.futures.ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as pool:
    bad = 0
    for line in pool.map(run, FAULTS):
        print(line, flush=True)
        bad += not (line == 'unchanged: accepted' if line.startswith('unchanged') else ': refused in' in line and 'NO MESSAGE' not in line)
sys.exit(bad > 0)
