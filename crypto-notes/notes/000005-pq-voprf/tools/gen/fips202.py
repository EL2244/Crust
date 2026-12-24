#!/usr/bin/env python3
"""Writes lean/Sylvanite/{Proof/Math/Fips202/Kernel,Witness/Fips202/Nist*}.lean from the files in vectors/fips202 (see its README)."""
import hashlib, pathlib, re
ROOT = pathlib.Path(__file__).resolve().parents[2]
SRC = ROOT / 'vectors/fips202'
SHOWN = ROOT / 'lean/Sylvanite/Witness/Fips202'
OUT = ROOT / 'lean/Sylvanite/Proof/Math/Fips202'
ME = 'Written by tools/gen/fips202.py'

def fast():
    rho = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
    v = lambda p: ' '.join(f'{p}{i}' for i in range(25))
    lst = lambda f: '[' + ', '.join(f(i) for i in range(25)) + ']'
    w = lambda p: ' '.join(f'{p}{i}' for i in range(5))
    x = lambda a, b: f'(Nat.xor {a} {b})'
    cs = ' '.join(x(x(x(x(f'a{i}', f'a{i+5}'), f'a{i+10}'), f'a{i+15}'), f'a{i+20}') for i in range(5))
    ds = ' '.join(x(f'c{(i+4)%5}', f'(rot c{(i+1)%5} 1 63)') for i in range(5))
    src = [(k % 5 + 3 * (k // 5)) % 5 + 5 * (k % 5) for k in range(25)]
    bs = '\n    '.join(f'(rot {x(f"a{s}", f"d{s%5}")} {rho[s]} {64 - rho[s]})' for s in src)
    es = [x(f'b{k}', f'(Nat.land (Nat.sub 18446744073709551615 b{(k+1)%5+k//5*5}) b{(k+2)%5+k//5*5})') for k in range(25)]
    es = '\n    '.join([x(es[0], 'rc')] + es[1:])
    fs = ' '.join(f'force e{i} fun e{i} =>' for i in range(25))
    stages = f'''def forceAll {{α : Type}} (k : K α) ({v('e')} : Nat) : α :=
  {fs} k {v('e')}

def chi {{α : Type}} (k : K α) (rc {v('b')} : Nat) : α :=
  forceAll k {es}

def rhoPi {{α : Type}} (k : K α) (rc {v('a')} {w('d')} : Nat) : α :=
  chi k rc {bs}

def theta {{α : Type}} (k : K α) (rc {v('a')} {w('c')} : Nat) : α :=
  rhoPi k rc {v('a')} {ds}

def round {{α : Type}} (k : K α) (rc {v('a')} : Nat) : α :=
  theta k rc {v('a')} {cs}
'''
    get = lambda r: ' '.join(f'({r}.getD {i} 0).toNat' for i in range(25))
    return f'''import Sylvanite.Spec.Lemmas.Math.Fips202.IncrementalMore
/-! Keccak-f on numbers, which the kernel evaluates quickly. {ME}. -/
namespace Sylvanite.Fips202.Kernel

/-- `k n`, after the kernel has evaluated `n`. -/
def force {{α : Type}} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k m.succ) n

theorem force_eq {{α : Type}} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl

def rot (a k j : Nat) : Nat := Nat.lor (Nat.mod (Nat.shiftLeft a k) 18446744073709551616) (Nat.shiftRight a j)

theorem toNat_rot (a : BitVec 64) (k : Nat) (h : k < 64) :
    (a.rotateLeft k).toNat = rot a.toNat k (64 - k) := by
  rw [BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt h]; rfl

abbrev K (α : Type) := {' → '.join(['Nat'] * 25)} → α

{stages}
def rounds {{α : Type}} (k : K α) : List Nat → K α
  | [] => k
  | rc :: r => round (rounds k r) rc

/-- `k` on the lanes of a state. -/
def app {{α : Type}} (k : K α) (s : List (BitVec 64)) : α := k {get('s')}

theorem round_eq {{α : Type}} (k : K α) (rc : BitVec 64) (s : List (BitVec 64)) :
    app (round k rc.toNat) s = app k (Fips202.round s rc) := by
  simp only [app, round, theta, rhoPi, chi, forceAll, force_eq, Nat.xor_eq, Nat.land_eq, Nat.sub_eq,
    Fips202.round, iota, Fips202.chi, pi, rho, Fips202.theta, lane, ofLanes, rhoOffsets,
    List.range, List.range.loop, List.map, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_not,
    Nat.reduceLT, toNat_rot, Nat.reducePow, Nat.reduceSub, BitVec.ofNat_eq_ofNat]

theorem rounds_eq {{α : Type}} (k : K α) (r s : List (BitVec 64)) :
    app (rounds k (r.map BitVec.toNat)) s = app k (r.foldl Fips202.round s) := by
  induction r generalizing s with
  | nil => rfl
  | cons c r ih => rw [List.map_cons, rounds, round_eq, ih, List.foldl_cons]

def done : K (List (BitVec 64)) := fun {v('a')} => {lst(lambda i: f'.ofNat 64 a{i}')}

def keccak (s : List (BitVec 64)) : List (BitVec 64) :=
  app (rounds done (roundConstants.map BitVec.toNat)) s

theorem keccak_eq : keccakF = keccak := by
  funext s
  have h : (keccakF s).length = 25 := by
    rw [keccakF, show roundConstants = roundConstants.dropLast ++ [0x8000000080008008#64] from rfl,
      List.foldl_append]
    rfl
  rw [keccak, rounds_eq, ← keccakF]
  generalize keccakF s = t at h
  match t, h with
  | {lst(lambda i: f'a{i}')}, _ =>
    simp only [app, done, List.getD_cons_zero, List.getD_cons_succ, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Sylvanite.Fips202.Kernel
'''

def head(doc, files):
    src = ''.join(f'\n{f}: SHA-256 {hashlib.sha256((SRC / f).read_bytes()).hexdigest()}' for f in files)
    return f'import Sylvanite.Proof.Math.Fips202.Check\n/-! {doc} {ME}.{src} -/\nset_option Elab.async false\nnamespace Sylvanite.Fips202.Nist\n\n'

def rsp(name):
    vs, cur = [], {}
    for line in (SRC / name).read_text().splitlines():
        m = re.match(r'(Len|Msg|Output) = ([0-9a-fA-F]+)', line)
        if m:
            cur[m[1]] = m[2].lower()
            if m[1] == 'Output':
                vs.append((int(cur.get('Len', 4 * len(cur['Msg']))), cur['Msg'], m[2].lower())); cur = {}
    return vs

def cost_of(v):
    return v[0] // 1088 + (len(v[2]) // 2 + 135) // 136

def row(v):
    m, n = v[1][:v[0] // 4], v[0] // 1088
    full = ',\n    '.join('0x' + m[272 * i:272 * i + 272] for i in range(n))
    return f'  ⟨[{full}], {len(m) // 2 - 136 * n}, 0x{m[272 * n:] or "0"}, {len(v[2]) // 2}, 0x{v[2]}⟩'

def cavp(kind, budget):
    name = f'SHAKE256{kind}.rsp'
    vs, parts, cur, cost = rsp(name), [], [], 0
    for v in vs:
        if cost_of(v) > 40:  # the kernel's memory grows with each call of Keccak-f
            break
        c = cost_of(v)
        if cur and cost + c > budget:
            parts.append(cur); cur, cost = [], 0
        cur.append(v); cost += c
    parts.append(cur)
    at = 0
    for i, p in enumerate(parts, 1):
        s = head(f'CAVP SHAKE256 {kind}, vectors {at + 1} to {at + len(p)} of {len(vs)}.', [name])
        j = 0
        while j < len(p):
            k, c = j, 0
            while k < len(p) and (k == j or c + cost_of(p[k]) <= 25):
                c += cost_of(p[k]); k += 1
            rows = ',\n'.join(row(v) for v in p[j:k])
            n = f'{kind[0].lower()}{kind[1:]}{at + j + 1}'
            s += f'theorem {n} : ∀ v ∈ [\n{rows}], Vec.Holds v := holds_of (by decide +kernel)\n\n'
            j = k
        at += len(p)
        (SHOWN / f'Nist{kind}{i}.lean').write_text(s + 'end Sylvanite.Fips202.Nist\n')

if __name__ == '__main__':
    (OUT / 'Kernel.lean').write_text(fast())
    for kind in ('ShortMsg', 'LongMsg', 'VariableOut'):
        cavp(kind, 300)
