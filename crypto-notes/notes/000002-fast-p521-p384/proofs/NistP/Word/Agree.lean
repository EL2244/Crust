import NistP.Word.Norm
import NistP.Word.Table
/-!
# Two tables with the same functions

`agree s t π`: every function `j` of the table `t` that `π` maps to a function of the table `s` has the same normal
form as that one, where functions that `π` doesn't relate are inlined.  Proofs: `AgreeSound.lean`.
-/
namespace NistP.Word
open Isa Isa.Sym

def renCall (r : Nat → Nat) : Stmt → Stmt
  | .app f a k => .app (r f) a k
  | s => s

def _root_.Isa.Fn.renCalls (r : Nat → Nat) (f : Fn) : Fn := ⟨f.nIn, f.body.map (renCall r), f.outs⟩

/-- Numbers in the joint table: even for `s`, odd for what only `t` has. -/
def joint (π : List (Nat × Nat)) (j : Nat) : Nat :=
  match π.lookup j with
  | some i => 2 * i
  | none => 2 * j + 1

/-- `t` without the functions that `π` maps. -/
def without (π : List (Nat × Nat)) : Table → Nat → Table
  | [], _ => []
  | e :: r, j => (bif (π.lookup j).isSome then none else e) :: without π r (j + 1)

def addAll (key r : Nat → Nat) (p : Nat → Bool) : Table → Nat → Trie Fn → Trie Fn
  | [], _, m => m
  | none :: l, i, m => addAll key r p l (i + 1) m
  | some f :: l, i, m => addAll key r p l (i + 1) (bif p i then m.set (key i) (f.renCalls r) else m)

def jointTrie (s t : Table) (π : List (Nat × Nat)) : Trie Fn :=
  addAll (2 * ·) (2 * ·) (fun i => !π.any (·.2 == i)) s 0
    (addAll (2 * · + 1) (joint π) (fun _ => true) (without π t 0) 0 .nil)

def agreeAt (s t : Table) (π : List (Nat × Nat)) (m : Trie Fn) (j : Nat) : Bool :=
  match t[j]?, π.lookup j with
  | some (some g), some i =>
    match s[i]? with
    | some (some f) => sameFn m 8 (f.renCalls (2 * ·)) (g.renCalls (joint π))
    | _ => false
  | _, _ => true

def agree (s t : Table) (π : List (Nat × Nat)) : Bool :=
  wfTable 0 t && wfTable 0 (without π t 0) && allBelow (agreeAt s t π (jointTrie s t π)) t.length

def along₀ (F : Calls) (t : Table) (π : List (Nat × Nat)) : Calls :=
  ⟨(close ⟨fun j => F.fn ((π.lookup j).getD 0), fun _ _ => True⟩ 0 (without π t 0)).fn, fun _ _ => True⟩

/-- The meaning of the numbers of `t` that `F`, a meaning of `s`, gives. -/
def along (F : Calls) (t : Table) (π : List (Nat × Nat)) : Calls := close (along₀ F t π) 0 t

/-- A function of one input whose `k` results are 0. -/
def zerosFn (k : Nat) : Fn := ⟨1, [], List.replicate k (.c 0)⟩

end NistP.Word
