import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
import NistP.Kernel.Ours
import NistP.Kernel.Loops
import NistP.Word.Covers
/-! # `covers` in the form of a loop -/
namespace NistP.Kernel.Covers
open Isa.Kernel
open Isa

structure NeedSt where
  l : List Stmt
  i : Nat
  e : Word.SEnv
  b : Sym.Bld
  n : List (Word.Need Sym.SV)

def needStep (call : Word.CallN) : NeedSt → Option NeedSt
  | ⟨[], _, _, _, _⟩ => none
  | ⟨s :: r, i, e, b, n⟩ => let t := Word.needStmt call s i e b n; some ⟨r, i + s.width, t.1, t.2.1, t.2.2⟩

theorem iter_need {call} : ∀ {l i e b n} {s : NeedSt}, iter (needStep call) l.length ⟨l, i, e, b, n⟩ = some s → Word.needBody call l i e b n = (s.e, s.b, s.n)
  | [], _, _, _, _, _, h => by cases h; rfl
  | _ :: _, _, _, _, _, _, h => by simp only [Word.needBody]; exact iter_need h

@[kernel_rule] theorem needBody_rule {call l i e b n s r} (h : iter (needStep call) l.length ⟨l, i, e, b, n⟩ = some s) (k : (s.e, s.b, s.n) = r) :
    Word.needBody call l i e b n = r := (iter_need h).trans k

structure AtomSt where
  l : List (Word.Need Sym.SV)
  b : Sym.Bld
  acc : List (Word.Need Atom)

def atomStep (lax : Bool) : AtomSt → Option AtomSt
  | ⟨[], _, _⟩ => none
  | ⟨x :: r, b, acc⟩ => match Sym.toAtoms x.2 b with
    | some (l, b) => some ⟨r, b, (x.1, l) :: acc⟩
    | none => bif lax then some ⟨r, b, acc⟩ else none

theorem iter_atoms {lax} : ∀ {l b acc} {s : AtomSt}, iter (atomStep lax) l.length ⟨l, b, acc⟩ = some s → Word.needAtoms lax l b acc = some (s.acc, s.b)
  | [], _, _, _, h => by cases h; rfl
  | x :: r, b, acc, _, h => by
    simp only [Word.needAtoms]
    simp only [List.length_cons, iter, atomStep] at h
    split <;> rename_i e <;> simp only [e] at h
    · exact iter_atoms h
    · cases lax; exacts [(nomatch h), iter_atoms h]

@[kernel_rule] theorem needAtoms_rule {lax l b acc s r} (h : iter (atomStep lax) l.length ⟨l, b, acc⟩ = some s) (k : some (s.acc, s.b) = r) :
    Word.needAtoms lax l b acc = r := (iter_atoms h).trans k

end NistP.Kernel.Covers
