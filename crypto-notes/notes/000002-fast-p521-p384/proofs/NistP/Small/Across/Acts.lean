import NistP.Small.Across.Foreign
import NistP.Small.Across.Stand
import NistP.Small.Served.Obeys
/-! # What the stand-in does and what the foreign call does, in the same words (interface of the proofs) -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa NistP.Edge.Sym

/-- The words that run r is handed, in the order of `Call`. -/
def Handed.all (x : Handed) (r : Run) (control : W) : List W := words x.mem r.memIn ++ x.tables ++ x.in0 ++ x.in1 ++ control :: x.mem ++ x.out

/-- x fits run r. -/
structure Handed.Fits (x : Handed) (r : Run) (free : List ℕ) : Prop where
  prog : x.prog = r.prog
  sizes : x.tables.length = r.tables ∧ x.n0 = r.in0 ∧ x.n1 = r.in1 ∧ x.n = r.out ∧ x.in0.length = cellsOf r.in0 ∧ x.in1.length = cellsOf r.in1 ∧ x.out.length = cellsOf r.out
  pace : (x.mem.getD 119 0).toNat ∈ Paces.of r
  consts : ∀ e ∈ asked r free, (x.mem.getD e.1 0).toNat = e.2

/-- The memory after run r: results, kept cells, and else what is left. -/
def after (r : Run) (free : List ℕ) (old results left : List W) : List W := (List.range memoryWords).map fun k =>
  match r.memOut.idxOf? k with
  | some j => results.getD (1 + cellsOf r.out + j) 0
  | none => if k ∈ kept r free then old.getD k 0 else left.getD k 0
def wiped (old : List W) : List W := (List.range memoryWords).map fun k => if k < fieldAt then 0 else old.getD k 0

/-- From m to m' the memory at w becomes mem, the n bytes at o those of out, and all else stays. -/
def Becomes (m m' : Edge.Mem) (w o : Edge.Val) (n : ℕ) (mem out : List W) : Prop :=
  m'.size = m.size ∧ Frame m m' (fun k i => Inside w (8 * memoryWords) k i ∨ Inside o n k i) ∧ Has m' w (8 * memoryWords) mem ∧ Has m' o n out

/-- A call with these arguments goes from m to the value v and m', as one of the runs with results f and words left J. -/
def Does (runs : List (ℕ × Run)) (free : List ℕ) (f J : ℕ → List W → List W) (control : W) (pr w t a b o : Edge.Val) (m : Edge.Mem) (v : Edge.Val) (m' : Edge.Mem) : Prop :=
  ∃ x : Handed, x.In m pr w t a b o ∧
    (x.Fits { prog := [256], consts := (runs.headD default).2.consts, secret := true } free ∧ v = .int 0 ∧ Becomes m m' w o 0 (wiped x.mem) [] ∨
    ∃ e ∈ runs, x.Fits e.2 free ∧ v = .int ((f e.1 (x.all e.2 control)).headD 0).toNat ∧
      Becomes m m' w o x.n (after e.2 free x.mem (f e.1 (x.all e.2 control)) (J e.1 (x.all e.2 control))) (f e.1 (x.all e.2 control)).tail)

end NistP.Small.Across
