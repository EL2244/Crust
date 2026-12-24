import LedgerRules.TowerEndToEnd
import TowerBytes.ReleaseTest
/-! The table of views: the 128 powers of Frobenius, then the other views of a program. -/
namespace Advice
open TowerProofs SlotProgramsModel

structure Views where
  VT : Array (Array Q)
  /-- the numbers of the views with a given set of nonzero images -/
  bySupport : Std.HashMap ℕ (List ℕ)

namespace Views
def support (M : Array Q) : ℕ := M.foldl (fun s x => 2 * s + if x = 0 then 0 else 1) 0
def add (T : Views) (M : Array Q) : Views := ⟨T.VT.push M, T.bySupport.alter (support M) fun l => some (T.VT.size :: l.getD [])⟩
def frobenius : Views := (List.range 128).foldl (fun T j => T.add (if j = 0 then ReferenceVerifier.mat fun i => Q.of (2 ^ i) else T.VT.back!.map fun x => x * x)) ⟨#[], {}⟩

/-- (v, c) with M = c times view v; v = 4096 if the table has no such view -/
def find (T : Views) (M : Array Q) : ℕ × Q := match M.findIdx? (· ≠ 0) with
  | none => (0, 0)
  | some i =>
    let fits := fun (v : ℕ) => let N := T.VT[v]!; let c := if N[i]! = 1 then M[i]! else M[i]! * N[i]!⁻¹
      if (List.range' i (128 - i)).all fun (j : ℕ) => M[j]! = 0 || M[j]! = c * N[j]! then some (v, c) else none
    ((T.bySupport.getD (support M) []).findSome? fits).getD (4096, 0)

/-- the table for the views of a program, and their new numbers -/
def ofProgram (view : Array (Array Q)) : Views × Array ℕ := view.foldl (init := (frobenius, #[])) fun (T, μ) M =>
  match (T.bySupport.getD (support M) []).find? (T.VT[·]! = M) with
  | some v => (T, μ.push v)
  | none => (T.add M, μ.push T.VT.size)
end Views
end Advice
