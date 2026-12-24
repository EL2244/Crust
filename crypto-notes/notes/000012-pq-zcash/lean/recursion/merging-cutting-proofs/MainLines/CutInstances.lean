import MainLines.Statements
/-! A cut that removes a live slot of an accepted tree. -/
namespace TapeTheorems.CompiledLine.Toy
open Car Sys
variable {K Lk : Type} [Field K] [Fintype K] [Fintype Lk] [Nonempty Lk]
/-- The toy's accepted node over a leaf loses its slot. The cut tree has the same record and is accepted. -/
theorem cut_node (W : ℝ) (x : K) (l : Lk) : ∃ (L : List ((sys K Lk W).Ask × (sys K Lk W).Ans)) (o o' : (sys K Lk W).Occ) (r : _),
    Cut o o' ∧ Acc L o ∧ o.content () = some [r] ∧ o'.content () = none ∧ o'.rc = o.rc ∧ Acc L o' := by
  let a : Lk × K × K := (l, 0, 0)
  let H : (tree W x l none).Run := .inr ⟨a, .inr ⟨a, .inr ⟨a, .inr ⟨a, .inr ⟨a, ()⟩⟩⟩⟩⟩
  have acc := (tops_ok W x l none H _ (.head _)).1
  have c : Cut (S := sys K Lk W) (oN (rN x (rL x l a a) a a a) (rL x l a a))
      (.mk (rN x (rL x l a a) a a a) (fun _ => none) fun _ j => j.elim0) :=
    .mk (fun _ => .inr ⟨rfl, nofun⟩) fun _ _ j => j.elim0
  exact ⟨_, _, _, _, c, acc, rfl, rfl, MainStatementsModel.cut_keeps _ c |>.imp id (· acc)⟩
end TapeTheorems.CompiledLine.Toy
#print axioms TapeTheorems.CompiledLine.Toy.cut_node
