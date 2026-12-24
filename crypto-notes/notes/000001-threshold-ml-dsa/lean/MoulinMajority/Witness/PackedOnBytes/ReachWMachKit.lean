import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem tri_on (ρ : ℕ) : Tri.members ρ = if ρ = 0 then univ else ∅ := by
  ext j
  simp only [Setup.members, mem_filter, mem_univ, true_and]
  split_ifs with h
  · subst h; simp only [mem_univ, iff_true]; rfl
  · simp only [Finset.notMem_empty, iff_false]; exact fun e => h e.symm

theorem kit_ok' : kit.Ok := by
  refine ⟨tri_ok, fun j => ?_, fun j => rfl, fun y m => ?_⟩
  · show Tri.point j ≤ #(Tri.members 0)
    rw [tri_on, if_pos rfl]
    show j.val + 1 ≤ #(univ : Finset (Fin 5))
    have := j.2; simp only [Tri, five5] at this
    simp
    omega
  · show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    simp only [List.length_append, List.length_ofFn, List.length_replicate]
end MoulinMajority.ByteMove.PkWit.R5
