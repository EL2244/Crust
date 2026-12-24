import MoulinHelped.Witness.OnBytes.RunPlan
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem tri_on (ρ : ℕ) : Tri.members ρ = if ρ = 0 then univ else ∅ := by
  ext j
  have := j.2
  simp only [Setup.members, mem_filter, mem_univ, true_and]
  split_ifs with h
  · subst h; simp only [mem_univ, iff_true]; show j.val / 3 = 0; simp only [Tri, trio] at this; omega
  · simp only [Finset.notMem_empty, iff_false]; show ¬ j.val / 3 = ρ; simp only [Tri, trio] at this; omega

theorem tri_ok : Tri.Ok := by
  refine ⟨fun j => ⟨by show 1 ≤ j.val % 3 + 1; omega, by show j.val % 3 + 1 ≤ 128; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab
    show a.val % 3 + 1 < b.val % 3 + 1
    have ha := a.2; have hb := b.2
    simp only [Tri, trio] at ha hb
    have : a.val < b.val := hab
    omega
  · show #(Tri.members ρ ∩ ∅) ≤ _
    simp
  · rw [tri_on]
    split_ifs with h
    · right
      refine ⟨⟨show 1 ≤ 1 from le_rfl, show 1 < 3 by norm_num⟩, ?_, rfl⟩
      show max 3 (2 * 1 + 1) ≤ #(univ : Finset (Fin (3 * 1)))
      simp
    · left; rfl

theorem kit_ok' : kit.Ok := by
  refine ⟨tri_ok, fun j => ?_, fun j => rfl, fun y m => ?_⟩
  · rw [tri_on, if_pos (by show j.val / 3 = 0; have := j.2; simp only [Tri, trio] at this; omega)]
    show j.val % 3 + 1 ≤ #(univ : Finset (Fin (3 * 1)))
    simp
    omega
  · show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    simp only [List.length_append, List.length_ofFn, List.length_replicate]
end MoulinHelped.ByteMove.Run
