import Ml87.Glaze.Groups.Statement.Key
/-! # What a party holds -/
noncomputable section
namespace Glaze.Game.Joined
open Common Finset Classical
variable {ρ : Row} (d : Deal ρ) (i : Party ρ)

theorem Deal.heldBy_heldBy : (d.heldBy i).heldBy i = d.heldBy i := by
  simp only [Deal.heldBy, Deal.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> funext x <;> split_ifs <;> rfl
theorem Deal.share_heldBy (S : Finset (Party ρ)) : (d.heldBy i).share S i = d.share S i := by simp only [Deal.share, Deal.heldBy, if_true]
theorem Dealer.rest_heldBy (Δ : Dealer ρ) (S : Finset (Party ρ)) : Δ.rest (d.heldBy i) S i = Δ.rest d S i := by simp only [Dealer.rest, Deal.heldBy_heldBy]
/-- A party of `U` holds known values alone. -/
theorem seen_heldBy {U : PieceSet ρ} {i : Party ρ} (h : i ∈ U.1) : (seen U d).heldBy i = d.heldBy i := by
  simp only [Deal.heldBy, seen, Deal.mk.injEq]
  refine ⟨funext fun x => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;> split_ifs with a b
  any_goals rfl
  · exact absurd h (disjoint_left.1 b (mem_filter.1 a).1)
  · exact absurd (a ▸ h) b
  · rw [prod_eq_zero (a ▸ h : j ∈ U.1) (by rw [sub_self, zero_mul]), zero_smul, sub_zero]

end Glaze.Game.Joined
