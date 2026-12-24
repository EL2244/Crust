import MoulinHelped.Adaptive.Proof.PatchPlan
/-! # First facts about the patch -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {D : Finset (Party G)} {j : Party G}

theorem corrupt_of (D : Finset (Party G)) : @Setup.corrupt (Bad.of D) G = D := by
  ext i
  simp only [Setup.corrupt, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨k, hk, e⟩ => Fin.ext e ▸ hk, fun h => ⟨i, h, rfl⟩⟩
theorem ok_of (hG : G.Fit) (hD : G.Bears D) : @Setup.Ok (Bad.of D) G :=
  ⟨hG.1, fun ρ => ⟨(hG.2 ρ).1, by rw [corrupt_of]; exact hD ρ, (hG.2 ρ).2.2⟩⟩
theorem bears_mono {E : Finset (Party G)} (hE : G.Bears E) (h : D ⊆ E) : G.Bears D :=
  fun ρ => (card_le_card (inter_subset_inter_left h)).trans (hE ρ)
variable {X : Scene G}
theorem Due.okD (h : Due D j X) : @Setup.Ok (Bad.of D) G := ok_of h.fit.1 (bears_mono h.fit.2.2.1 (subset_insert _ _))
theorem Due.okE (h : Due D j X) : @Setup.Ok (Bad.of (insert j D)) G := ok_of h.fit.1 h.fit.2.2.1
end MoulinHelped.Adaptive.Patch
