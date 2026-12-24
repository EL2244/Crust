import MoulinHelped.Witness.Controls.RunFitUnsound
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem plain_eq (T : Table G3) (j : Party G3) :
    P0.points t3 j (heldT T j) false = P0.points t3 j (honestT T j) false := by
  unfold Plan.points
  simp [heldT, honestT, moved3, PartyState.curve]

theorem plain_curve (T : Table G3) :
    ∃ c : ℕ → Vals, ∀ j ∈ t3.dealtTo false, P0.points t3 j (heldT T j) false = curve 1 c (G3.point j) := by
  obtain ⟨c, hc⟩ := pointsP_curve P0 (o := honestT T) ok3 t3_ok rfl (fun i _ j _ => rfl)
    (fun b i _ j _ => congrFun (entry_keys i (ownT T i) (honestT T i) rfl b) j) false
  exact ⟨c, fun j hj => (plain_eq T j).trans (hc j hj)⟩
end MoulinHelped.Ablation.Game.Fit
