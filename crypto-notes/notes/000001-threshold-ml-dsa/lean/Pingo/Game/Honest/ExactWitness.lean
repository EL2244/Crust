import Pingo.Game.Honest.Exact
import Pingo.Witness.Proper
import JointTest.Witness.Toy

/-! # Pingo, an honest run: the premises on deals can be met, and the key check is needed -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Common
open Pingo.Coin (Row rows)
open Pingo.Witness

/-- On each row the design with stock pieces and one string that is not void meets the premises of an honest run. -/
theorem deals_met {ρ : Row} (row : ρ ∈ rows) :
    let Γ := design ρ (few_signers row) still Unit ((given (allSets ρ.N ρ.f flat).deal (AllPass ρ)).map Prod.swap)
    (∀ w, ¬ Γ.tw.void w) ∧ Roomy Γ.row ∧ Γ.rules.signers = Γ.row.active ∧ ∀ J : Job Γ, J.off = 0 → J.Deals := by
  obtain ⟨_, _, _, _, -, fit, open', meet, -, some, -⟩ := premises_met row (C := ∅) (Nat.zero_le _)
  exact ⟨open', stockDeals ρ _ still _ row fit meet some⟩

/-- A part whose `κ` is the constant `B̃ + 1`. -/
def wide (ρ : Row) : Part := ⟨0, 0, Pi.single 0 (ρ.Bt + 1)⟩
/-- **Without the key check the draws are not honest**, in each family with a string that is not void. -/
theorem wide_fails (Γ : Family) (A : Mat) {w : Γ.tw.W} (hw : ¬ Γ.tw.void w) : ¬ Draws (Γ := Γ) A (wide Γ.row) := fun h => by
  have fit := JointTest.Witness.fit_challenge
  generalize Glaze.Witness.challenge = c at fit
  obtain ⟨a, ha⟩ := Γ.draws.fix.support_nonempty
  obtain ⟨y, hy⟩ := (Γ.draws.commit A (wide Γ.row) w a.1 a.2).support_nonempty
  obtain ⟨n, hn⟩ := (Γ.draws.score (wide Γ.row) c y.2).support_nonempty
  obtain ⟨ϱ, hϱ⟩ := (Γ.draws.radius n.2).support_nonempty
  have room : ∑ k, Relation.spin c (Relation.whole (wide Γ.row).kappa) k ^ 2 ≤ (Γ.row.Bt : ℤ) ^ 2 :=
    (h w c hw fit a ha y hy n hn ϱ hϱ 0).room
  have e : Relation.whole (wide Γ.row).kappa = Pi.single 0 (Γ.row.Bt + 1 : ℤ) := funext fun m => by
    have := m.2
    simp only [Relation.whole, wide, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | rfl | omega
  have s (k) : Relation.spin c (Pi.single 0 (Γ.row.Bt + 1 : ℤ)) k = c k * (Γ.row.Bt + 1) := by
    rw [Relation.spin, sum_eq_single 0 (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero]) (by simp)]; simp
  simp only [e, s, mul_pow, ← sum_mul, fit.1] at room
  nlinarith [Int.natCast_nonneg Γ.row.Bt]
end Pingo.Honest
