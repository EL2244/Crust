import RimeCapped.Witness.Ledger
import RimeCapped.Witness.Small
import RimeCapped.Witness.Toy
/-! # The premises of the controls on the books can be met -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row

/-- The small row with larger counts meets Fit and the premises of Overdrawn. The small row with no ledger and one attempt in a session meets those
of Reached. -/
def Met : Prop := (let ρ : Row := { small 256 with Qa := 2 ^ 20, Q := 2 ^ 20 }; let n := 2 ^ 19
    Fit ρ smallChoice ∧ Nonempty (Places ρ.m) ∧ ρ.Ledgered ∧ 1 ≤ ρ.ns ∧ n * ρ.K ≤ ρ.Qa ∧ n ≤ ρ.Q ∧
      ∃ c ∈ Ball, Peak ρ.P c ∧ ∃ v : Vec 5 ℝ, ρ.pool1 * ρ.V1 * energy v < n * ρ.υ1 ^ 2 * energy (scale c v)) ∧
  let ρ : Row := { small 256 with K := 1, ns := 1, υ1 := 0, υ2 := 0 }
  Nonempty (Places ρ.m) ∧ Peak ρ.P 0 ∧ ρ.Ledgered ∧ 1 ≤ ρ.Q ∧ ρ.Q ≤ ρ.Qa
attribute [local irreducible] Ball in
set_option linter.constructorNameAsVariable false in
theorem met : Met := by
  have h := smallFits 256 (by norm_num) le_rfl
  have I : Nonempty (Places 256) := ⟨(places (ρ := toy 256) 0 0 0 ⟨0, one_pos⟩).get (toy_places ..)⟩
  obtain ⟨o, ho⟩ := exists_ball
  have g := energy_scale_unit ho
  exact ⟨⟨⟨h.sizes, h.variances, h.coarse, h.fine, h.shares, h.pieces, h.smoothing, h.orders, h.levels, h.passes, h.admits, h.check⟩, I,
    by norm_num [Ledgered, small], by norm_num [small], by norm_num [small], by norm_num [small], _, ho, peak_ball ho, unit, by
      rw [energy_unit]; generalize energy _ = E at g; norm_num [small]; linarith⟩,
    I, peak_of_sum (by simp), by norm_num [Ledgered, small], by norm_num [small], by norm_num [small]⟩
end RimeCapped.Wit
