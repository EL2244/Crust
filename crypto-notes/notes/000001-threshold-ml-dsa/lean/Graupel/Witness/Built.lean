import Graupel.Flat.Statement.Reductions.Sums
import Graupel.Proof.UpMoreLaw
import Graupel.Turns.Whole.Proof.SmudgeTied
/-! # Requests to the ideal signers, built

The layers above an ideal signer test the widths of the summed noise before they form a request. Since the tests pass at each number of honest
signers from 1 to 128, the requests exist at the widths that the layers send. -/
noncomputable section
namespace Graupel.Witness.Built
open Common Graupel.Proof

/-- The widths on w and on a place of the lock for η honest signers. -/
abbrev dev (η : ℕ) : ℝ × ℝ := (NoiseDraw.deviation .wide * √η, NoiseDraw.deviation .narrow * √η)
abbrev rest (η : ℕ) : ℝ := restDeviation (NoiseDraw.deviation .place) η
/-- The width that Flat Graupel leaves on z is positive. -/
theorem left_pos {η : ℕ} (h : 0 < η) : 0 < √((NoiseDraw.deviation .two * √η) ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2) := by
  have one : 1 ≤ √(η : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast h)
  have low := (Round.dev_range .two).1.trans (le_mul_of_one_le_right (Up.Sums.dev_pos _).le one)
  refine Real.sqrt_pos.2 (sub_pos.2 (pow_lt_pow_left₀ (lt_of_lt_of_le ?_ low) (by positivity) two_ne_zero))
  norm_num [q, P4, P, NoiseDraw.least]
/-- **Requests exist at the widths of 1 to 128 honest signers**: to open w and to lock with a token in Graupel, and for the masked w and the last
sums in Flat Graupel. -/
theorem requests (η : ℕ) (one : 0 < η) (most : η ≤ 128) : (∃ x : Sign.Open, x.dev = dev η) ∧ (∃ x : Sign.Tokens.Shut, x.rest = rest η) ∧
    (∃ x : Flat.Signer.Fix, x.dev = dev η) ∧
    ∃ x : Flat.Signer.Close, x.rest = rest η ∧ x.width = √((NoiseDraw.deviation .two * √η) ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2) :=
  ⟨⟨⟨0, 0, 0, none, _, Up.Sums.summed_wide one, 0, 0, 0, 0⟩, rfl⟩,
    ⟨⟨0, 0, _, 0, Up.Sums.rest_pos one, Two.Up.Tokens.Held.rest_le most⟩, rfl⟩,
    ⟨⟨0, 0, _, Up.Sums.summed_wide one, 0⟩, rfl⟩,
    ⟨⟨0, 0, True, η, _, _, ⟨Up.Sums.rest_pos one, left_pos one⟩, 0, 0⟩, rfl, rfl⟩⟩
/-- **The same with no premise**, for one honest signer. -/
theorem requests_met : Nonempty Sign.Open ∧ Nonempty Sign.Tokens.Shut ∧ Nonempty Flat.Signer.Fix ∧ Nonempty Flat.Signer.Close :=
  let ⟨⟨a, _⟩, ⟨b, _⟩, ⟨c, _⟩, d, _⟩ := requests 1 one_pos (by decide)
  ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩
end Graupel.Witness.Built
