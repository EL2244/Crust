import Refine.Pingo.Proof.Score.Pins
import Refine.PingoHelped.Proof.Dealt.Own.Rows
/-! # The constants of the score are the model's roundings, on the rows for dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Far.Base.Pins
open Refine.Pingo Refine.Pingo.Pins
open Finset Real _root_.Pingo _root_.Pingo.Coin

theorem half_eq : ∀ r ∈ Base.rows, round (2 ^ 51 * (r.Bt : ℝ) ^ 2 * delta) =
    Glaze.rounded (r.Bt * r.Bt * 58966440806378323534486035691038621100) 83 := by
  have t : ∀ r ∈ Base.rows, let N := Glaze.rounded (r.Bt * r.Bt * 58966440806378323534486035691038621100) 83
      (N : ℚ) - 1 / 2 ≤ 2 ^ 51 * (r.Bt : ℚ) ^ 2 * lo ∧ 2 ^ 51 * (r.Bt : ℚ) ^ 2 * hi < N + 1 / 2 := by decide +kernel
  intro r hr
  refine round_of ?_ ?_ (t r hr) <;> push_cast <;> gcongr
  exacts [delta_mem.1, delta_mem.2]

end Refine.PingoHelped.Far.Base.Pins
