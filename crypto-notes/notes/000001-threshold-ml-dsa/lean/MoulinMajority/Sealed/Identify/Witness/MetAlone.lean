import MoulinMajority.Sealed.Identify.Forms
import MoulinMajority.Sealed.Identify.Witness.Met
/-! # The premises of the claims on one program are met -/
namespace MoulinMajority.Sealed.Identify.One
open Common
set_option exponentiation.threshold 1100 in
theorem metAlone : MetAlone := by
  obtain ⟨D, dec, M₀, S₀, o, h⟩ := met_free (2 ^ 29 + coordMoves four 64) (by decide)
  refine ⟨four, D, dec, M₀, S₀, o, four_ok, ?_, h⟩
  have root {x : ℝ} (y : ℝ) (p : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨p, h⟩
  refine le_trans (add_le_add (root (1.1 / 2 ^ 73) (by positivity) ?_) (add_le_add (add_le_add (root (1 / 2 ^ 100) (by positivity) ?_) (le_of_eq (b := 0) ?_))
    (add_le_add (root (1 / 2 ^ 100) (by positivity) ?_) (le_of_eq (b := 0) ?_)))) (by norm_num) <;>
  simp only [blameError, checkError, sought, veiled, addedTerm, rootTerm, widened, own, secrets, coordCalls, coordMoves, turns, Gains.under, Gains.counted, id,
    show four.n = 4 from rfl, show four.maxRuns = 2 ^ 40 from rfl, show four.maxKeys = 1 from rfl] <;> norm_num
end MoulinMajority.Sealed.Identify.One
