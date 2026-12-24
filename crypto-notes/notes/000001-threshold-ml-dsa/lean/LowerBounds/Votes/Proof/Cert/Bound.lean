import LowerBounds.Votes.Proof.Cert.HopA
/-! The bound. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] [DecidableEq X] [DecidableEq O] {m : ℕ}
variable {W : World Ω Party S X Pub m} {s QV QE : ℕ}

theorem cert_bound (Sc : Scheme W O Y s QV QE) (lam g : ℕ) (hm : 1 ≤ m) (hlam : 10 ≤ lam)
    (hQ : m * QV * 2 ^ 10 ≤ 2 ^ lam) (hQE : QE * 2 ^ 10 ≤ 2 ^ lam) (hY : 2 ^ lam ≤ Fintype.card Y)
    (hS : Sound Sc lam g) :
    ((g : ℝ) + 1) * (lam - Real.logb 2 (8 * m) - Real.logb 2 (Real.exp 1 * QV / (g + 1)) - 0.02) - 3 ≤ s := by
  have : Nonempty Y := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by positivity) hY)
  have hP : (0:ℝ) < 2 ^ lam := by positivity
  have hθ : (0:ℝ) ≤ 8 * m / 2 ^ lam := by positivity
  have hQθ : (QV : ℝ) * (8 * m / 2 ^ lam) < 1 := by
    have hQR : (m : ℝ) * QV * 2 ^ 10 ≤ 2 ^ lam := by exact_mod_cast hQ
    rw [mul_div_assoc', div_lt_one hP]; nlinarith
  exact compose Sc lam g hm hQ (hopA Sc lam g hS hm hlam hQE hY) (hopB Sc hθ hQθ g) (hopC Sc _ g)

end
end LowerBounds.Votes.Cert
