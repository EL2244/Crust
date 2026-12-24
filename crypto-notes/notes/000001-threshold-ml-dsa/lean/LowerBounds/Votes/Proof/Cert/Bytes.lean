import LowerBounds.Votes.Proof.Cert.Bound
import LowerBounds.Votes.Proof.Cert.Numbers
/-! The numbers. -/

namespace LowerBounds.Votes.Cert.Two
open Finset Real LowerBounds.Votes.Cert
open scoped BigOperators Classical

noncomputable section

theorem c735 : (734 * 8 : ℝ) < certBits 192 33 34 25000 := by
  have := bits_ge (lam := 192) (g := 33) (m := 34) (QV := 25000) (n := 19) (734 * 8 + 1)
    (192 - 0.02 - (734 * 8 + 1 + 3) / (33 + 1) - 19) (by norm_num) (by norm_num)
      (by push_cast; ring) (by norm_num) (by norm_num)
  linarith

theorem c1448 : (1447 * 8 : ℝ) < certBits 192 66 67 25000 := by
  have := bits_ge (lam := 192) (g := 66) (m := 67) (QV := 25000) (n := 19) (1447 * 8 + 1)
    (192 - 0.02 - (1447 * 8 + 1 + 3) / (66 + 1) - 19) (by norm_num) (by norm_num)
      (by push_cast; ring) (by norm_num) (by norm_num)
  linarith

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] [DecidableEq X] [DecidableEq O]

theorem cert_gt {m s QV QE : ℕ} {W : World Ω Party S X Pub m} (Sc : Scheme W O Y s QV QE) (lam g : ℕ)
    (hm : 1 ≤ m) (hlam : 10 ≤ lam) (hQ : m * QV * 2 ^ 10 ≤ 2 ^ lam) (hQE : QE * 2 ^ 10 ≤ 2 ^ lam)
    (hY : 2 ^ lam ≤ Fintype.card Y) (hS : Sound Sc lam g) (B : ℝ) (hB : B < certBits lam g m QV) : B < s :=
  lt_of_lt_of_le hB (cert_bound Sc lam g hm hlam hQ hQE hY hS)

end
end LowerBounds.Votes.Cert.Two
