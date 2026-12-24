import Graupel.Proof.GLawGLStepNumMono

open Finset

namespace Mldsa.LawG.Lb.LNumP
open Mldsa.LawG.Lb.LStepP

lemma exp_le' (x : ℚ) {y : ℝ} (hxy : ((x : ℚ) : ℝ) = y) (hx : |x| ≤ 128) : Real.exp y ≤ expUB x :=
  hxy ▸ exp_le_expUB x hx

lemma ct_exp_le (x : ℚ) {a s b : ℝ} (hxy : ((x : ℚ) : ℝ) = a * (a - 1) * s / 2 + b)
    (hx : |x| ≤ 128) : Ct a s * Real.exp b ≤ expUB x := by
  unfold Ct; rw [← Real.exp_add]; exact exp_le' x hxy hx

lemma P2b_cast (t f1 f2 : ℚ) : ((P2b t f1 f2 : ℚ) : ℝ) = P2b (t : ℝ) f1 f2 := by
  unfold P2b; push_cast; rfl

def a1q (θ t qb : ℚ) : ℚ := ((θ + t) ^ 2 - θ ^ 2) * qb / 2 + (θ + t) ^ 2 * qb / 2
def a2q (θ t ρ2 qb : ℚ) : ℚ := t * (θ * (1 - ρ2) * qb) + max ((θ - t) ^ 2 - θ ^ 2) 0 * qb / 2 + (θ - t) ^ 2 * qb / 2

lemma P2u_le_q (θ t ρ2 qb : ℚ) (h1 : |a1q θ t qb| ≤ 128) (h2 : |a2q θ t ρ2 qb| ≤ 128) :
    P2u θ t ρ2 qb ≤ P2b (t : ℝ) (expUB (a1q θ t qb)) (expUB (a2q θ t ρ2 qb)) :=
  P2u_le (exp_le' _ (by unfold a1q; push_cast; ring) h1) (exp_le' _ (by unfold a2q; push_cast; ring) h2)

end Mldsa.LawG.Lb.LNumP
