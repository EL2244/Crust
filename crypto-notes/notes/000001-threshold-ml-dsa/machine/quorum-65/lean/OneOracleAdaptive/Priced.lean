import OneOracleAdaptive.Stmt
import Adaptive.Work
/-! The bounds on forgeries against the work, for each form of the term. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q
open E2E (advMLWE)
open E2E.QM (advMLWEq)
open E2E.AK (advOpen)
variable {φ : Form} {ψ : FormQ} {x γ : Rat} {s q n k r g all : Nat} {z : Size}
theorem priced {B} (h : Bounded φ x B γ q n k r g) (e : all = q + 2 ^ 33 * (n + 1)) :
    all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k + r ≤ n → k * r ≤ 2 ^ 24 → (k * r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 232 →
    x ≤ 21 / 20 * (g * (153 / 100 * (advMLWE B.dist + φ.term all B.solve)) + advKem k r B.kem) + (g / 2 ^ 194 + all * (1 / 2 ^ 253 + g / 2 ^ 259)) := by
  subst e
  exact fun hq hn a b c d => ar_work h.1 (work (Nat.le_add_left ..) hq (by omega) (few_ciphertexts a b) c d) (tie_nn ..) (part_nn ..).1
    (Rat.add_nonneg (part_nn ..).1 (part_nn ..).2)
theorem pricedQ {B} (h : BoundedQ ψ x B γ s q n k r g) (e : all = q + 2 ^ 32 * (n + 1)) :
    all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k * r ≤ 2 ^ 24 → γ ≤ 1 / 2 ^ 235 → Large fun l => Large fun l' =>
    x ≤ 21 / 20 * (21 / 20 * g * (159 / 100 * (tabs B.l B.v l).E fun t => (tabs B.l B.v' l').E fun t' =>
      advMLWEq (B.dist t t') + ψ.term all B t t') + advKem k r B.kem) + (all : Rat) ^ 2 * (1 / 2 ^ 246 + g / 2 ^ 252) := by
  subst e
  exact fun hq hn a b => h.1.imp fun _ u l c d => (u l c d).imp fun _ y l' e f => ar_workQ (y l' e f) (workQ (Nat.le_refl _) hq hn a b)
theorem pricedA {B} (h : Bounds φ x 0 B z (2 ^ 127) γ) : z.all 0 ≤ 2 ^ 252 → z.n ≤ 2 ^ 59 → z.u ≤ z.n → z.k + z.r ≤ z.n → z.k * z.r ≤ 2 ^ 24 →
    (z.k * z.r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 253 → x ≤ 21 / 20 * (z.g * (153 / 100 * (advMLWE B.dist + φ.term (z.all 0) B.solve)) +
      advOpen mlkem z.k z.r B.kem) + (z.g / 2 ^ 194 + z.all 0 * (1 / 2 ^ 252 + z.g / 2 ^ 259)) :=
  fun hq hn u a b c d => ar_workA h.1.1 (workA u hq (Nat.le_refl _) hn (few_ciphertexts a b) c d) (tie_nn ..)
    (div_nonneg' (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))) (part_nn ..).2
end Threshold.Moulin.OneOracle
