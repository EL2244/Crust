import Honest.BSigns
import Coordinator.Terms
/-! The tests of Assemble follow from bounds on the true values. -/
namespace Threshold.Moulin.Out
open E2E Fields MM Sig.Assemble
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- **The conditions of honest_signs give the tests**, for t = Ā x, z = y_1 + c s_1 + δ with y_1 = u + v, and y_2 = w − A y_1: z is short,
at most 55 hints are set, and c t_0 − y_2 − c s_2 has entries of size at most 261,120. -/
theorem four {A : Mat} {k : Key} {x : Nat → Int} {w u v : Nat → Fq} {y : Y} {κ : Nat} {c : Sig.NP Int} (hk : k.t = tOf A x) :
    let z := fun n => u n + (toq c * polysQ x (n / 256)).coeff (n % 256) + v n + ((offs y n : Int) : Fq)
    let zz := zOf (polyQ z 0) (fun _ => 0) κ
    ShortZ zz → Sig.Encode.weight (hOf A (Hon.high1 k) (toq c) zz (w1Of A (wShift A w y) κ)) ≤ 55 →
    (∀ i, i < 6 → ∀ j, j < 256 → (Sig.cmod (coef (toq c * Hon.low0 k i -
      (polyQ w 0 i - matVec A (polyQ (fun n => u n + v n) 0) i + toq c * polysQ x (5 + i))) j) 8380417).natAbs ≤ 261120) →
    Terms.Tests A k (wShift A w y) κ c z := by
  intro z zz
  refine Hon.tests_of fun i hi => ?_
  have ez : ∀ l, polyQ z 0 l = polyQ (fun n => u n + v n) 0 l + toq c * polysQ x l + polysQ (offs y) l := fun l => Sig.NP.ext_coeff fun j hj => by
    rw [PB.Alg.cf_add, PB.Alg.cf_add, polyQ, polyQ, polysQ.eq_def (offs y), ofInts, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj,
      Sig.NP.coeff_ofCoeffs _ hj, Nat.zero_add]
    simp only [z, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]
    grind
  have et : polyQ (k.t.getD · 0) 0 i = abar A (polysQ x) i := Sig.NP.ext_coeff fun j hj => by
    rw [polyQ, Sig.NP.coeff_ofCoeffs _ hj, hk, tOf, PB.Alg.tab_getD, if_pos (by omega), show (0 + 256 * i + j) / 256 = i by omega,
      show (0 + 256 * i + j) % 256 = j by omega]
  rw [et, abar]
  simp only [matVec, Sig.sumTo_succ, Sig.sumTo_zero, ez]
  grind
end Threshold.Moulin.Out
