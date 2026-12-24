import MoulinCores.Proof.Tests.Blind
import MoulinCores.Proof.Tests.Consts

/-! # Many tests: hops 5 and 6 -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Classical Function Tests
open scoped ENNReal

namespace Tests
/-- A mean over marked outcomes is at most the chance of the mark plus the part with no mark. -/
theorem mean_marked {β : Type} (T : PMF (Prop × β)) {F : β → ℝ≥0∞} (hF : ∀ y, F y ≤ 1) :
    mean T (fun y => F y.2) ≤ T.toOuterMeasure {y | y.1} + ∑' y, T (False, y) * F y := by
  rw [← mean_ind]
  have e : mean T (fun y => ind (¬ y.1) * F y.2) = ∑' y, T (False, y) * F y := by
    rw [mean, ENNReal.tsum_prod', tsum_eq_single False fun b hb => ?_]
    · simp [ind]
    · have : b := by by_contra h; exact hb (eq_false h)
      simp [ind, this]
  rw [← e, ← mean_add]
  refine mean_mono _ fun y _ => ?_
  by_cases h : y.1
  · rw [ind_pos h]; exact (hF _).trans le_self_add
  · simp [ind, h]
theorem unmarked_le_one {β : Type} (T : PMF (Prop × β)) : ∑' y, T (False, y) ≤ 1 := by
  rw [← T.tsum_coe, ENNReal.tsum_prod']
  exact ENNReal.le_tsum (f := fun b => ∑' y, T (b, y)) False
end Tests

theorem stepTests (one : OneTest) (shifts : Shifts) : StepTests := by
  intro p N key α ok good a2 a1024
  have sc : Scale p.k := ok.scale
  have a0 : 0 < α := by linarith
  have β0 : 0 < 1 - α⁻¹ := by have := inv_lt_one_of_one_lt₀ (show 1 < α by linarith); linarith
  have β1 : 1 - α⁻¹ ≤ 1 := by have := inv_pos.2 a0; linarith
  have L0 := loss_nonneg sc a0.le
  set δ : ℝ≥0∞ := .ofReal (bits 167)
  set m : ℝ≥0∞ := .ofReal (Real.exp (loss p.k α))
  have m1 : 1 ≤ m := ENNReal.one_le_ofReal.2 (Real.one_le_exp L0)
  have hm : ENNReal.ofReal (Real.exp (α * loss p.k α)) ^ α⁻¹ = m := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; field_simp
  let Φ (n : ℕ) (y : ℝ≥0∞) := n * δ + m ^ n * y ^ (1 - α⁻¹)
  have jensen (n) (β : Type) (P : PMF β) (g : β → ℝ≥0∞) : mean P (fun b => Φ n (g b)) ≤ Φ n (mean P g) := by
    simp only [Φ, mean_add, mean_const, mean_mul]
    exact add_le_add_right (mul_le_mul_right (mean_rpow_le P g β0 β1) _) _
  refine bounded_of_mean (Φ := Φ N.tests) (fun y hy => ?_) (fun y hy => ?_) fun D => ?_
  · have yt : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hy
    have b := bits_pos 167
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, one_div, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg β0.le,
      ENNReal.ofReal_toReal yt, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  · have b := bits_pos 167
    positivity
  refine blindWith_bound (Φ := Φ) N.tests (fun _ => True) (fun _ _ _ _ _ => trivial) (fun n y hy => ?_) jensen
    (fun s a v _ h => h.2.2.2.2) (fun s a v n _ h f g f1 fg => ?_) trivial D
  · refine le_trans ?_ le_add_self
    calc y = y ^ (1 : ℝ) := (ENNReal.rpow_one y).symm
      _ ≤ y ^ (1 - α⁻¹) := ENNReal.rpow_le_rpow_of_exponent_ge hy β1
      _ ≤ _ := le_mul_of_one_le_left' (one_le_pow_of_one_le' m1 n)
  · obtain ⟨far, moment⟩ := one p.k key.2.1 (s.cover a) ((s.pools v.kit).getD 0) v.chal v.mask ((s.plan a).offset (s.moves a)) α sc
      h.2.1 (shifts _ _ good.2.1 good.2.2.2 h.2.1) a2 a1024
    simp only [lateTest, midTest, bind, mean_bind]
    set T := trueTest p.k key.2.1 (s.cover a) ((s.pools v.kit).getD 0) v.chal v.mask ((s.plan a).offset (s.moves a))
    set T' := coinTest p.k (s.cover a) ((s.pools v.kit).getD 0) v.chal v.mask ((s.plan a).offset (s.moves a))
    set G := fun y => mean (s.finish key.pub a v y) g
    refine (mean_marked T (F := fun y => mean (s.finish key.pub a v y) f) fun _ => mean_le_one _ f1).trans ?_
    have step (y) : T (False, y) * mean (s.finish key.pub a v y) f ≤ n * δ * T (False, y) + m ^ n * (T (False, y) * G y ^ (1 - α⁻¹)) :=
      (mul_le_mul_right ((mean_mono _ fun r _ => fg r).trans (jensen n _ _ g)) _).trans (by simp only [Φ, G]; ring_nf; rfl)
    have hold := weight_holder (show 1 < α by linarith) (fun y => T (False, y)) T' ENNReal.ofReal_ne_top moment G
    rw [hm] at hold
    calc _ ≤ δ + (n * δ * ∑' y, T (False, y) + m ^ n * ∑' y, T (False, y) * G y ^ (1 - α⁻¹)) := by
          refine add_le_add far ((ENNReal.tsum_le_tsum step).trans_eq ?_)
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ δ + (n * δ * 1 + m ^ n * (m * mean T' G ^ (1 - α⁻¹))) := by gcongr; exact unmarked_le_one T
      _ = _ := by simp only [Φ]; push_cast; ring

end MoulinCores
