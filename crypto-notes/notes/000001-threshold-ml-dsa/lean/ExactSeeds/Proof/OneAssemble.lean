import ExactSeeds.Proof.OneWorth
import ExactSeeds.Proof.OneTuned
/-! # The bound for one message from its steps -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact (law fixedHash Plain cAt ctAt muOf law_pure law_sample)
open scoped BigOperators ENNReal

theorem wide_nonneg (B : ℕ) (A : Mat) : 0 ≤ wide B A :=
  Real.iSup_nonneg fun _ => le_max_of_le_left (statDist_nonneg _ _)
theorem one_le_theta (S : Setting) (h : S.σ.delta < 1) : 1 ≤ S.theta := by
  have := delta_nonneg S.σ
  rw [Setting.theta, le_div_iff₀ (by linarith)]
  linarith

theorem planOn_good {S : Setting} {t : Vec 6 Fq} {c : Tops → Chal} {eW : Tops → Vec 6 ℤ} {eY : Tops → Vec 5 ℤ} {x : Draw}
    (h : Good S t c eW eY x) (sig : Option Sig) :
    planOn S c eW eY x sig = ⟨tops x.2, c (tops x.2), none, none, lowPart x.2 (eW (tops x.2)), sig⟩ := by
  simp only [planOn, if_pos h.1, if_pos h.2.1]

/-- The inequality between the parts. -/
theorem parts_add {d k w e T x₁ x₂ x X rR rM g n Y V : ℝ≥0∞} (d1 : d ≤ 1) (k1 : 1 ≤ k) (r1 : rR ≤ rM + w)
    (r2 : d * rM ≤ g + n) (r3 : g ≤ x₂ + w) (r4 : n ≤ Y) (e2 : x₁ + x₂ = x) (r5 : x ≤ X) (r6 : X + Y ≤ k * (V + e))
    (terms : e + (w + w) ≤ T) : d * (x₁ + rR) ≤ k * (V + T) :=
  calc d * (x₁ + rR) ≤ 1 * x₁ + d * (rM + w) := by
        rw [mul_add]; exact add_le_add (mul_le_mul_left d1 _) (mul_le_mul_right r1 _)
    _ ≤ x₁ + ((x₂ + w + Y) + 1 * w) := by
        rw [one_mul, mul_add]
        exact add_le_add le_rfl (add_le_add (r2.trans (add_le_add r3 r4)) (mul_le_mul_left d1 _))
    _ = x + Y + (w + w) := by rw [← e2]; ring
    _ ≤ k * (V + e) + k * (w + w) := add_le_add ((add_le_add r5 le_rfl).trans r6) (le_mul_of_one_le_left' k1)
    _ ≤ _ := by rw [← mul_add, add_assoc]; exact mul_le_mul_right (add_le_add le_rfl terms) _

theorem forStrategies_of (hR : RestWide) (hG : GoodWide) (hA : Afresh) (hK : Keyless) (hS : StockPass) (hT : Tuned) :
    ForStrategies := by
  intro H S L a s σ G k1 k2 hδ G1
  rw [value_detached, value_signed]
  simp only [split_value, mean_add]
  set mu := muOf H a (image a.2 s) σ.msg
  set Φ := worth S (image a.2 s) σ G
  have Φ1 : ∀ p, Φ p ≤ 1 := worth_le_one G1
  let F : Tops → ℝ≥0∞ := fun w1 => ind (¬ σ.Honest w1) * Φ ⟨w1, cAt H mu w1, none, none, 0, none⟩
  have r1 := hR H S a.2 s mu σ G k2 G1
  have r2 := hA H S a.2 s mu σ G k2 G1
  have r3 := hG H S a.2 s mu F k2 fun w1 => mul_le_one' (ind_le_one _) (Φ1 _)
  have r4 := hK S (image a.2 s) (cAt H mu) (shiftW H s mu) (shiftY H s mu) Φ
    (fun w1 k => abs_scale_key _ k2 k) worth_blind
  have r5 := hS H S a.2 s mu Φ k1 k2
  have r6 := hT H S L a s σ.msg .blank Φ k1 k2 Φ1
  have e1 : (mean middleDraw fun x => ind (¬ (KeyGood H S a.2 s mu x ∧ σ.Honest (tops x.2))) *
      Φ (keyPlan H S s mu x none)) = (mean middleDraw fun x => ind (KeyGood H S a.2 s mu x) * F (tops x.2)) +
        mean middleDraw fun x => ind (¬ KeyGood H S a.2 s mu x) * Φ (keyPlan H S s mu x none) := by
    rw [← mean_add]
    refine mean_congr _ fun x _ => ?_
    by_cases g : KeyGood H S a.2 s mu x
    · by_cases h : σ.Honest (tops x.2)
      · simp [F, ind, g, h]
      · simp only [F, ind, g, h, keyPlan, planOn_good g, and_false, not_false_eq_true, not_true_eq_false, if_true, if_false,
          one_mul, zero_mul, add_zero]
        exact worth_lie h ..
    · simp [ind, g]
  have e2 : (mean (realDraw a.2) fun x => ind (KeyGood H S a.2 s mu x ∧ σ.Honest (tops x.2)) *
      Φ (keyPlan H S s mu x (some (sigOn H a.2 s mu x)))) +
      (mean (realDraw a.2) fun x => ind (KeyGood H S a.2 s mu x) * F (tops x.2)) =
        mean (realDraw a.2) fun x => ind (KeyGood H S a.2 s mu x) * Φ (keyPlan H S s mu x (some (sigOn H a.2 s mu x))) := by
    rw [← mean_add]
    refine mean_congr _ fun x _ => ?_
    by_cases g : KeyGood H S a.2 s mu x
    · by_cases h : σ.Honest (tops x.2)
      · simp [F, ind, g, h]
      · simp only [F, ind, g, h, keyPlan, planOn_good g, and_false, not_false_eq_true, if_true, if_false,
          one_mul, zero_mul, zero_add]
        exact worth_lie h ..
    · simp [ind, g]
  rw [e1] at r2
  have δ0 := delta_nonneg S.σ
  have w0 := wide_nonneg S.B a.2
  have f0 : 0 ≤ fine a.2 := Common.Regularity.Main.meanFine.1 a.2
  have d1 : ENNReal.ofReal (1 - S.σ.delta) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  have k1' : 1 ≤ ENNReal.ofReal (1 + S.σ.delta / 4) := ENNReal.one_le_ofReal.2 (by linarith)
  have terms : ENNReal.ofReal (fine a.2 / 2 + 1 / 2 ^ 299) + (.ofReal (wide S.B a.2) + .ofReal (wide S.B a.2)) ≤
      oneTerm S a.2 := by
    have c0 : (0 : ℝ) ≤ 1 / 2 ^ 299 := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
    rw [← ENNReal.ofReal_add w0 w0, ← ENNReal.ofReal_add (add_nonneg (div_nonneg f0 zero_le_two) c0) (add_nonneg w0 w0),
      oneTerm]
    generalize (1 / 2 ^ 299 : ℝ) = c
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [Setting.theta, ENNReal.ofReal_div_of_pos (by linarith), ENNReal.div_eq_inv_mul, mul_assoc,
    ← ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top]
  exact parts_add d1 k1' r1 r2 r3 r4 e2 r5 r6 terms

theorem oneMessage_of (hD : Draws) (hF : Forms) (h : ForStrategies) : OneMessage := by
  intro H S L a s α P g k1 k2 hδ hP g1
  rw [mul_add]
  refine hD S α _ _ _ _ _ _ _ _ 1 (fun _ => g1 _ _) (fun _ => g1 _ _) ENNReal.ofReal_ne_top (fun P nd hP => ?_) P hP
  have θ1 : 1 ≤ ENNReal.ofReal S.theta := ENNReal.one_le_ofReal.2 (one_le_theta S hδ)
  have easy (x : ℝ≥0∞) : x ≤ .ofReal S.theta * x + .ofReal S.theta * oneTerm S a.2 :=
    (le_mul_of_one_le_left' θ1).trans le_self_add
  rcases hF S α P nd hP with ⟨x, e⟩ | ⟨x, e⟩ | ⟨k, e⟩ | ⟨σ, E, e⟩
  · simp only [e, mean_pure]
    exact easy _
  · simp only [e, mean_map, mean_const]
    exact easy _
  · simp only [e, mean_bind, mean_map, mean_make]
    simp only [detached, real, signed, simulated, law_pure, law_sample, mean_pure]
    exact easy _
  · simp only [e, mean_map, ← mul_add]
    let G : Shown → Option Sig → ℝ≥0∞ := fun v o => g (E.out v (if E.takes v then o else none))
      (((if E.takes v then o else none).elim [] fun sig => [(σ.msg, some sig)]) ++ [(σ.msg, none)])
    have key {δ : Type} (release : δ → Option Sig) (x : Shown × δ) :
        g (E.last σ.msg release x).1 (E.last σ.msg release x).2.log = G x.1 (if x.1.Clear then release x.2 else none) := by
      by_cases c : E.takes x.1
      · simp only [G, Ending.last, if_pos c, if_pos (E.clear _ c)]
      · simp only [G, Ending.last, if_neg c]
    simp only [key]
    exact h H S L a s σ G k1 k2 hδ fun _ _ => g1 _ _
end ExactSeeds.Proof.One
