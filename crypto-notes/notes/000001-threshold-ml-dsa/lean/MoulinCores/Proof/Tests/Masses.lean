import MoulinCores.Proof.Plan
import MoulinCores.Proof.Tests.Consts

/-! # The masses of one test -/
noncomputable section
namespace MoulinCores.Tests
open Common Classical
open scoped ENNReal

theorem mean_ite {β : Type} (P : PMF β) (E : β → Prop) (a b : ℝ≥0∞) :
    mean P (fun x => if E x then a else b) = P.toOuterMeasure {x | E x} * a + P.toOuterMeasure {x | ¬ E x} * b := by
  rw [← mean_ind, ← mean_ind, ← mean_mul_const, ← mean_mul_const, ← mean_add]
  exact congrArg _ (funext fun x => by by_cases h : E x <;> simp [ind, h])
theorem tsum_mean {β γ : Type} (P : PMF β) (g : β → γ → ℝ≥0∞) : ∑' z, mean P (g · z) = mean P fun x => ∑' z, g x z := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm
theorem tsum_shift {β : Type} [AddGroup β] (P : PMF β) (ν : β) : ∑' z, P (z - ν) = 1 :=
  ((Equiv.subRight ν).tsum_eq P).trans P.tsum_coe

variable (k : ℕ) (s₁ : Vec 5 ℤ) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) (o : Vec 5 ℝ)
/-- The nonce that fits the reply. -/
def nonceAt (x : Vec 5 ℤ) : Nonce := ⟨r, x, (fun i => (cross x s₁ i : Short)) - ∑ U, r.known U - r.reply⟩
/-- The event of a pass, over the coin. -/
def PassAt (x : Vec 5 ℤ) (E : ℕ) : Prop := (Kit.mk known (D - statistic k s₁ (nonceAt s₁ r x) c - ∑ U, known U) E).Passes k D
/-- The far end. -/
def Far (ν x : Vec 5 ℤ) : Prop := logRatio k ν x < -farEnd k
def passChance (x : Vec 5 ℤ) : ℝ≥0∞ := (coin k).toOuterMeasure {E | PassAt k s₁ r known c D x E}

theorem mean_trueTest (φ : Prop × Option (Vec 5 ℤ) → ℝ≥0∞) : mean (trueTest k s₁ r known c D o) φ = mean table fun x =>
    passChance k s₁ r known c D x * mean (smoothed k o x) (fun z => φ (Far k (scale c s₁) x, some (z + scale c s₁))) +
      (coin k).toOuterMeasure {E | ¬ PassAt k s₁ r known c D x E} * φ (Far k (scale c s₁) x, none) := by
  simp only [trueTest, bind, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [passChance, ← mean_ite]
  refine congrArg _ (funext fun E => ?_)
  by_cases h : PassAt k s₁ r known c D x E
  · rw [if_pos h, if_pos (by exact h), PMF.monad_map_eq_map, mean_map]; rfl
  · rw [if_neg h, if_neg (by exact h)]; exact mean_pure ..

theorem trueTest_far : (trueTest k s₁ r known c D o).toOuterMeasure {y | y.1} = table.toOuterMeasure {x | Far k (scale c s₁) x} := by
  rw [← mean_ind, ← mean_ind, mean_trueTest]
  refine congrArg _ (funext fun x => ?_)
  dsimp only
  rw [mean_const, ← add_mul, passChance, ← mean_ind, ← mean_ind, mean_ind_add_not, one_mul]
theorem trueTest_some (z : Vec 5 ℤ) : trueTest k s₁ r known c D o (False, some z) = mean table fun x =>
    passChance k s₁ r known c D x * ind (¬ Far k (scale c s₁) x) * smoothed k o x (z - scale c s₁) := by
  rw [← mean_ind_eq, mean_trueTest]
  refine congrArg _ (funext fun x => ?_)
  rw [ind_neg (p := (_, none) = _) (by simp), mul_zero, add_zero, mul_assoc, ← mean_ind_eq, ← mean_mul _ (ind _)]
  refine congrArg _ (congrArg _ (funext fun y => ?_))
  rw [← ind_and]
  exact ind_congr (by simp [eq_sub_iff_add_eq])
/-- The far end, a refusal and the passes have the total mass 1. -/
theorem trueTest_total (T : PMF (Prop × Option (Vec 5 ℤ))) :
    T.toOuterMeasure {y | y.1} + T (False, none) + ∑' z, T (False, some z) = 1 := by
  rw [add_assoc, ← tsum_option fun y => T (False, y), ← mean_ind_add_not T fun y => y.1, mean_ind]
  congr 1
  rw [mean, ENNReal.tsum_prod', tsum_eq_single False fun b hb => ?_]
  · simp [ind]
  · have : b := by by_contra h; exact hb (eq_false h)
    simp [ind, this]

theorem mean_coinTest (φ : Option (Vec 5 ℤ) → ℝ≥0∞) {p : ℝ≥0∞} (hp : p = .ofReal (passRate k r known c D)) (p1 : p ≤ 1) :
    mean (coinTest k r known c D o) φ = p * mean table (fun x => mean (smoothed k o x) fun z => φ (some z)) + (1 - p) * φ none := by
  simp only [coinTest, bind, mean_bind, mean_biased, ← hp, min_eq_left p1, if_true, PMF.monad_map_eq_map, mean_map,
    Bool.false_eq_true, if_false]
  exact congrArg (_ + _ * ·) (mean_pure ..)
theorem coinTest_none {p : ℝ≥0∞} (hp : p = .ofReal (passRate k r known c D)) (p1 : p ≤ 1) :
    coinTest k r known c D o none = 1 - p := by
  rw [← mean_ind_eq, mean_coinTest k r known c D o _ hp p1]
  simp [ind, mean_const]
theorem coinTest_some {p : ℝ≥0∞} (hp : p = .ofReal (passRate k r known c D)) (p1 : p ≤ 1) (z : Vec 5 ℤ) :
    coinTest k r known c D o (some z) = p * plainMass k o z := by
  rw [← mean_ind_eq, mean_coinTest k r known c D o _ hp p1, ind_neg (by simp), mul_zero, add_zero, plainMass]
  simp only [Option.some.injEq, mean_ind_eq]

/-- The integrand of the lack. -/
def lackAt (ν x : Vec 5 ℤ) : ℝ≥0∞ :=
  .ofReal (Real.exp (logRatio k ν x) - Real.exp (level k - bits 16)) +
    if -farEnd k ≤ logRatio k ν x ∧ logRatio k ν x ≤ topEnd k then 0 else .ofReal (Real.exp (logRatio k ν x))

variable {k s₁ c}
/-- Lemma 3, in the form that the moment reads. -/
theorem pass_between (hv : Verdict) (sc : Scale k) (fit : Fit c) (short : ShortShift (scale c s₁)) :
    let p := passRate k r known c D
    p ≤ topRate k ∧ ∀ x, let θ := logRatio k (scale c s₁) x
      let b := passChance k s₁ r known c D x * ind (¬ Far k (scale c s₁) x)
      b ≤ .ofReal (1 + testError) * (.ofReal p * .ofReal (Real.exp θ)) ∧
      .ofReal (1 - testError) * (.ofReal p * .ofReal (Real.exp θ)) ≤ b + .ofReal p * lackAt k (scale c s₁) x := by
  intro p
  have all (x) := hv k s₁ c (nonceAt s₁ r x) known (D - statistic k s₁ (nonceAt s₁ r x) c - ∑ U, known U) sc fit short
    (by simp only [nonceAt]; abel)
  have eD (x) : statistic k s₁ (nonceAt s₁ r x) c +
      (Kit.mk known (D - statistic k s₁ (nonceAt s₁ r x) c - ∑ U, known U) 0).mask = D := by
    simp only [Kit.mask]; abel
  simp only [eD] at all
  have p0 : 0 < p := Real.exp_pos _
  have e0 : 0 < testError := bits_pos _
  have e1 : testError ≤ 1 := (bits_le 0 (by norm_num)).trans (by norm_num)
  have w0 : -bits 17 ≤ circle k * slack k r known c D := (all 0).1.1
  refine ⟨Real.exp_le_exp.2 (by linarith), fun x => ?_⟩
  intro θ b
  have bt : passChance k s₁ r known c D x ≠ ⊤ := by rw [passChance, ← mean_ind]; exact mean_ind_ne_top _ _
  have et := Real.exp_pos θ
  rw [← ENNReal.ofReal_mul p0.le, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  by_cases far : Far k (scale c s₁) x
  · have out : ¬ (-farEnd k ≤ θ ∧ θ ≤ topEnd k) := fun h => not_le.2 far h.1
    simp only [b, ind_neg (not_not.2 far), mul_zero, zero_le, zero_add, true_and, lackAt]
    rw [if_neg out, mul_add, ← ENNReal.ofReal_mul p0.le (q := Real.exp θ)]
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) (by linarith))).trans le_add_self
  obtain ⟨up, -, top⟩ := (all x).2 (not_lt.1 far)
  change (passChance k s₁ r known c D x).toReal ≤ p * Real.exp θ * _ at up
  change θ ≤ _ → min 1 (p * Real.exp θ) * _ ≤ (passChance k s₁ r known c D x).toReal at top
  simp only [b, ind_pos far, mul_one]
  refine ⟨(ENNReal.le_ofReal_iff_toReal_le bt (by positivity)).2 (up.trans_eq (mul_comm ..)), ?_⟩
  by_cases hi : θ ≤ topEnd k
  · have lo : min 1 (p * Real.exp θ) * (1 - testError) ≤ _ := top hi
    have inv : p * Real.exp (level k - bits 16) ≤ 1 := by
      rw [show p = Real.exp (-level k - circle k * slack k r known c D) from rfl, ← Real.exp_add]
      have := bits_anti (show (16 : ℝ) ≤ 17 by norm_num)
      exact Real.exp_le_one_iff.2 (by linarith)
    rw [← ENNReal.ofReal_toReal bt]
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right le_self_add _) _)
    have mx (t : ℝ) : ENNReal.ofReal t = .ofReal (max t 0) := by
      rcases le_total t 0 with h | h <;> simp [h, ENNReal.ofReal_of_nonpos]
    rw [mx (Real.exp _ - _), ← ENNReal.ofReal_mul p0.le,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have m0 := le_max_right (Real.exp θ - Real.exp (level k - bits 16)) 0
    have m1 := mul_le_mul_of_nonneg_left (le_max_left (Real.exp θ - Real.exp (level k - bits 16)) 0) p0.le
    have m2 := mul_nonneg p0.le m0
    rcases min_cases 1 (p * Real.exp θ) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] at lo
    · have := mul_nonneg e0.le (sub_nonneg.2 h)
      nlinarith
    · nlinarith
  · have out : ¬ (-farEnd k ≤ θ ∧ θ ≤ topEnd k) := fun h => hi h.2
    simp only [lackAt]
    rw [if_neg out, mul_add, ← ENNReal.ofReal_mul p0.le (q := Real.exp θ), ← add_assoc]
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) (by linarith))).trans le_add_self

end MoulinCores.Tests
