import ExactSeeds.Proof.OneAfreshTools
/-! # Fresh draws after a mark or a lie, in the middle run

Fix the low part and take the mean over the nonce. The true value and the value under fresh draws each split into three
parts. After a lie at the first test both read a leak of the low part. After a mark at the first test, or with no lie and
no mark, they agree. After a lie or a mark at the second test the true side opens its low part, and the other a fresh one. -/
noncomputable section
namespace ExactSeeds.Proof.One
namespace After
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact (cAt)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (σ : Strategy S.f)
  (G : Shown → Option Sig → ℝ≥0∞)

/-- The mean of the test over the gate, when no signature shows. -/
def gate (w1 : Tops) (o2 : Option (Leak 5)) (u : Vec 6 ℤ) : ℝ≥0∞ :=
  mean (unif Gate) fun m => G (w1, none, o2, opened S (image A s) w1 (cAt H mu w1) u o2.isNone (σ.named w1 o2) m) none
/-- The mean of the test after the first test has shown a leak. -/
def shut (w1 : Tops) (lw : Leak 6) : ℝ≥0∞ := mean (nonce 5) fun y => G (w1, some lw, some (leakY y 0), 0, none) none
/-- The leak of the nonce after the first test has shown nothing. -/
def second (w1 : Tops) (y : Vec 5 ℤ) : Leak 5 := leakY y (scale ((σ.lieY w1 none).getD (cAt H mu w1)) s.1)
/-- The part after a lie at the first test, as a function of the leak. -/
def lied (w1 : Tops) (lw : Leak 6) : ℝ≥0∞ := ind (σ.lieW w1 ≠ none) * shut G w1 lw
/-- The part after a lie or a mark at the second test, as a function of the low part that opens. -/
def opens (w1 : Tops) (u : Vec 6 ℤ) : ℝ≥0∞ := ind (σ.lieW w1 = none) * mean (nonce 5) fun y =>
  ind (¬ (σ.lieY w1 none = none ∧ S.σ.ClearY (second H S s mu σ w1 y))) *
    gate H S A s mu σ G w1 (some (second H S s mu σ w1 y)) u
/-- The part on which both sides agree. -/
def common (w : Vec 6 Fq) : ℝ≥0∞ :=
  let w1 := tops w
  let e := shiftW H s mu w1
  ind (σ.lieW w1 = none) * if S.σ.low.Clear (leakW w e) then
    mean (nonce 5) fun y => ind (σ.lieY w1 none = none ∧ S.σ.ClearY (second H S s mu σ w1 y) ∧
      ¬ Few (image A s) w1 (cAt H mu w1) (lowPart w e)) * gate H S A s mu σ G w1 none (lowPart w e)
    else shut G w1 (leakW w e)

theorem opens_le_one (hG : ∀ v o, G v o ≤ 1) (w1 : Tops) (u : Vec 6 ℤ) : opens H S A s mu σ G w1 u ≤ 1 :=
  mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => hG _ _))

/-- The true side at one low part. -/
theorem true_side (hn : NonceLeak) (w : Vec 6 Fq) :
    mean (nonce 5) (fun y => rest H S A s mu σ G (y, w)) =
      lied S σ G (tops w) (leakW w (scale ((σ.lieW (tops w)).getD (cAt H mu (tops w))) s.2)) + common H S A s mu σ G w +
        ind (S.σ.low.Clear (leakW w (shiftW H s mu (tops w)))) *
          opens H S A s mu σ G (tops w) (lowPart w (shiftW H s mu (tops w))) := by
  simp only [rest, shownOn, lied, common, opens, KeyGood, Good, Strategy.Honest, shiftW, shiftY]
  by_cases h1 : σ.lieW (tops w) = none
  · by_cases h2 : S.σ.low.Clear (leakW w (scale (cAt H mu (tops w)) s.2))
    · simp only [h1, h2, Option.getD_none, and_self, if_true, ne_eq, not_true, ind_pos trivial, ind_neg not_false,
        zero_mul, one_mul, zero_add, true_and, Option.isNone_none]
      rw [← mean_add]
      refine mean_congr _ fun y _ => ?_
      by_cases h3 : σ.lieY (tops w) none = none
      · by_cases h4 : S.σ.ClearY (leakY y (scale (cAt H mu (tops w)) s.1))
        · simp [h3, h4, second, gate, ind]
        · simp [h3, h4, second, gate, ind]
      · simp [h3, second, gate, ind]
    · simp only [h1, h2, Option.getD_none, and_false, false_and, if_false, ne_eq, not_true, not_false_eq_true,
        ind_pos trivial, ind_neg not_false, zero_mul, one_mul, zero_add, add_zero, Option.isNone_some, reduceCtorEq,
        Bool.false_eq_true, mean_const, shut]
      exact hn _ fun l => G (tops w, some (leakW w (scale (cAt H mu (tops w)) s.2)), some l, 0, none) none
  · simp only [h1, and_false, false_and, if_false, ne_eq, not_false_eq_true, ind_pos trivial, ind_neg not_false,
      zero_mul, mul_zero, one_mul, add_zero, Option.isNone_some, reduceCtorEq, Bool.false_eq_true, mean_const, shut]
    exact hn _ fun l => G (tops w, some (leakW w (scale ((σ.lieW (tops w)).getD (cAt H mu (tops w))) s.2)), some l, 0, none)
      none

/-- The side of fresh draws at one low part. -/
theorem fresh_side (hn : NonceLeak) (w : Vec 6 Fq) :
    (mean (nonce 5) fun y => ind (¬ (KeyGood H S A s mu (y, w) ∧ σ.Honest (tops w))) *
        worth S (image A s) σ G (keyPlan H S s mu (y, w) none)) =
      (mean (given (unif (Vec 6 Fq)) fun w' => tops w' = tops w) fun w' => lied S σ G (tops w) (leakW w' 0)) +
        common H S A s mu σ G w + ind (S.σ.low.Clear (leakW w (shiftW H s mu (tops w)))) *
          mean (boxInt 6 197 523382) (opens H S A s mu σ G (tops w)) := by
  have swap : mean (boxInt 6 197 523382) (opens H S A s mu σ G (tops w)) = ind (σ.lieW (tops w) = none) *
      mean (nonce 5) fun y => ind (¬ (σ.lieY (tops w) none = none ∧ S.σ.ClearY (second H S s mu σ (tops w) y))) *
        mean (boxInt 6 197 523382) (gate H S A s mu σ G (tops w) (some (second H S s mu σ (tops w) y))) := by
    unfold opens
    rw [mean_mul, mean_comm]
    simp only [mean_mul]
  rw [swap]
  simp only [worth, keyPlan, planOn, lied, common, KeyGood, Good, Strategy.Honest, shiftW, shiftY]
  by_cases h1 : σ.lieW (tops w) = none
  · by_cases h2 : S.σ.low.Clear (leakW w (scale (cAt H mu (tops w)) s.2))
    · simp only [h1, h2, if_true, ne_eq, not_true, ind_pos trivial, ind_neg not_false,
        zero_mul, one_mul, zero_add, true_and, Option.elim_none, mean_const]
      by_cases h3 : σ.lieY (tops w) none = none
      · rw [← mean_add]
        refine mean_congr _ fun y _ => ?_
        by_cases h4 : S.σ.ClearY (leakY y (scale (cAt H mu (tops w)) s.1))
        · simp [h3, h4, second, gate, ind]
        · simp only [h3, h4, second, Option.getD_none, if_true, if_false, false_and, and_false, not_false_eq_true,
            ind_pos trivial, ind_neg not_false, zero_mul, zero_add, Option.elim_some]
          rfl
      · simp only [h3, if_false, false_and, and_false, not_false_eq_true, ind_pos trivial, ind_neg not_false, zero_mul,
          one_mul, zero_add, mean_const, second]
        exact (hn _ fun l => mean (boxInt 6 197 523382) (gate H S A s mu σ G (tops w) (some l))).symm
    · simp only [h1, h2, false_and, if_false, if_true, ne_eq, not_true, not_false_eq_true, ind_pos trivial,
        ind_neg not_false, zero_mul, one_mul, zero_add, add_zero, Option.elim_some, mean_const, shut]
  · simp only [h1, and_false, false_and, if_false, ne_eq, not_false_eq_true, ind_pos trivial, ind_neg not_false,
      zero_mul, mul_zero, one_mul, add_zero, mean_const, shut]
end After

open Common Common.Regularity Online After in
theorem afresh_of (hb : LowBox) (ho : LowOver) (hn : NonceLeak) (hl : MiddleLeaks) : Afresh := by
  intro H S A s mu σ G k2 hG
  have one : ENNReal.ofReal (1 - S.σ.delta) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [delta_nonneg S.σ])
  rw [mean_middle, mean_middle]
  simp only [true_side H S A s mu σ G hn, fresh_side H S A s mu σ G hn, mean_add, mul_add]
  refine add_le_add (add_le_add ?_ (mul_le_of_le_one_left' one)) ?_
  · refine (mul_le_of_le_one_left' one).trans_eq ?_
    exact low_afresh hl (fun a => scale ((σ.lieW a).getD (LowerBounds.Exact.cAt H mu a)) s.2) (lied S σ G)
  · exact ratio hb ho S.σ (shiftW H s mu) (fun a k => abs_scale_key _ k2 k) _ (opens_le_one H S A s mu σ G hG)

end ExactSeeds.Proof.One
