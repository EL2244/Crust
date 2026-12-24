import Graupel.Statement.Delivery.OnLuck
import Graupel.Proof.Delivery.All
/-! The steps of the bounds on delivery, ended at luck. -/
noncomputable section
namespace Graupel.Luck
section
open Classical Finset Function Common Graupel.Live Graupel.Control
def SignsLuck (n : ℕ) (rate : ℝ) (loss : Finset Party → Fin 7 → ℝ) : Prop := Honestly fun E F T N C t I msg =>
  ∀ ε P p η a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → Passing E P p η → let b := t.extra.val + 1
    0.965 * ((rate - loss t.signers a.position) * p ^ b - b * η - ε - 2 ^ (-35 : ℝ) - advGeneratorOn P t a) -
      advPrf F T N C t I msg a ≤ luck F T N C t I msg
theorem signsLuck_of (tied : TiedOn) {n rate rate' loss} (ideal : IdealLess n rate loss) (le : rate' ≤ rate) : SignsLuck n rate' loss := by
  intro E F T N C t I msg few many good any has ε P p η a most small mem pos correct passing
  have card : #t.signers ≤ 128 := (card_le_univ _).trans_eq (Fintype.card_fin 128)
  have k := Keep.keeps E F T N C t I msg few many good any has a most mem
  have s := Quiet.soundX E F T N C t I msg few many good any has a most card mem
  have ti := tied E F T N C t I msg few many good any has ε P p η a most mem pos correct passing
  have id := ideal (tester E P) t p a (card_pos.1 (by omega)) small (has a mem) passing.streamed
  have e₁ : rfLuck F T N C t I msg a - advPrf F T N C t I msg a ≤ _ := below_of_abs (le_refl (advPrf F T N C t I msg a))
  have e₂ : genIdeal (tester E P) t a - advGeneratorOn P t a ≤ genReal (tester E P) t a :=
    below_of_abs (le_refl (advGeneratorOn P t a))
  have e₃ := e₁.trans k
  have r := mul_le_mul_of_nonneg_right (sub_le_sub_right le (loss t.signers a.position))
    (pow_nonneg passing.rate_nonneg (t.extra.val + 1))
  have two : (2 : ℝ) ^ (-35 : ℝ) = 1 / 2 ^ 35 := by
    rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have chain : (rate' - loss t.signers a.position) * p ^ (t.extra.val + 1) - (t.extra.val + 1 : ℕ) * η - ε - 1 / 2 ^ 35 -
      advGeneratorOn P t a ≤ rfPlain F T N C t I msg a - 0 := by linarith
  have scaled := (mul_le_mul_of_nonneg_left chain (show (0 : ℝ) ≤ 1 - 0.035 by norm_num)).trans s
  dsimp only
  rw [two, show (0.965 : ℝ) = 1 - 0.035 by norm_num]
  exact (sub_le_sub_right scaled _).trans e₃
end
section
open Classical Finset Common Graupel.Live Graupel.Control
def RowsLuck (n : ℕ) (rate : ℝ) (loss : Finset Party → Fin 7 → ℝ) : Prop := Honestly fun E F T N C t I msg =>
  ∀ ε Q a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → Tests E Q →
    0.965 * ((rate - loss t.signers a.position) * onUniform (batchTrial Q t) - ε - 2 ^ (-35 : ℝ) -
      advTable (attemptTrial Q t a)) - advPrf F T N C t I msg a ≤ luck F T N C t I msg
end
namespace Rows
open Classical Finset Function Common Graupel.Live Graupel.Control
open Common (avg avg_pure)
open Common.Hop (avg_const avg_map avg_le_avg bind_true)
open Graupel.Luck.Tie
open Graupel.Luck.Ideal (lawBy lawBy_bind lawBy_sample asks_toGenerator)
open scoped ENNReal
theorem rowsLuck_of {n rate rate' loss} (ideal : IdealLess n rate loss) (le : rate' ≤ rate) : RowsLuck n rate' loss := by
  intro E F T N C t I msg few many good any has ε Q a most small mem pos correct tests
  have card : #t.signers ≤ 128 := (card_le_univ _).trans_eq (Fintype.card_fin 128)
  have k := Keep.keeps E F T N C t I msg few many good any has a most mem
  have s := Quiet.soundX E F T N C t I msg few many good any has a most card mem
  have e₁ : rfLuck F T N C t I msg a - advPrf F T N C t I msg a ≤ _ := below_of_abs (le_refl (advPrf F T N C t I msg a))
  have id := ideal_rows E (Q := Q) ideal (card_pos.1 (by omega)) small (has a mem)
  have e₂ : _ ≤ (generator true).chance fun _ => toGeneratorRows Q t a :=
    below_of_abs ((Uniform.oneBlockDrawn _ (unif TableRows) Q t a).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
      (show (-3100 : ℝ) ≤ -1480 by norm_num)).trans tiny))
  have table := (abs_le.1 (hop (attemptTrial Q t a))).1
  have all := (dealt_le (t := t) (a := a) tests).trans ((table_le_drawn (F := F) spread Close.close correct (by omega) many most
    (fun j m => (good j m).1) (has a mem)).trans (add_le_add_left (add_le_add_left (add_le_add_left
      (fresh E F T N t msg a) _) _) _))
  have last := Tie.runs E F T N C t I msg few many good any has a most mem
  generalize hx : lazy Tie.laws (shortRun F T N t msg a) (fun _ => none) true = x at all last
  have fin : x ≠ ⊤ := hx ▸ PMF.apply_ne_top _ _
  have real := ENNReal.toReal_mono (by finiteness) all
  rw [← onDealt_eq, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add fin (by finiteness), ENNReal.toReal_ofReal pos] at real
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at real
  have less : (1 : ℝ) / 2 ^ 370 ≤ 1 / 2 ^ 39 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have tin := tiny
  have r : (rate' - loss t.signers a.position) * onUniform (batchTrial Q t) ≤
      (rate - loss t.signers a.position) * onUniform (batchTrial Q t) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right le _) ENNReal.toReal_nonneg
  have two : (2 : ℝ) ^ (-35 : ℝ) = 1 / 2 ^ 35 := by
    rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have chain : (rate' - loss t.signers a.position) * onUniform (batchTrial Q t) - ε - 1 / 2 ^ 35 -
      advTable (attemptTrial Q t a) ≤ rfPlain F T N C t I msg a - 0 := by
    rw [uniform_attempt E] at table
    generalize (1 : ℝ) / 2 ^ 370 = y at real less
    generalize (2 : ℝ) ^ (-1480 : ℝ) = z at table tin
    have id' : _ ≤ (generator false).chance fun _ => toGeneratorRows Q t a := id
    have e₃ : ((generator false).chance fun _ => toGeneratorRows Q t a) - 1 / 2 ^ 126 ≤ _ := e₂
    linarith
  have scaled := (mul_le_mul_of_nonneg_left chain (show (0 : ℝ) ≤ 1 - 0.035 by norm_num)).trans s
  rw [two, show (0.965 : ℝ) = 1 - 0.035 by norm_num]
  exact (sub_le_sub_right scaled _).trans (e₁.trans k)
end Rows
open Classical Finset Function Common Graupel.Live Graupel.Control Graupel.Luck.Rows
/-- The two forms with the PRF's term at the evaluator itself. -/
def RowAt : Bound := fun n rate loss => Honestly fun E F T N C t I msg =>
  ∀ ε a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → ReadsRows E →
    0.965 * ((rate - loss t.signers a.position) * batchPasses E t - ε - 2 ^ (-34 : ℝ) -
        advTable (attemptTrial (ownTest E) t a) - advTable (batchTrial (ownTest E) t)) -
      advPrf F T N C t I msg a ≤ luck F T N C t I msg
def AnyAt : Bound := fun n rate loss => Honestly fun E F T N C t I msg =>
  ∀ ε P p η a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → Passing E P p η → let b := t.extra.val + 1
    0.965 * ((rate - loss t.signers a.position) * p ^ b - b * η - ε - 2 ^ (-34 : ℝ)) - advPrf F T N C t I msg a ≤
      luck F T N C t I msg
theorem anyTestLuck_of {n rate loss} (ideal : IdealLess n rate loss) : AnyAt n rate loss := by
  intro E F T N C t I msg few many good any has ε P p η a most small mem pos correct passing
  refine le_trans ?_ (signsLuck_of tiedOn ideal le_rfl E F T N C t I msg few many good any has ε P p η a most small mem pos correct passing)
  have u := Uniform.oneBlock P t a
  have v := halves (r := -3100) (by norm_num)
  gcongr ?_ * ?_ - ?_
  linarith
theorem rowTestLuck_of {n rate loss} (ideal : IdealLess n rate loss) (le : ∀ S k, rate - loss S k ≤ 1) : RowAt n rate loss := by
  intro E F T N C t I msg few many good any has ε a most small mem pos correct reads
  have main := Rows.rowsLuck_of ideal le_rfl E F T N C t I msg few many good any has ε (ownTest E) a most small mem pos correct
    fun _ _ => reads _ _ _ rfl
  have table := (abs_le.1 (tableHop (batchTrial (ownTest E) t))).2
  have x := advTable_nonneg (batchTrial (ownTest E) t)
  have y := advTable_nonneg (attemptTrial (ownTest E) t a)
  have v := halves (r := -124) (by norm_num)
  have w : (0 : ℝ) ≤ 2 ^ (-124 : ℝ) := by positivity
  rw [← batchPasses_eq reads] at table
  have one := le t.signers a.position
  generalize rate - loss t.signers a.position = c at main one ⊢
  by_cases sign : 0 ≤ c
  · refine le_trans ?_ main
    gcongr ?_ * ?_ - ?_
    have := mul_le_mul_of_nonneg_left table sign
    have := mul_le_of_le_one_left (add_nonneg x w) one
    linarith [mul_sub c (batchPasses E t) (onUniform (batchTrial (ownTest E) t))]
  · have d : 0 ≤ luck F T N C t I msg := ENNReal.toReal_nonneg
    have b : c * batchPasses E t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 sign).le ENNReal.toReal_nonneg
    have z : 0 ≤ advPrf F T N C t I msg a := abs_nonneg _
    have s₁ : (0 : ℝ) ≤ 2 ^ (-34 : ℝ) := by positivity
    have : 0.965 * (c * batchPasses E t - ε - 2 ^ (-34 : ℝ) - advTable (attemptTrial (ownTest E) t a) -
        advTable (batchTrial (ownTest E) t)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
    linarith
theorem atItself (g : 0.035 ≤ filterRate) : AtRates RowAt ∧ AtRates AnyAt :=
  ⟨atRates g rowTestLuck_of, atRates g fun h _ => anyTestLuck_of h⟩
end Graupel.Luck
