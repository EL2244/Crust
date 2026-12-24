import Graupel.Proof.Delivery.Kept
import Graupel.Proof.Delivery.RowsJoin
import Graupel.Proof.Delivery.Top
import Graupel.Statement.Delivery.Claim
/-! # Graupel: the two forms of the bound on delivery, at their rates -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Graupel.Live Graupel.Control Graupel.Luck.Rows

theorem halves {r : ℝ} (h : r ≤ -35) : 2 ^ (-35 : ℝ) + (2 : ℝ) ^ r ≤ 2 ^ (-34 : ℝ) := by
  have a : (2 : ℝ) ^ r ≤ 2 ^ (-35 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two h
  have b : (2 : ℝ) ^ (-34 : ℝ) = 2 ^ (-35 : ℝ) * 2 := by
    rw [show (-34 : ℝ) = -35 + 1 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
  linarith
theorem keeping_alike {E : Evaluator} (h : E.Alike) : (keeping E).Alike :=
  ⟨fun i => by simp only [keeping, h.value], fun i => by simp only [keeping, h.reject], h.switch⟩
theorem anyTest_of {n rate loss} (ideal : IdealLess n rate loss) : AnyTest n rate loss := by
  intro E F T N C t I msg few many good any has ε P p η a most small mem pos correct alike passing
  obtain ⟨-, right, pass, same⟩ := Keeping.unchanged E F
  refine le_trans ?_ ((signs_of tiedOn ideal le_rfl (keeping E) (ignoring F) T N C t I msg few many good any has ε P p η a most
    small mem pos ((right ε).2 correct) (keeping_alike alike) ((pass ..).2 passing)).trans_eq (same ..))
  have u := Uniform.oneBlock P t a
  have v := halves (r := -3100) (by norm_num)
  gcongr ?_ * ?_ - ?_ - ?_
  linarith
theorem batchPasses_eq {E : Evaluator} (h : ReadsRows E) (t) : batchPasses E t = onDealt (batchTrial (ownTest E) t) :=
  congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun κ => congrArg (PMF.map · _) (funext fun α =>
    decide_eq_decide.2 (forall₂_congr fun _ _ => ⟨h _ _ _ rfl, h _ _ _ rfl⟩))))
theorem advTable_nonneg (φ) : 0 ≤ advTable φ := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem rowTest_of {n rate loss} (ideal : IdealLess n rate loss) (le : ∀ S k, rate - loss S k ≤ 1) : RowTest n rate loss := by
  intro E F T N C t I msg few many good any has ε a most small mem pos correct alike reads
  obtain ⟨-, right, -, same⟩ := Keeping.unchanged E F
  have key := (signsOnRows_of ideal le_rfl (keeping E) (ignoring F) T N C t I msg few many good any has ε (ownTest E) a most
    small mem pos ((right ε).2 correct) (keeping_alike alike) fun _ _ => reads _ _ _ rfl).trans_eq (same ..)
  have table := (abs_le.1 (tableHop (batchTrial (ownTest E) t))).2
  have x := advTable_nonneg (batchTrial (ownTest E) t)
  have y := advTable_nonneg (attemptTrial (ownTest E) t a)
  have v := halves (r := -124) (by norm_num)
  have w : (0 : ℝ) ≤ 2 ^ (-124 : ℝ) := by positivity
  rw [← batchPasses_eq reads] at table
  have one := le t.signers a.position
  generalize rate - loss t.signers a.position = c at key one ⊢
  by_cases sign : 0 ≤ c
  · refine le_trans ?_ key
    gcongr ?_ * ?_ - ?_ - ?_
    have := mul_le_mul_of_nonneg_left table sign
    have := mul_le_of_le_one_left (add_nonneg x w) one
    linarith [mul_sub c (batchPasses E t) (onUniform (batchTrial (ownTest E) t))]
  · have d : 0 ≤ delivery F T N C t I msg := ENNReal.toReal_nonneg
    have b : c * batchPasses E t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 sign).le ENNReal.toReal_nonneg
    have z : 0 ≤ advPrf (ignoring F) T N C t I msg a := abs_nonneg _
    have s₁ : (0 : ℝ) ≤ 2 ^ (-34 : ℝ) := by positivity
    have s₂ : (0 : ℝ) ≤ 2 ^ (-193 : ℝ) := by positivity
    have : 0.965 * (c * batchPasses E t - ε - 2 ^ (-34 : ℝ) - advTable (attemptTrial (ownTest E) t a) -
        advTable (batchTrial (ownTest E) t)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
    linarith
/-- A form that follows from each bound in the ideal game holds at all rates. -/
theorem atRates (g : 0.035 ≤ filterRate) {B : Bound}
    (h : ∀ {n rate loss}, IdealLess n rate loss → (∀ S k, rate - loss S k ≤ 1) → B n rate loss) : AtRates B := by
  obtain ⟨a, b, c, d⟩ := ideal_upToHint
  obtain ⟨a', b', c', d', e'⟩ := ideal_outright
  have one : filterRate ≤ 1 := goodShare_le_one
  have found : 0 ≤ (1 - filterRate) ^ 16 := pow_nonneg (sub_nonneg.2 one) _
  have pos (S k) : 0 ≤ heavy S k := ENNReal.toReal_nonneg
  have low {r : ℝ} (le : r ≤ 1) (S : Finset Party) (k : Fin 7) : r - (0 : Finset Party → Fin 7 → ℝ) S k ≤ 1 := (sub_zero r).trans_le le
  exact ⟨⟨h a fun S k => by linarith [pos S k], h b fun S k => by linarith [pos S k], h c fun S k => by linarith [pos S k],
      h d fun S k => by linarith [pos S k]⟩,
    ⟨h a' (low (by linarith)), h b' (low (by linarith)), h c' (low (by linarith)), h d' (low (by linarith)),
      h e' (low (by linarith))⟩,
    h (a'.mono (by linarith)) (low (by norm_num)), h (b'.mono (by linarith)) (low (by norm_num)),
    h (c'.mono (by linarith)) (low (by norm_num)), h (d'.mono (by linarith)) (low (by norm_num)),
    h (e'.mono (by linarith)) (low (by norm_num))⟩
/-- The bound on the share of good challenges is proved apart from these claims. -/
theorem claims (g : 0.035 ≤ filterRate) : Claims := ⟨atRates g rowTest_of, atRates g fun h _ => anyTest_of h⟩
end Graupel.Luck
