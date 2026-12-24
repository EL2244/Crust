import Common.Regularity.Proof.Ring
import Graupel.Proof.Delivery.Join
import Graupel.Proof.Delivery.Keeps
import Graupel.Proof.Delivery.Passing
import Graupel.Proof.Delivery.QuietTop
import Graupel.Proof.Top.LiveTop
import Graupel.Statement.Delivery.OneBlock
/-! # Graupel: the hops give the bound on delivery -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Graupel.Live Graupel.Control

/-- The bound with the generator's term, and the reduction to the PRF at the evaluator itself. -/
def Signs (n : ℕ) (rate : ℝ) (loss : Finset Party → Fin 7 → ℝ) : Prop := Honestly fun E F T N C t I msg =>
  ∀ ε P p η a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → E.Alike → Passing E P p η → let b := t.extra.val + 1
    0.965 * ((rate - loss t.signers a.position) * p ^ b - b * η - ε - 2 ^ (-35 : ℝ) - advGeneratorOn P t a) -
      advPrf F T N C t I msg a - (ε + 2 ^ (-193 : ℝ)) ≤ delivery F T N C t I msg
theorem IdealLess.of_idealX {n rate} (h : IdealX n rate) : IdealLess n rate 0 := fun E t p a ne few has st =>
  le_of_eq_of_le (congrArg (· * _) (sub_zero rate)) (h E t p a ne few has st)
theorem signs_of (tied : TiedOn) {n rate rate' loss} (ideal : IdealLess n rate loss) (le : rate' ≤ rate) : Signs n rate' loss := by
  intro E F T N C t I msg few many good any has ε P p η a most small mem pos correct alike passing
  have card : #t.signers ≤ 128 := (card_le_univ _).trans_eq (Fintype.card_fin 128)
  have k := Keep.keeps E F T N C t I msg few many good any has a most mem
  have s := Quiet.soundX E F T N C t I msg few many good any has a most card mem
  have ti := tied E F T N C t I msg few many good any has ε P p η a most mem pos correct passing
  have id := ideal (tester E P) t p a (card_pos.1 (by omega)) small (has a mem) passing.streamed
  have d := delivers E F T N C t I msg few many good any has ε most pos correct alike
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
  exact (sub_le_sub_right ((sub_le_sub_right scaled _).trans e₃) _).trans d
end Graupel.Luck
