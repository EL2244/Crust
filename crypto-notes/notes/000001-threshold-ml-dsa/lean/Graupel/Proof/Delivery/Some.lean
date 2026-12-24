import Graupel.Proof.Delivery.SomeRun
import Graupel.Proof.Delivery.Top
/-! # Graupel: the bounds on delivery for some PRF -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Graupel.Live Graupel.Control

/-- The bound of Signs with no term for the PRF, for the hash of F and some PRF. -/
def SignsForSome (n : ℕ) (rate : ℝ) (loss : Finset Party → Fin 7 → ℝ) : Prop := Honestly fun E F T N C t I msg =>
  ∀ ε P p η a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → E.Alike → Passing E P p η → let b := t.extra.val + 1
    ∃ prf, 0.965 * ((rate - loss t.signers a.position) * p ^ b - b * η - ε - 2 ^ (-35 : ℝ) - advGeneratorOn P t a) -
      (ε + 2 ^ (-193 : ℝ)) ≤ delivery (E := E) ⟨F.hash, prf⟩ T N C t I msg
theorem signsForSome_of {n rate rate' loss} (ideal : IdealLess n rate loss) (le : rate' ≤ rate) : SignsForSome n rate' loss := by
  intro E F T N C t I msg few many good any has ε P p η a most small mem pos correct alike passing
  have card : #t.signers ≤ 128 := (card_le_univ _).trans_eq (Fintype.card_fin 128)
  have none : #(∅ : Finset Party) < T := by rw [card_empty]; omega
  have all (j) (m : j ∈ t.signers) : j.val < N ∧ j ∉ (∅ : Finset Party) := ⟨(good j m).1, notMem_empty j⟩
  obtain ⟨f, k⟩ := Some.some_prf F T N C t I msg a fun j m => (good j m).2
  have s := Quiet.soundX E F T N ∅ t I msg none many all any has a most card mem
  have ti := tiedOn E F T N ∅ t I msg none many all any has ε P p η a most mem pos correct passing
  have id := (ideal.mono le) (tester E P) t p a (card_pos.1 (by omega)) small (has a mem) passing.streamed
  have d := delivers E (Some.withPrf F f) T N C t I msg few many good any has ε most pos correct alike
  have e₂ : genIdeal (tester E P) t a - advGeneratorOn P t a ≤ genReal (tester E P) t a :=
    below_of_abs (le_refl (advGeneratorOn P t a))
  have two : (2 : ℝ) ^ (-35 : ℝ) = 1 / 2 ^ 35 := by
    rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have chain : (rate' - loss t.signers a.position) * p ^ (t.extra.val + 1) - (t.extra.val + 1 : ℕ) * η - ε - 1 / 2 ^ 35 -
      advGeneratorOn P t a ≤ rfPlain F T N ∅ t I msg a - 0 := by linarith
  have scaled := (mul_le_mul_of_nonneg_left chain (show (0 : ℝ) ≤ 1 - 0.035 by norm_num)).trans s
  refine ⟨f, ?_⟩
  rw [two, show (0.965 : ℝ) = 1 - 0.035 by norm_num]
  exact (sub_le_sub_right (scaled.trans k) _).trans d
end Graupel.Luck
