import ExactSeeds.Proof.OnePlan
/-! # One round of the draw of refused views

A round takes a draw of the middle run with no shift and a bit. Its mean is half the mass of the refused views. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Online
open LowerBounds.Exact (law fixedHash Plain cAt ctAt law_bind law_sample law_pure prog_pure_bind law_sample_bind)
open scoped BigOperators ENNReal

theorem lowPart_zero (w : Vec 6 Fq) : lowPart w 0 = fun k => kappa (w k) := by
  funext k; simp [lowPart]

theorem mean_bool (g : Bool → ℝ≥0∞) : 2 * mean (unif Bool) g = g false + g true := by
  rw [mean_unif, Fintype.sum_bool, Fintype.card_bool, add_comm (g true), Nat.cast_ofNat,
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The bit picks the first view, or the second view where `C` holds, and a test filters the choice. -/
theorem mean_bit {β : Type} (f : β → Bool) (x x' : β) (C : Prop) [Decidable C] (Φ : β → ℝ≥0∞) :
    2 * mean (unif Bool) (fun bit => ((if !bit then some x else if C then some x' else none).filter f).elim 0 Φ) =
      ind (f x = true) * Φ x + ind (C ∧ f x' = true) * Φ x' := by
  rw [mean_bool]
  by_cases h : C <;> cases h1 : f x <;> cases h2 : f x' <;> simp [Option.filter, ind, h, h1, h2]

theorem roundForm : RoundForm := by
  intro H S t mu Φ
  simp only [refusedRound, challengeOf, fixedHash, prog_pure_bind, law_sample_bind, law_pure, mean_bind, mean_pure]
  rw [← mean_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [mean_bit]
  simp only [refusedMass, planOn, Good, Pi.zero_apply, lowPart_zero, decide_eq_true_eq, ite_eq_left_iff, reduceCtorEq,
    imp_false, not_not, true_and, and_assoc]
  rfl
end ExactSeeds.Proof.One
