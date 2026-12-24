import NistP.Protocol.RareSteps
import NistP.Models.Vartime.P521AdxLive

/-!
# Honest inputs and P-521 on 64-bit words

As `NistP.Protocol.RareSteps`. With two points, neighbours of one position are added to each other first.
-/
set_option exponentiation.threshold 600

namespace NistP.Vartime
open Curve Models.Vartime Models.Vartime.P521Adx

for_replay thirtyTwo_ok

private theorem copies_le_sum (paired : Bool) (c : ℕ) (l : List PosStep) :
    copies paired c l ≤ (l.map (·.table / 2)).sum := by
  fun_induction copies paired c l <;> simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at * <;> omega

private theorem decides {paired : Bool} {entry : ℕ → ℕ → P521.F × P521.F} {P₀ P₁ : P521.Point} {sizes : List ℕ}
    (he : EntriesOk 260 P₀ P₁ sizes entry) {ks : List ℤ} {steps : List PosStep} (hs : checkSteps sizes ks steps)
    (hne : steps ≠ []) (hl : steps.length ≤ 176) (hc : (steps.map (·.table / 2)).sum ≤ 70)
    (hx : ¬ Exceptional (tables 260 P₀ P₁) steps) (hp : paired → ¬ ExceptionalPair (tables 260 P₀ P₁) steps) :
    (coreSum paired entry true steps).2.2 ≠ 0 := fun hz => by
  have hr : rising steps := by
    simp only [checkSteps, Bool.and_eq_true] at hs; exact hs.1.1.2
  have := copies_le_sum paired 0 steps.reverse
  rw [List.map_reverse, List.sum_reverse] at this
  rcases coreSum_zero he (fun s h => ((runSteps_of_check hs hne (tables 260 P₀ P₁)).1 s h).2) hz with h | h | h | h
  exacts [hne h, by omega, by omega, (h.plain hr).elim hx fun h => hp h.1 h.2]

/-- STATUS: P-521, 64-bit words, with the stored tables and the steps of `recode`: the statements and numbers of
`p521Portable_rare`. -/
theorem p521Adx_rare :
    let two := p521AdxOnePoint (recode [7, 1, 9, 1])
    let four := p521AdxTwoPoints (recode [5, 5, 9, 8])
    (YieldsKey two 352 ∧ ∀ l ≥ 64, RareTwo two.sum2 l (1 / 2 ^ 500)) ∧
      ∀ l ≥ 64, RareFour four.sum4 plainSetup (·.Short 505 560) 16 l (1 / 2 ^ 460) (1 / 2 ^ 257) (1 / 2 ^ 229) := by
  refine ⟨two521 (cap := 70) (.inr rfl) ?_ le_rfl rfl rfl rfl rfl,
    four521 (cap := 70) (paired := true) ⟨.inl rfl, .inl rfl⟩ ?_ le_rfl rfl rfl rfl rfl⟩ <;>
    intro ks steps P₀ P₁ h₀ h₁ hne ha hc hx hp
  · have ok := thirtyTwo_ok.replay table_check rfl rfl (isAff_coords h₀)
    change (sumOne (coords P₀) steps).2.2 ≠ 0
    rw [sumOne, decide_eq_true ok.1]
    refine decides (sizes := [32, 0, 128, 64]) (fun t i hi => ?_) (checkSteps.withH ha.2.2) hne ha.1 hc hx hp
    match t, hi with
    | 0, hi => exact ok.2 i hi
    | 1, hi => simp at hi
    | 2, hi => exact constant_g hi
    | 3, hi => exact constant_h hi
    | _ + 4, hi => simp at hi
  · have ok := mul_ne_zero (link_ne (isAff_coords h₀) 7 le_rfl) (link_ne (isAff_coords h₁) 7 le_rfl)
    have w := back_link (inv_mul_cancel₀ ok)
    change (sumTwo true (coords P₀) (coords P₁) steps).2.2 ≠ 0
    rw [sumTwo, decide_eq_true ok]
    refine decides (sizes := [8, 8, 128, 64]) (fun t i hi => ?_) ha.2.2 hne ha.1 hc hx hp
    match t, hi with
    | 0, hi => exact eight_ok (isAff_coords h₀) w.2 hi
    | 1, hi => exact eight_ok (isAff_coords h₁) w.1 hi
    | 2, hi => exact constant_g hi
    | 3, hi => exact constant_h hi
    | _ + 4, hi => simp at hi

end NistP.Vartime
