import GyreHelped.Witness.Ahead
import Common.Tools.Given
import Gyre.Online.Witness.Base
/-! # A control for Ahead: a form that vanishes

`GyreHelped.Witness.ahead_at` gives Ahead at good roots, the cube root of one `949247` and the rules that keep the first
candidates that pass, for every form that never vanishes. This file is its control. The lane is the same, and the form
vanishes exactly when the lowest bit of `u` at the first coefficient is one (`vanishing`). The character test opens
`φ τ² (2 a₀ + 3 β₀)` with `τ` and the named root `β₀` nonzero, and `2 a₀ + 3 β₀` is `5 β₀` or `β₀`, so the opening is
zero exactly when the form is (`test_zero_iff`). With this form the opening is zero exactly when `u` is odd there, so the
openings of a lane that is not void read a hidden value, and the conclusion of Ahead fails (`ahead_fails_vanishing`). The
premise that the forms never vanish is what the design's tables must meet. -/
noncomputable section
namespace GyreHelped.Witness
open Classical Finset Function Common GyreHelped.Ahead

/-- A form that vanishes exactly when the lowest bit of `u` is one. -/
def vanishing : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq := fun _ ub _ _ => if ub 0 then 0 else 1

theorem five_ne_zero_q : (5 : Fq) ≠ 0 := by decide +kernel

/-- **The opening of a character test is zero exactly when its form is**, for good roots. -/
theorem test_zero_iff (ρ : Roots) (hρ : ρ.Good) (ω : Fq) (A : Mat) (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq)
    (z : Draw) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (k : Fin (6 * 256)) (j : Fin 3) :
    testsOf ρ ω A forms z f g k j = 0 ↔ forms (brOf ρ z (g k)) (ubOf ρ z k) (dOf ρ ω A z f g k) j = 0 := by
  have hβ : ρ.sq (pwOf z) (.test k j) ≠ 0 := fun h => by
    have e := sq_root hρ z (.test k j)
    rw [h, zero_pow two_ne_zero] at e
    exact pow_ne_zero 2 (z.1 (.test k j)).ne_zero e.symm
  have hτ : ((z.2.2.2.2 k j : Fqˣ) : Fq) ^ 2 ≠ 0 := pow_ne_zero 2 (Units.ne_zero _)
  have hf : 2 * (if bitOf ρ z (.test k j) then ρ.sq (pwOf z) (.test k j) else -ρ.sq (pwOf z) (.test k j)) +
      3 * ρ.sq (pwOf z) (.test k j) ≠ 0 := by
    split_ifs
    · intro h
      exact mul_ne_zero five_ne_zero_q hβ (by linear_combination h)
    · intro h
      exact hβ (by linear_combination h)
  unfold testsOf
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hτ
    · exact absurd h hf
  · intro h
    rw [h, zero_mul, zero_mul]

/-- The lowest bit of a value of four bits decides its parity. -/
theorem odd_iff_bit (b : Fin 4 → Bool) : (((value b : ℕ) : ZMod 16)).val % 2 = 1 ↔ b 0 = true := by
  revert b
  decide

/-- A lane that is not void gives the values of a draw whose rules kept candidates. -/
theorem body_some (ρ : Roots) (ω : Fq) (A : Mat) (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256))
    (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) (z : Draw)
    (h : (body ρ ω A pickX pickR forms z).2.2 = true) :
    ∃ f g, body ρ ω A pickX pickR forms z = outSome ρ ω A forms z f g := by
  cases hx : pickX (vxOf ρ z) with
  | none => rw [body, hx] at h; cases h
  | some f =>
    cases hr : pickR (vrOf ρ z) with
    | none => rw [body, hx, hr] at h; cases h
    | some g => exact ⟨f, g, by rw [body, hx, hr]⟩

/-- An outcome of a lane that is not void is the outcome of a draw whose rules kept candidates. -/
theorem nonvoid_outSome {ρ : Roots} {ω : Fq} {A : Mat} {pickX : Pick 1292 (5 * 256)} {pickR : Pick 1550 (6 * 256)}
    {forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq} {o : Opened × Hid × Bool}
    (ho : o ∈ (lane ρ ω A pickX pickR forms).support) (hf : o.2.2 = true) :
    ∃ z f g, o = outSome ρ ω A forms z f g := by
  rw [lane_eq, PMF.mem_support_map_iff] at ho
  obtain ⟨z, -, rfl⟩ := ho
  obtain ⟨f, g, e⟩ := body_some ρ ω A pickX pickR forms z hf
  exact ⟨z, f, g, e⟩

/-- **Control.** With the form that vanishes, the opening of the first character test at the first coefficient is zero
exactly when `u` is odd there, in every outcome of a lane that is not void. -/
theorem vanishing_reads (A : Mat) :
    let l := given (lane someRoots 949247 A (firstPassing _ _) (firstPassing _ _) vanishing) (·.2.2 = true)
    ∀ y ∈ (l.map fun o => (o.1, o.2.1)).support, (y.1.tests 0 0 = 0 ↔ (y.2.2.2 0).val % 2 = 1) := by
  intro l y hy
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  have hne : (lane someRoots 949247 A (firstPassing _ _) (firstPassing _ _) vanishing).toOuterMeasure
      {x | x.2.2 = true} ≠ 0 := by
    obtain ⟨o', ho', hf'⟩ := lane_not_void A vanishing
    exact event_ne_zero_iff.2 ⟨o', hf', ho'⟩
  have hflag : o.2.2 = true := given_passes hne ho
  obtain ⟨z, f, g, rfl⟩ := nonvoid_outSome (support_given_subset ho) hflag
  simp only [outSome]
  rw [test_zero_iff _ someRoots_good, uOf, odd_iff_bit]
  unfold vanishing
  cases ubOf someRoots z 0 0 <;> simp

/-- **Control: Ahead fails with a form that vanishes.** At the roots, cube root of one and rules of `ahead_at`, with the form
that vanishes when the lowest bit of `u` is one, the openings and the hidden values of a lane that is not void are not
independent with the law of the hidden values. -/
theorem ahead_fails_vanishing (A : Mat) :
    let l := given (lane someRoots 949247 A (firstPassing _ _) (firstPassing _ _) vanishing) (·.2.2 = true)
    l.map (fun o => (o.1, o.2.1)) ≠ (l.map (·.1)).bind fun o => (do
      let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (o, (xi, e, u))) := by
  intro l heq
  obtain ⟨o, ho, hflag⟩ := lane_not_void A vanishing
  have hog : o ∈ l.support := by
    change o ∈ (given _ _).support
    rw [given, dif_pos ⟨o, hflag, ho⟩, PMF.mem_support_filter_iff]
    exact ⟨hflag, ho⟩
  have hm : ((0, 0) : Pair) ∈ maskKey.support := by
    simp only [maskKey, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, Gyre.Online.mem_boxInt fun i => by simp, 0, Gyre.Online.mem_boxInt fun k => by simp, rfl⟩
  let u' : Vec 6 (ZMod 16) := fun _ => if o.1.tests 0 0 = 0 then 0 else 1
  have hy : (o.1, ((0 : Vec 5 Fq), ((0, 0) : Pair), u')) ∈ ((l.map (·.1)).bind fun o => (do
      let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (o, (xi, e, u)))).support := by
    rw [PMF.mem_support_bind_iff]
    refine ⟨o.1, (PMF.mem_support_map_iff _ _ _).2 ⟨o, hog, rfl⟩, ?_⟩
    simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, PMF.mem_support_uniformOfFintype _, (0, 0), hm, u', PMF.mem_support_uniformOfFintype _, rfl⟩
  rw [← heq] at hy
  have h := vanishing_reads A _ hy
  dsimp only at h
  by_cases ht : o.1.tests 0 0 = 0
  · simp [u', ht] at h
  · simp [u', ht] at h
    revert h
    decide

end GyreHelped.Witness
