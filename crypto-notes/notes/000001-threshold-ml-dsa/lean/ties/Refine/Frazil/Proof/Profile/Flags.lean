import Refine.Frazil.Proof.Profile.Facts
import Rust.Frazil.Funs.Rule
/-! # The calls that read guards and levers -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
variable {p : Profile}

@[step] theorem rule_GUARDS : rule.GUARDS ⦃ _ => True ⦄ := by unfold rule.GUARDS; step*
@[step] theorem rule_SEEDS : rule.SEEDS ⦃ _ => True ⦄ := by unfold rule.SEEDS; step*
@[step] theorem rule_TAGS : rule.TAGS ⦃ _ => True ⦄ := by unfold rule.TAGS; step*
@[step] theorem rule_NAMED : rule.NAMED ⦃ _ => True ⦄ := by unfold rule.NAMED; step*
@[step] theorem rule_ADMITTED : rule.ADMITTED ⦃ _ => True ⦄ := by unfold rule.ADMITTED; step*
@[step] theorem rule_GROUPS : rule.GROUPS ⦃ _ => True ⦄ := by unfold rule.GROUPS; step*
@[step] theorem rule_PIECES : rule.PIECES ⦃ _ => True ⦄ := by unfold rule.PIECES; step*
@[step] theorem rule_FORM : rule.FORM ⦃ _ => True ⦄ := by unfold rule.FORM; step*
@[step] theorem rule_REST_CHAIN : rule.REST_CHAIN ⦃ _ => True ⦄ := by unfold rule.REST_CHAIN; step*
@[step] theorem rule_ZEROS : rule.ZEROS ⦃ _ => True ⦄ := by unfold rule.ZEROS; step*

/-! ## Guards -/
theorem guards_eq (a b : sealed.Guards) : sealed.Guards.Insts.CoreCmpPartialEqGuards.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [sealed.Guards.Insts.CoreCmpPartialEqGuards.eq, read_discriminant, sealed.Guards.read_discriminant, lift]
theorem guarded_eq (p : Profile) : sealed.Profile.sealed p = ok (decide (Guarded p)) := by
  by_cases c : p.guards = .None <;> simp [sealed.Profile.sealed, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, guards_eq, Guarded, c]
@[step] theorem is_guarded (p : Profile) : sealed.Profile.sealed p ⦃ r => (r = true ↔ Guarded p) ⦄ := by simp [guarded_eq]
theorem guarded_plain (h : ¬ Guarded p) : sealed.Profile.sealed p = ok false := by rw [guarded_eq, decide_eq_false h]
@[step] theorem named_set_spec (p : Profile) : sealed.Profile.named p ⦃ r => r.val = namedSet p ⦄ := by
  unfold sealed.Profile.named namedSet; cases p.guards <;> simp
theorem naming_iff (p : Profile) : Naming p ↔ p.guards ≠ .None ∧ p.guards ≠ .All := by unfold Naming; cases p.guards <;> simp
theorem naming_of {S} (e : p.guards = .Signers S) : Naming p ∧ Guarded p ∧ namedSet p = S.val := ⟨⟨S, e⟩, by simp [Guarded, e], by simp [namedSet, e]⟩

/-! ## Levers -/
theorem pulls_eq (p : Profile) (x : U8) : levers.Profile.pulls p x = ok (decide (∃ i, x.val.testBit i ∧ Pulls p i)) := by
  simp only [levers.Profile.pulls, lift, bind_tc_ok, ok.injEq]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact ⟨i, hi.2, hi.1⟩
  · rintro ⟨i, a, b⟩ h
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_and, a, show p.levers.val.testBit i = true from b] at this
    simp at this
theorem pulls_spec (p : Profile) (x : U8) : levers.Profile.pulls p x ⦃ r => (r = true ↔ ∃ i, x.val.testBit i ∧ Pulls p i) ⦄ := by simp [pulls_eq]
theorem pulls_bit (p : Profile) {x : U8} {i : ℕ} (e : x.val = 2 ^ i) : levers.Profile.pulls p x = ok (decide (Pulls p i)) := by
  rw [pulls_eq, e]; simp [Nat.testBit_two_pow]
theorem pulls_shared (p : Profile) : levers.Profile.pulls p levers.SHARED = ok (decide (Pulls p 0)) := pulls_bit p (by simp [levers.SHARED])
theorem pulls_half (p : Profile) : levers.Profile.pulls p levers.HALF = ok (decide (Pulls p 1)) := pulls_bit p (by simp [levers.HALF])
theorem pulls_adders (p : Profile) : levers.Profile.pulls p levers.ADDERS = ok (decide (Pulls p 2)) := pulls_bit p (by simp [levers.ADDERS])
theorem pulls_cut (p : Profile) : levers.Profile.pulls p levers.CUT = ok (decide (Pulls p 3)) := pulls_bit p (by simp [levers.CUT])
theorem pulls_index (p : Profile) : levers.Profile.pulls p levers.INDEX = ok (decide (Pulls p 4)) := pulls_bit p (by simp [levers.INDEX])
theorem pulls_draws (p : Profile) : levers.Profile.pulls p levers.DRAWS = ok (decide (Redraws p)) := by
  have e : levers.DRAWS.val = 2 ^ 0 ||| 2 ^ 2 := by simp [levers.DRAWS, levers.SHARED, levers.ADDERS]
  rw [pulls_eq, e]
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, or_and_right, exists_or, exists_eq_left', Redraws]
  congr
theorem pulls_none (h : p.levers.val = 0) (i : ℕ) : ¬ Pulls p i := by unfold Pulls; rw [h]; simp
theorem levers_ne (i : ℕ) (h : Pulls p i) : p.levers.val ≠ 0 := fun e => pulls_none e i h

end Refine.Frazil.Proof
