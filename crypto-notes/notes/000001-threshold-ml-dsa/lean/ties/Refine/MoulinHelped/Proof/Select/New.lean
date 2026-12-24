import Refine.MoulinHelped.Proof.Select.Map
open MoulinHelped
/-! # new and signed -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset

theorem cover_work_spec : select.COVER_WORK ⦃ r => r.val = 2 ^ 22 ⦄ := by
  unfold select.COVER_WORK
  have hw : (22#i32).val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> simp [e]
  step as ⟨r, hr⟩
  rw [hr]
  have : 2 ^ 22 < Usize.size := by
    rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
  exact Nat.mod_eq_of_lt this
/-- new gives the empty state. -/
theorem with_spec (G : Setup) (σ : ℕ → Party G) (n t f attempts : Usize) (h1 : 1 ≤ t.val) (h2 : t.val ≤ n.val) (h3 : n.val ≤ 128)
    (h4 : 2 * f.val + 1 ≤ t.val) :
    select.Selector.with n t f attempts ⦃ P => Sound n.val t.val f.val attempts.val P ∧ planner σ P = {} ∧ P.bounded = false ⦄ := by
  unfold select.Selector.with
  step
  step
  step
  step with cover_work_spec as ⟨w, hw⟩
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, hw, h1, h2, h3, h4⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> simp [Indexed, Plain]
theorem signed_spec (G : Setup) (σ : ℕ → Party G) (n t f attempts : ℕ) (P : select.Selector) (a : List (Party G)) (h : Sound n t f attempts P) :
    select.Selector.signed P ⦃ P' => Sound n t f attempts P' ∧ planner σ P' a = { planner σ P a with failed := false } ∧ P'.bounded = P.bounded ⦄ := by
  unfold select.Selector.signed
  exact (spec_ok _).2 ⟨⟨h.sizes, h.named, h.queue, h.suspects, h.pairs, h.matched, h.few⟩, rfl, rfl⟩
end Refine.Helped.Plan
