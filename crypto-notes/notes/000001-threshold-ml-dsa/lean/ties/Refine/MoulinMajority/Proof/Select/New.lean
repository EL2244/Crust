import Refine.MoulinMajority.Proof.Select.Map
open MoulinMajority
/-! # new and signed -/
noncomputable section
namespace Refine.Moulin.Plan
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
theorem new_spec (G : Setup) (σ : ℕ → Party G) (n t attempts : Usize) (h1 : 1 ≤ t.val) (h2 : t.val ≤ n.val) (h3 : n.val ≤ 128) :
    select.Selector.new n t attempts ⦃ P => Sound n.val t.val attempts.val P ∧ planner σ P = {} ∧ P.bounded = false ⦄ := by
  unfold select.Selector.new select.Selector.with
  refine spec_bind (Pₘ := fun i : Usize => i.val = t.val - 1) ?_ fun i hi => ?_
  · simp only [lift, spec_ok, core.num.Usize.saturating_sub, UScalar.saturating_sub]
    rw [Nat.zero_max]; exact usize_mk_val _ (by scalar_tac)
  step as ⟨j, hj⟩
  step
  step
  step
  step with cover_work_spec as ⟨w, hw⟩
  refine ⟨⟨⟨rfl, rfl, by rw [hj, hi], rfl, hw, h1, h2, h3⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> simp [Indexed, Plain]
theorem signed_spec (G : Setup) (σ : ℕ → Party G) (n t attempts : ℕ) (P : select.Selector) (a : List (Party G)) (h : Sound n t attempts P) :
    select.Selector.signed P ⦃ P' => Sound n t attempts P' ∧ planner σ P' a = { planner σ P a with failed := false } ∧ P'.bounded = P.bounded ⦄ := by
  unfold select.Selector.signed
  exact (spec_ok _).2 ⟨⟨h.sizes, h.named, h.queue, h.suspects, h.pairs, h.matched, h.few⟩, rfl, rfl⟩
end Refine.Moulin.Plan
