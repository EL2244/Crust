import Refine.MoulinMajorityFull.Proof.PlanMap
import Refine.MoulinMajorityFull.Proof.PlanSpec
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset moulin_majority_full

theorem cover_work_spec : plan.COVER_WORK ⦃ r => r.val = 2 ^ 22 ⦄ := by
  unfold plan.COVER_WORK
  have hw : (22#i32).val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> simp [e]
  step as ⟨r, hr⟩
  rw [hr]
  have : 2 ^ 22 < Usize.size := by
    rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
  exact Nat.mod_eq_of_lt this
theorem new_spec (G : Setup) (σ : ℕ → Party G) (n t tries : Usize) (h1 : 3 ≤ t.val) (h2 : t.val ≤ n.val) (h3 : n.val ≤ 128) :
    plan.Plan.new n t tries ⦃ o => ∃ P, o = some P ∧ Sound n.val t.val tries.val P ∧ selector σ P = {} ∧ P.bounded = false ⦄ := by
  unfold plan.Plan.new
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac), if_pos (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step with cover_work_spec as ⟨w, hw⟩
  refine ⟨_, rfl, ⟨⟨rfl, rfl, by rw [hj, hi], rfl, hw, by omega, h2, h3⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩ <;> simp [Indexed, Plain]
theorem new_refuses (n t tries : Usize) :
    plan.Plan.new n t tries ⦃ o => o.isSome → 3 ≤ t.val ∧ t.val ≤ n.val ∧ n.val ≤ 128 ⦄ := by
  unfold plan.Plan.new
  split_ifs with h1 h2 h3
  · step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with cover_work_spec as ⟨w, hw⟩
    exact fun _ => ⟨h1, h2, h3⟩
  all_goals simp
theorem signed_spec (G : Setup) (σ : ℕ → Party G) (n t tries : ℕ) (P : plan.Plan) (a : List (Party G)) (h : Sound n t tries P) :
    plan.Plan.signed P ⦃ P' => Sound n t tries P' ∧ selector σ P' a = { selector σ P a with failed := false } ∧ P'.bounded = P.bounded ⦄ := by
  unfold plan.Plan.signed
  exact (spec_ok _).2 ⟨⟨h.sizes, h.named, h.queue, h.suspects, h.pairs, h.matched, h.few⟩, rfl, rfl⟩
end Refine.MoulinMajorityFull.Plan
