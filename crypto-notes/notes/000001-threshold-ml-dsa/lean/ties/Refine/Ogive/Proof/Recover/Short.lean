import Refine.Ogive.Proof.Recover.Record
import Refine.Ogive.Proof.Sets.Signer
import Refine.Ogive.Proof.Score
/-! # The key check in Load -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}
open Keygen

theorem short_in_spec {x s} (h : Holds x s) (hf : s.g.τ.form = .three) (S : U16) (hS : s.g.τ.Serves S.val) : load.short_in x S ⦃ b =>
    (b = true ↔ ∀ m, has S.val s.i → has S.val m → m ≠ s.i → s.g.τ.row.Passes (s.triple S.val m)) ⦄ := by
  have t := h.terms
  unfold load.short_in load.short_in_loop
  refine spec_bind (last_spec t) fun n hn => span_loop steps16 _ (fun k (b : Bool) =>
    b = true ↔ ∀ m < k, has S.val s.i → has S.val m → m ≠ s.i → s.g.τ.row.Passes (s.triple S.val m)) _ _ _ _ ?_ ?_ ?_
  · exact iff_of_true rfl fun m hm _ q => absurd q.1 (by have : m < 1 := hm; omega)
  · intro m it it' b h1 h2 e hb
    simp only [load.short_in_loop.body, e, bind_tc_ok]
    have skip (q : ¬ (has S.val s.i ∧ has S.val m.val ∧ m.val ≠ s.i)) : b = true ↔ ∀ k < m.val + 1,
        has S.val s.i → has S.val k → k ≠ s.i → s.g.τ.row.Passes (s.triple S.val k) := by
      rw [hb, Nat.forall_lt_succ_right (n := m.val)]; tauto
    refine spec_bind (has_spec _ _) fun b0 e0 => ?_
    rw [h.party.1] at e0
    split
    swap
    · next c => exact (spec_ok _).2 (.inl ⟨_, rfl, skip fun q => c (e0.2 q.1)⟩)
    next c0 =>
    refine spec_bind (has_spec _ _) fun b1 e1 => ?_
    split
    swap
    · next c => exact (spec_ok _).2 (.inl ⟨_, rfl, skip fun q => c (e1.2 q.2.1)⟩)
    next c1 =>
    have ne : (m != x.i) = true ↔ m.val ≠ s.i := by rw [← h.party.1, bne_iff_ne, ne_eq, UScalar.eq_equiv]
    split
    swap
    · next c => exact (spec_ok _).2 (.inl ⟨_, rfl, skip fun q => c (ne.2 q.2.2)⟩)
    next c2 =>
    refine spec_bind (triple_spec h hf S m hS (e0.1 c0) (e1.1 c1) (ne.1 c2)) fun v hv =>
      spec_bind (passes_spec t.row (t.fit.three.1 hf) (hv.mono (by decide))) fun p hp => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    have := e0.1 c0; have := e1.1 c1; have := ne.1 c2
    rw [Bool.and_eq_true, hb, hp, Nat.forall_lt_succ_right (n := m.val)]; tauto
  · intro it it' b e hb
    simp only [load.short_in_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hb.trans ⟨fun q m a b => q m ?_ a b, fun q m _ => q m⟩⟩
    have := (hS.1.has b).2
    rw [hn]; omega
theorem short_spec {x s} (h : Holds x s) : load.short x ⦃ b => (b = true ↔ s.Checked) ⦄ := by
  have t := h.terms
  have := t.fit.N
  unfold load.short Signer.Checked
  refine spec_bind (row_three_spec t.row) fun b hb => ?_
  rw [← t.fit.three] at hb
  split
  swap
  · next c =>
    have c : s.g.τ.form ≠ .three := fun q => c (hb.2 q)
    refine spec_bind (scaled_spec h c) fun v hv => spec_mono (key_check_spec t.row (by_contra fun q => c (t.fit.three.2 q)) v hv.1) fun r hr => ?_
    rw [hr, hv.2.1, if_neg c]
  next c =>
  have c := hb.1 c
  rw [if_pos c]
  refine spec_bind (sets_spec _ _ (by rw [t.N]; omega)) fun all ha => ?_
  rw [t.N] at ha
  have serves (S : ℕ) : S ∈ nats all.val ↔ s.g.τ.Serves S := by
    rw [ha, List.mem_filter, List.mem_range, Terms.Serves, Terms.width, if_pos c]; simp [Within, c]
  unfold load.short_loop
  refine spec_mono (all_loop _ (fun a => ∀ m, has (nats all.val)[a]! s.i → has (nats all.val)[a]! m → m ≠ s.i →
    s.g.τ.row.Passes (s.triple (nats all.val)[a]! m)) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro a it it' b _ ha e
    have ha : a.val < (nats all.val).length := by simpa using ha
    simp only [load.short_loop.body, e, bind_tc_ok]
    refine spec_bind (nats_vec rfl a ha) fun S hS => spec_bind (short_in_spec h c S ((serves _).1 (hS ▸ List.getElem_mem _))) fun p hp =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hp, hS, getElem!_pos (nats all.val) _ ha]
  · intro it it' b e
    simp only [load.short_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [hr]
    refine ⟨fun q S m hS => ?_, fun q => ⟨rfl, fun a _ ha m => ?_⟩⟩
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((serves S).2 hS)
      rw [← getElem!_pos (nats all.val) _ ha]
      exact q.2 a (by simp) (by simpa using ha) m
    · have ha : a < (nats all.val).length := by simpa using ha
      rw [getElem!_pos (nats all.val) _ ha]
      exact q _ m ((serves _).1 (List.getElem_mem _))
end Refine.Ogive
