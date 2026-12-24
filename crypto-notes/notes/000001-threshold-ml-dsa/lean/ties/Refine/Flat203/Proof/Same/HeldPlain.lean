-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.Keys
import Rust.FlatVerify203.Funs.StatementHeldPlain
/-! # Message representatives, challenges and addresses -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Aggregate.Oracle Refine.Flat aggregate_flat_verify_203
open Common (Bytes)
open Fips204 (real)

theorem seen_spec (s : Slice U64) (j : Usize) (hj : j.val < s.val.length) :
    statement.held.plain.seen s j ⦃ b => b = true ↔ ∃ i < j.val, s.val[i]! = s.val[j.val]! ⦄ := by
  unfold statement.held.plain.seen statement.held.plain.seen_loop
  refine Rust.range_loop _ j.val (fun n (b : Bool) => b = true ↔ ∃ i < n, s.val[i]! = s.val[j.val]!) _ _ _ rfl (by simp)
    (by simp) ?_ ?_
  · intro i it it' b hi e hI
    simp only [statement.held.plain.seen_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [Nat.exists_lt_succ_right, ← hI, getElem!_pos s.val i.val (by omega), getElem!_pos s.val j.val hj, ← hx, ← hy]
    simp
  · intro it b e hI
    simp only [statement.held.plain.seen_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem apart_spec (v : alloc.vec.Vec U64) : statement.held.plain.apart v ⦃ b => b = true ↔ v.val.Nodup ⦄ := by
  have nodup : v.val.Nodup ↔ ∀ j < v.val.length, ¬ ∃ i < j, v.val[i]! = v.val[j]! := by
    rw [List.nodup_iff_injective_getElem]
    refine ⟨fun h j hj ⟨i, hi, e⟩ => ?_, fun h a b e => ?_⟩
    · rw [getElem!_pos v.val j hj, getElem!_pos v.val i (hi.trans hj)] at e
      exact hi.ne (congrArg Fin.val (h (a₁ := ⟨i, hi.trans hj⟩) (a₂ := ⟨j, hj⟩) e))
    · have e' : v.val[a.val]! = v.val[b.val]! := by rw [getElem!_pos v.val a.val a.2, getElem!_pos v.val b.val b.2]; exact e
      rcases Nat.lt_trichotomy a.val b.val with c | c | c
      · exact (h _ b.2 ⟨_, c, e'⟩).elim
      · exact Fin.ext c
      · exact (h _ a.2 ⟨_, c, e'.symm⟩).elim
  rw [nodup]
  unfold statement.held.plain.apart statement.held.plain.apart_loop
  refine Rust.span_scan Rust.stepsSize _ (fun n => ∀ j < n, ¬ ∃ i < j, v.val[i]! = v.val[j]!) _ _ _ (by simp) ?_ ?_
  · intro j it it' _ hj e hI
    have hj : j.val < v.val.length := by simpa using hj
    simp only [statement.held.plain.apart_loop.body, e, bind_tc_ok]
    step with seen_spec v.deref j (by simpa using hj) as ⟨b, hb⟩
    rw [Rust.deref_val] at hb
    split
    · exact (spec_ok _).2 (.inr ⟨_, rfl, fun c => (by cases c), fun c => (c _ hj (hb.1 ‹_›)).elim⟩)
    · refine (spec_ok _).2 (.inl ⟨rfl, fun k h => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with c | rfl
      · exact hI k c
      · exact fun c => ‹¬ _› (hb.2 c)
  · intro it it' e hI
    simp only [statement.held.plain.apart_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun _ j hj => hI j (by simpa using hj), fun _ => rfl⟩

theorem challenge_spec (mu : Array U8 64#usize) (w1 : Array U8 768#usize) :
    statement.held.plain.challenge mu w1 ⦃ r => bytes r.val = real.h (bytes mu.val ++ bytes w1.val) 48 ⦄ := by
  unfold statement.held.plain.challenge
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step with Refine.Mldsa.shake256_spec as ⟨x, hx⟩
  step with Refine.Mldsa.with_spec x _ hx as ⟨x1, h1⟩
  step with Refine.Mldsa.with_spec x1 _ h1 as ⟨x2, h2⟩
  step with Refine.Mldsa.finish_spec x2 h2 as ⟨s, hs⟩
  step with Refine.Mldsa.squeeze_spec s _ hs as ⟨s', y, y1, y2, y3⟩
  have l : y.val.length = 48 := by simpa using y1
  have e : (Array.repeat 48#usize 0#u8).to_slice.val.length = 48 := by simp
  rw [e, Refine.Mldsa.read_h, List.nil_append] at y2
  simp only [Rust.to_slice_val] at y2
  rw [show (Array.from_slice (Array.repeat 48#usize 0#u8) y).val = y.val by simp [Array.from_slice, l]]
  exact y2

theorem challenges_spec {R : Type} (runner : run.Runner R) (r : R) (mu : Slice (Array U8 64#usize))
    (w1 : Slice (Array U8 768#usize)) (h : w1.length ≤ mu.length) :
    statement.held.plain.challenges runner r mu w1 ⦃ v => v.length = w1.length ∧ ∀ j < w1.length,
      bytes v.val[j]!.val = real.h (bytes mu.val[j]!.val ++ bytes w1.val[j]!.val) 48 ⦄ := by
  unfold statement.held.plain.challenges statement.held.plain.challenges_loop
  refine Rust.range_loop _ w1.val.length (fun n (v : alloc.vec.Vec (Array U8 48#usize)) => v.val.length = n ∧ ∀ j < n,
    bytes v.val[j]!.val = real.h (bytes mu.val[j]!.val ++ bytes w1.val[j]!.val) 48) _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨h1, h2⟩
    have := w1.property
    simp only [Slice.length] at h
    simp only [statement.held.plain.challenges_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with challenge_spec as ⟨c, hc⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, h1], fun j hj => ?_⟩
    rw [hw, getElem!_pos (v.val ++ [c]) j (by simp; omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [List.getElem_append_left (by omega), ← h2 j c, getElem!_pos v.val]
    · rw [List.getElem_append_right (by omega), getElem!_pos mu.val _ (by omega), getElem!_pos w1.val _ hi, ← ha, ← hb, ← hc]
      simp
  · intro it v e hI
    simp only [statement.held.plain.challenges_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem representatives_spec {R M : Type} (runner : run.Runner R) (r : R) (tx : statement.held.Texts M) (m : M)
    (text : ℕ → Bytes) (kept : keys.Held) (indices : Slice Usize)
    (h : ∀ i ∈ indices.val, i.val < kept.keys.length ∧ tx.of m i ⦃ s => bytes s.val = text i ⦄) :
    statement.held.plain.representatives runner tx r kept indices m ⦃ v => v.length = indices.length ∧
      ∀ j (hj : j < indices.val.length), ∃ key ∈ kept.keys.val[indices.val[j].val]?,
        bytes v.val[j]!.val = real.h (bytes key.tr.val ++ text indices.val[j]) 64 ⦄ := by
  unfold statement.held.plain.representatives statement.held.plain.representatives_loop
  refine Rust.range_loop _ indices.val.length (fun n (v : alloc.vec.Vec (Array U8 64#usize)) => v.val.length = n ∧
    ∀ j (hj : j < indices.val.length), j < n → ∃ key ∈ kept.keys.val[indices.val[j].val]?,
      bytes v.val[j]!.val = real.h (bytes key.tr.val ++ text indices.val[j]) 64) _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨h1, h2⟩
    have := indices.property
    simp only [statement.held.plain.representatives_loop.body, statement.held.plain.representative, keys.Held.impl.keys, e,
      bind_tc_ok, bind_assoc]
    step as ⟨a, ha⟩
    obtain ⟨a1, a2⟩ := h a (ha ▸ List.getElem_mem hi)
    have a1' : a.val < kept.keys.deref.val.length := by simpa using a1
    step as ⟨k, hk⟩
    step with a2 as ⟨s, hs⟩
    step with Refine.Mldsa.mu_internal_spec as ⟨c, hc⟩
    have hc : bytes c.val = real.h (bytes k.tr.val ++ bytes s.val) 64 := hc
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, h1], fun j hj hj' => ?_⟩
    rw [hw, getElem!_pos (v.val ++ [c]) j (by simp; omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with c | rfl
    · rw [List.getElem_append_left (by omega), ← getElem!_pos v.val j (by omega)]
      exact h2 j hj c
    · rw [List.getElem_append_right (by omega), ← ha]
      exact ⟨k, by simp [hk], by simpa [hs] using hc⟩
  · intro it v e hI
    simp only [statement.held.plain.representatives_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI.1, fun j hj => hI.2 j hj hj⟩

end Refine.Flat203.Code
