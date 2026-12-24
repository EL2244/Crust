import Refine.GlazeLasting.Proof.Argue.Tossed.Wanted.Code
/-! # The nodes that an opening sends -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (lone ups ups_le needed)

theorem wanted_length (l : List ℕ) (h : l.Pairwise (· < ·)) : (wanted 13 l).length = needed l 13 := by rw [wanted_eq l h, needed_eq]
theorem wanted_le (S : Sizes) (f : Fine S) (l : List ℕ) (h : l.length = S.positions ∧ l.Pairwise (· < ·) ∧ ∀ p ∈ l, p < 2 ^ 13) :
    (wanted 13 l).length ≤ S.mostNodes := by
  have e := needed_sum l 13
  have b : ∑ k ∈ range 13, (ups^[k + 1] l).length ≤ ∑ k ∈ range 13, min (2 ^ (13 - (k + 1))) S.positions :=
    sum_le_sum fun k hk => h.1 ▸ (level_le l h.2.1 h.2.2 (k + 1) (mem_range.1 hk)).1
  have c := (level_le l h.2.1 h.2.2 13 le_rfl).1
  have d : ∑ k ∈ range 13, min (2 ^ (13 - (k + 1))) S.positions + 1 = S.mostNodes + S.positions := by
    rcases f with rfl <;> decide +kernel
  rw [wanted_length l h.2.1]
  have := h.1
  omega
variable (v : Slice Usize) (h : v.length ≤ 64 ∧ (nats v.val).Pairwise (· < ·) ∧ ∀ p ∈ v.val, p.val < 2 ^ 13) (k : U32) (hk : k.val = 13)
include h hk
theorem wanted_spec : glaze_proof.hash.wanted v k ⦃ r => pairsOf r.val = wanted 13 (nats v.val) ⦄ := by
  unfold glaze_proof.hash.wanted glaze_proof.hash.wanted_loop
  step as ⟨p0, e0⟩
  have e0 : p0.val = v.val := by rw [e0]; rfl
  step as ⟨n, en⟩
  have vn : n.val = 13 := by rw [en, ← hk]; simp
  refine index_loop _ (fun j (x : alloc.vec.Vec Usize × alloc.vec.Vec (Usize × Usize)) => nats x.1.val = ups^[j] (nats v.val) ∧ Few x.1.val ∧
    x.2.val.length ≤ 64 * j ∧ pairsOf x.2.val = (List.range j).flatMap fun k => (missing (ups^[k] (nats v.val))).map (k, ·)) _ _ _ _ (by simp)
    ⟨by dsimp only; rw [e0]; rfl, by dsimp only; rw [e0]; exact ⟨h.1, fun p m => (h.2.2 p m).trans (by norm_num)⟩, by simp, rfl⟩ ?_ ?_
  · rintro j it it' ⟨p, o⟩ hj e ⟨h1, h2, h3, h4⟩
    dsimp only at *
    simp only [glaze_proof.hash.wanted_loop.body, e, bind_tc_ok]
    step with add_missing_spec p.deref (by simpa using h2) j o (by omega) as ⟨o1, a1, a2⟩
    step with parents_few p.deref (by simpa using h2) as ⟨p1, e1⟩
    rw [deref_val] at e1 a1
    exact ⟨(p1, o1), rfl, by rw [Function.iterate_succ_apply', e1, h1], h2.up e1, by dsimp only; omega,
      by rw [a1, h4, h1, List.range_succ, List.flatMap_append]; simp⟩
  · rintro it it' ⟨p, o⟩ e ⟨-, -, -, h4⟩
    simp only [glaze_proof.hash.wanted_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h4, vn, wanted_eq _ h.2.1]⟩
theorem nodes_needed_spec : glaze_proof.hash.nodes_needed v k ⦃ r => r.val = (wanted 13 (nats v.val)).length ⦄ := by
  unfold glaze_proof.hash.nodes_needed glaze_proof.hash.nodes_needed_loop
  have := @usize_big
  step as ⟨p0, e0⟩
  have e0 : p0.val = v.val := by rw [e0]; rfl
  refine span_loop steps32 _ (fun j (x : alloc.vec.Vec Usize × Usize) => nats x.1.val = ups^[j] (nats v.val) ∧
    x.2.val = needed (nats v.val) j ∧ x.2.val ≤ 64 * j ∧ Few x.1.val) _ _ _ _
    ⟨by dsimp only; rw [e0]; rfl, rfl, le_rfl, by dsimp only; rw [e0]; exact ⟨h.1, fun p m => (h.2.2 p m).trans (by norm_num)⟩⟩ ?_ ?_
  · rintro j it it' ⟨p, c⟩ - hj e ⟨h1, h2, h3, h4⟩
    dsimp only at *
    have sp : Few p.deref.val := by simpa using h4
    simp only [glaze_proof.hash.nodes_needed_loop.body, e, bind_tc_ok]
    step with alone_few _ sp as ⟨a, ha⟩
    have := (ups_le (nats p.val)).2.1
    have := h4.1
    rw [deref_val] at ha
    rw [nats_length] at *
    step as ⟨c1, hc⟩
    step with parents_few _ sp as ⟨p1, e1⟩
    rw [deref_val] at e1
    exact .inl ⟨(p1, c1), rfl, by rw [Function.iterate_succ_apply', e1, h1], by rw [needed, hc, h2, ha, h1], by dsimp only; omega, h4.up e1⟩
  · rintro it it' ⟨p, c⟩ e ⟨-, h2, -⟩
    simp only [glaze_proof.hash.nodes_needed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨c, rfl, by rw [wanted_length _ h.2.1, h2, hk]; simp⟩

end Refine.GlazeLasting.Argue.Tossed
