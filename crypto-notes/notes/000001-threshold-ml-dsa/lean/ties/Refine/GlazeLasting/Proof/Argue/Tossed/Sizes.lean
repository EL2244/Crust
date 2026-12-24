import Refine.GlazeJoined.Proof.Sizes
import Refine.GlazeLasting.Proof.Argue.Tossed.Defs
import Rust.Std.Spec
/-! # The sizes that a layout gives -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

theorem Fine.small {S : Sizes} (f : Fine S) : 48 ≤ S.hash ∧ S.hash ≤ 64 ∧ 81 ≤ S.rows ∧ S.rows ≤ 84 ∧ 2 ≤ S.layers ∧ S.layers ≤ 3 ∧
    5 ≤ S.points ∧ S.points ≤ 6 ∧ S.mixes = S.points ∧ 11 ≤ S.positions ∧ S.positions ≤ 26 ∧ S.tests ≤ 19 ∧ S.wide = 4 ∧
    S.columns ≤ 105 ∧ S.across ≤ 37 ∧ S.mostNodes ≤ 256 ∧ S.fixedBits ≤ 200000 := by
  rcases f with rfl <;> decide
section
variable {p : form.Params} {S : Sizes} (f : Fine S) (h : SizesAre p S)
include f h
theorem layer_spec : p.layer ⦃ r => r.val = S.layer ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.width; have := h.points; have := usize_big
  unfold form.Params.layer Sizes.layer
  step*
theorem degree_spec : p.degree ⦃ r => r.val = S.degree ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.width; have := usize_big
  unfold form.Params.degree
  step with layer_spec f h as ⟨i, hi⟩
  unfold Sizes.degree; unfold Sizes.layer at *
  step*
theorem mask_columns_spec : p.mask_columns ⦃ r => r.val = S.wide ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.width; have := h.points; have := usize_big
  unfold form.Params.mask_columns
  step with degree_spec f h as ⟨i, hi⟩
  unfold Sizes.degree Sizes.layer at hi
  step*
  rw [r_post, s13, h.width]; omega
theorem columns_spec : p.columns ⦃ r => r.val = S.columns ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.rows; have := h.mixes; have := usize_big
  unfold form.Params.columns Sizes.columns
  step as ⟨i, hi⟩
  step with mask_columns_spec f h as ⟨j, hj⟩
  have e : p.combinations.val * j.val = S.mixes * 4 := by rw [h.mixes, hj, s13]
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  rw [s13]; omega
theorem test_length_spec : p.test_length ⦃ r => r.val = S.span ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.layers; have := h.positions; have := usize_big
  unfold form.Params.test_length Sizes.span
  step with columns_spec f h as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have e : j.val = S.across := by rw [hj, hi, h.layers]; rfl
  step*
theorem cap_bytes_spec : p.cap_bytes ⦃ r => r.val = 256 * S.hash ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.leaves; have := h.hash; have := usize_big
  unfold form.Params.cap_bytes
  step as ⟨i, hi⟩
  have e : i.val = 8 := by omega
  have : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with a | a <;> omega
  have : 2 ^ 32 ≤ Usize.size := by rw [Usize.size]; rcases System.Platform.numBits_eq with a | a <;> simp [Usize.numBits, a]
  step as ⟨j, hj⟩
  rw [hj, e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
theorem most_nodes_spec : p.most_nodes ⦃ r => r.val = S.mostNodes ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have hp := h.positions; have hl := h.leaves; have := usize_big
  unfold form.Params.most_nodes form.Params.most_nodes_loop
  refine loop.spec_decr_nat (fun x => 13 - x.2.2.val) (fun x => x.2.2.val ≤ 13 ∧ x.2.1.val = min (2 ^ x.2.2.val) S.positions ∧
    x.1.val = ∑ d ∈ range x.2.2.val, (2 * min (2 ^ d) S.positions - min (2 ^ (d + 1)) S.positions) ∧ x.1.val ≤ 52 * x.2.2.val) _ _ _ ?_
    ⟨by simp, by simp; omega, by simp, by simp⟩
  rintro ⟨c, a, d⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold form.Params.most_nodes_loop.body
  split
  · have hd : d.val < 13 := by scalar_tac
    have a1 : a.val ≤ 26 := by omega
    have e : min (2 ^ (d.val + 1)) S.positions = min (2 * a.val) S.positions := by rw [h2, pow_succ]; omega
    step as ⟨i, hi⟩
    have : (if i < p.positions then 2#usize * a else ok p.positions : Result Usize) ⦃ r => r.val = min (2 * a.val) S.positions ⦄ := by
      split <;> step*
    step with this as ⟨here, hh⟩
    step*
    refine ⟨by scalar_tac, by rw [depth1_post, e]; omega, ?_, by omega, by omega⟩
    rw [depth1_post, sum_range_succ, ← h3, e, ← h2]; omega
  · have : d.val = 13 := by scalar_tac
    simp only [spec_ok]; rw [h3, this]; rfl
theorem fixed_bits_spec : p.fixed_bits ⦃ r => r.val = S.fixedBits ⦄ := by
  have := usize_big
  have h1 := h.hash; have h2 := h.width; have h3 := h.layers; have h4 := h.points; have h5 := h.mixes; have h6 := h.positions; have h7 := h.tests
  have c := columns_spec f h; have t := test_length_spec f h; have d := degree_spec f h
  unfold form.Params.fixed_bits
  rcases f with rfl <;>
  · simp only [tossed, Sizes.columns, Sizes.span, Sizes.across, Sizes.degree, Sizes.layer, Sizes.wide, Sizes.fixedBits] at *
    step with c as ⟨i, hi⟩
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; rw [h3, h6] at e2
    step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; step as ⟨i6, e6⟩; rw [h6, h3] at e5; rw [h4, e3, e1, e2, hi, h5] at e4; rw [e5, h2] at e6
    step with t as ⟨j, hj⟩
    step as ⟨i7, e7⟩; rw [h7, hj] at e7
    step as ⟨i8, e8⟩; step as ⟨i9, e9⟩
    step with d as ⟨k, hk⟩
    step as ⟨i10, e10⟩; rw [h5, hk] at e10
    step*
end
end Refine.GlazeLasting.Argue.Tossed
