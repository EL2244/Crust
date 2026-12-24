import Refine.RimeEarned.Proof.Groups.Copies.Sample
/-! # A table at which the draws from given streams are good

A draw fails on ties alone, and the 3840 lanes of 2^19 draws leave out a value among the 2^36 that a threshold can take. -/
noncomputable section
namespace Refine.RimeEarned.Prime
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly)
open Basics Groups Signed
set_option linter.unusedSectionVars false
open Rime.Lemmas.Sampler (Blk)
set_option maxRecDepth 100000

/-- The table with no ladder, whose thresholds all have the high bits T. -/
def level (T : ℕ) : Blk := ⟨[], List.replicate 256 (T * 2 ^ 60 : ℕ), List.replicate 256 0⟩
def levelWidth (T : ℕ) : gauss.width.Width := ⟨0#usize, Array.repeat 12#usize 0#u8, 0#usize, 8388608#u32,
  .from ((List.range 104).map fun b => Array.repeat 64#usize (if (T * 2 ^ 60).testBit b then 15#u8 else 0#u8)) (by simp)⟩
theorem level_width {T : ℕ} (h : T < 2 ^ 36) : Gauss.WidthIs (levelWidth T) (level T) := by
  have e (c : ℕ) (hc : c < 256) : (level T).thr.getD c 0 = (T * 2 ^ 60 : ℕ) ∧ (level T).al.getD c 0 = 0 := by
    simp only [level, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hc, Option.getD_some, and_self]
  refine ⟨⟨Nat.zero_le _, fun l => Nat.zero_le _, fun c hc => ?_⟩, rfl, fun l hl => ?_, rfl, rfl, fun b hb c hc => ?_⟩
  · rw [(e c hc).1, (e c hc).2]; omega
  · rw [levelWidth, Gauss.repeat_at _ _ _ hl]; rfl
  · rw [Gauss.entryOf, (e c hc).1, (e c hc).2, Int.toNat_natCast, Nat.mul_zero, Nat.add_zero, levelWidth, Array.from_val,
      getElem!_pos _ b (by simpa using hb), List.getElem_map, List.getElem_range, Gauss.repeat_at _ _ _ (show c / 4 < 64 by omega)]
    have : c % 4 < 4 := by omega
    generalize c % 4 = r at this
    cases (T * 2 ^ 60).testBit b <;> interval_cases r <;> rfl
theorem untied (N : ℕ) (hN : N * (64 * 60) < 2 ^ 36) (X : ℕ → ℕ → ℕ → Bool) : ∃ T < 2 ^ 36, ∀ z < N, Gauss.fails 7 8 (X z) (level T) (level T) = false := by
  obtain ⟨T, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Finset.range N ×ˢ Finset.range 64 ×ˢ Finset.range 60).image fun x => Gauss.high 60 (X x.1 x.2.1) x.2.2) (t := Finset.range (2 ^ 36))
    (Finset.card_image_le.trans_lt (by rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range, Finset.card_range]; exact hN))
  refine ⟨T, Finset.mem_range.1 h1, fun z hz => List.any_eq_false.2 fun i hi => ?_⟩
  rw [List.filter_eq_nil_iff.2 fun g hg => ?_]
  · decide
  rw [ite_self, Gauss.tied, decide_eq_true_eq, level, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (Gauss.idx_lt ..),
    Option.getD_some, Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  intro e
  refine h2 (Finset.mem_image.2 ⟨(z, i, g), Finset.mem_product.2 ⟨Finset.mem_range.2 hz,
    Finset.mem_product.2 ⟨Finset.mem_range.2 (List.mem_range.1 hi), Finset.mem_range.2 (List.mem_range.1 hg)⟩⟩, ?_⟩)
  show Gauss.high (4 * (7 + 8)) (X z i) g = T
  omega
def levelShape (T : ℕ) : gauss.Shape := ⟨levelWidth T, levelWidth T, 7#usize, 8#usize⟩
theorem level_blocks (T : ℕ) : gauss.Shape.blocks (levelShape T) ⦃ n => n.val = 448 ⦄ := by
  unfold gauss.Shape.blocks levelShape
  step*
theorem level_sample {T : ℕ} (h : T < 2 ^ 36) (b : Slice Gauss.Block) (one two : Slice Gauss.Poly) (hb : b.val.length = 448)
    (h1 : one.val.length = 7) (h2 : two.val.length = 8) : gauss.Shape.sample (levelShape T) b one two ⦃ r =>
      r.1 = !Gauss.fails 7 8 (Gauss.bit 7 b.val) (level T) (level T) ∧ r.2.1.val.length = 7 ∧ r.2.2.val.length = 8 ⦄ := by
  have e1 : (levelShape T).l.val = 7 := rfl
  have e2 : (levelShape T).k.val = 8 := rfl
  unfold gauss.Shape.sample
  refine spec_bind (level_blocks T) fun n hn => ?_
  step
  step
  step
  refine spec_bind (Gauss.sample_core _ _ b one two _ _ 7 8 (level_width h) (level_width h) h1 h2 le_rfl hb (show _ + 4 * (7 * 0 + 8 * 0) ≤ _ by norm_num)) ?_
  rintro ⟨c, x, y⟩ ⟨e, l1, l2, -⟩
  dsimp only at e l1 l2
  simp only [Std.uncurry_apply_pair, spec_ok]
  exact ⟨by rw [← e]; cases c <;> rfl, l1, l2⟩
variable [rime_earned.Ext]
/-- For 2^19 streams there is a shape at which the draw from each is good. -/
theorem good_shape (f : ℕ → ℕ → Fin 256) : ∃ s, ∀ z < 2 ^ 19, ∀ d, Mldsa.Gives d (f z) 0 → ∀ out : Slice SignedPoly, out.val.length = 15 →
    groups.copies.sample s 7#usize d out ⦃ good r => good = true ∧ r.val.length = 15 ⦄ := by
  obtain ⟨T, hT, fine⟩ := untied (2 ^ 19) (by norm_num) fun z i p => decide (i < 64 ∧ p < 7616) && (f z (952 * i + p / 8)).val.testBit (p % 8)
  refine ⟨levelShape T, fun z hz d hd out ho => ?_⟩
  unfold groups.copies.sample
  refine spec_bind (level_blocks T) fun n hn => ?_
  refine spec_bind (rows_spec _ (fun _ => rfl) _ n) fun v0 l0 => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (blocks_loop hd _ v0 (by simp)) fun B ⟨B1, B2⟩ => ?_
  have l448 : v0.val.length = 448 := by rw [l0, hn]
  rw [l448] at B1 B2
  refine spec_bind (rows_spec _ (fun _ => rfl) _ 7#usize) fun v1 l1 => ?_
  step as ⟨i3, h3⟩
  refine spec_bind (rows_spec _ (fun _ => rfl) _ i3) fun v2 l2 => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (level_sample hT _ _ _ (by simpa using B1) l1 (by show v2.val.length = 8; simp at h3; omega)) ?_
  rintro ⟨good, one, two⟩ ⟨fl, d1, d2⟩
  simp only [deref_val] at fl d1 d2
  rw [bit_blocks B2, fine z hz] at fl
  have e7 : (7#usize).val = 7 := rfl
  step as ⟨s5, back, a1, a2, a3⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp only [Slice.length, deref_val, vec_mk_val] at *; omega)) fun s7 q7 => ?_
  have n1 : (back s7).val.length = 15 := by rw [a3]; simpa using ho
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨7#usize⟩ _ (by simp only [Slice.length]; omega)) ?_
  rintro ⟨s8, back'⟩ ⟨-, b2, b3⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp only [Slice.length, deref_val, vec_mk_val] at *; omega)) fun s10 q10 => ?_
  simp only [ct.open, bind_tc_ok, spec_ok]
  exact ⟨fl, by show (back' s10).val.length = 15; rw [b3]; simpa using n1⟩
end Refine.RimeEarned.Prime
