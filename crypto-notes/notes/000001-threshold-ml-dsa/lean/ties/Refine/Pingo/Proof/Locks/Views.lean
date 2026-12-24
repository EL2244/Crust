import Refine.Pingo.Statement.Relation
import Refine.Pingo.Proof.Fold
import Refine.Glaze.Proof.Draw.Stream
/-! # The list and the view -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Fed fed_labelled fed_string fed_finish)

theorem absorb_spec {l} (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) (n : ℕ) :
    ∀ (y) (i : Usize) (ps), i.val + n = x.val.length → Fed y l ps → hash.absorb y x i ⦃ z => Fed z l (ps ++ (parts x.val).drop i.val) ⦄ := by
  induction n with
  | zero =>
    intro y i ps hi h
    rw [hash.absorb]
    rw [if_neg (by scalar_tac), List.drop_eq_nil_of_le (by simp [parts]; omega)]
    simpa using h
  | succ n ih =>
    intro y i ps hi h
    have hlt : i.val < x.val.length := by omega
    rw [hash.absorb]
    rw [if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step
    step with fed_string h s (by rw [hs]; exact hx _ (List.getElem_mem hlt)) as ⟨y1, h1⟩
    step as ⟨j, hj⟩
    refine spec_mono (ih y1 j _ (by omega) h1) fun z hz => ?_
    rw [List.drop_eq_getElem_cons (by simpa [parts] using hlt)]
    simpa [parts, hs, hj] using hz
theorem absorb_all_spec {l y ps} (h : Fed y l ps) (x : Slice (alloc.vec.Vec U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) :
    hash.absorb_all y x ⦃ z => Fed z l (ps ++ owned x.val) ⦄ := by
  unfold hash.absorb_all hash.absorb_all_loop
  refine index_loop _ (fun k z => Fed z l (ps ++ owned (x.val.take k))) _ _ _ _ (by simp) (by simpa [owned] using h) ?_ ?_
  · intro i it it' z hi e hz
    have hi : i.val < x.val.length := by simpa using hi
    simp only [hash.absorb_all_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step with fed_string hz (alloc.vec.Vec.deref v) (by simpa using hx v (hv ▸ List.getElem_mem hi)) as ⟨z1, h1⟩
    refine ⟨_, rfl, ?_⟩
    have e2 : ps ++ owned (x.val.take (i.val + 1)) = ps ++ owned (x.val.take i.val) ++ [bytes (alloc.vec.Vec.deref v).val] := by
      rw [List.take_succ_eq_append_getElem hi, owned, List.map_append, ← List.append_assoc, hv]; simp [owned]
    rw [e2]; exact h1
  · intro it it' z e hz
    simp only [hash.absorb_all_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at hz
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
theorem xof_two_spec {s l} (h : Named s l) (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) (y : Slice (alloc.vec.Vec U8))
    (hy : ∀ b ∈ y.val, b.length < 2 ^ 61) : hash.xof_two s x y ⦃ r => Gives r (stream cshake l (parts x.val ++ owned y.val)) 0 ⦄ := by
  unfold hash.xof_two
  have e : core.str.Str.as_bytes s ⦃ r => bytes r.val = label l ⦄ := (spec_ok _).2 h.1
  step with e as ⟨t, ht⟩
  step with fed_labelled l t ht h.2.1 (h.2.2.trans (by norm_num)) as ⟨z, hz⟩
  step with absorb_spec x hx x.val.length z 0#usize [] (by simp) hz as ⟨z1, h1⟩
  step with absorb_all_spec h1 y hy as ⟨z2, h2⟩
  simpa using fed_finish h2

theorem list_spec (x : Digest) (l : Slice (alloc.vec.Vec U8)) (hl : ∀ v ∈ l.val, v.length < 2 ^ 56) :
    names.list x l ⦃ r => bytes r.val = digest cshake "pingo/list" (bytes x.val :: owned l.val) ⦄ := by
  unfold names.list
  simp only [lift, bind_tc_ok]
  step with xof_two_spec (named "pingo/list" (by simp)) (Array.make 1#usize [x.to_slice]).to_slice (by simp) l (fun v hv => (hl v hv).trans (by norm_num)) as ⟨s, hs⟩
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, u, h1, h2, h3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at h1 h2
  rw [back_val _ _ h1, h2]
  simp [digest, parts]

theorem view_spec (x : Digest) (l : Slice (alloc.vec.Vec U8)) (hl : ∀ v ∈ l.val, v.length < 2 ^ 56) (c : Slice U8) (hc : Short c) :
    names.view x c l ⦃ vw γ => let a := folds l.length (.view (bytes x.val :: bytes c.val :: owned l.val))
      dig vw = a.1 ∧ Holds γ.val (List.ofFn a.2) ⦄ := by
  unfold names.view
  simp only [lift, bind_tc_ok]
  step with xof_two_spec (named "pingo/view" (by simp)) (Array.make 2#usize [x.to_slice, c]).to_slice (by simpa using hc.trans (show 2 ^ 56 < 2 ^ 61 by norm_num)) l
    (fun v hv => (hl v hv).trans (by norm_num)) as ⟨s, hs⟩
  have e : parts (Array.make 2#usize [x.to_slice, c]).to_slice.val ++ owned l.val = bytes x.val :: bytes c.val :: owned l.val := by simp [parts]
  rw [e] at hs
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, u, h1, h2, h3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at h1 h2 h3
  simp only [folds]
  generalize stream cshake "pingo/view" (bytes x.val :: bytes c.val :: owned l.val) = f at *
  have w : names.view_loop ⟨0#usize, l.len⟩ t (alloc.vec.Vec.with_capacity field.Fe l.len) ⦃ γ =>
      Holds γ.val ((List.range l.length).map fun p => drawF f (64 + 32 * p)) ⦄ := by
    unfold names.view_loop
    refine index_loop _ (fun k (y : mldsa.keccak.Stream × alloc.vec.Vec field.Fe) => Gives y.1 f (64 + 32 * k) ∧
      Holds y.2.val ((List.range k).map fun p => drawF f (64 + 32 * p))) _ _ _ _ (by simp) ⟨by simpa using h3, ⟨by simp, rfl⟩⟩ ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi e ⟨g1, g2⟩
      have hi : i.val < l.val.length := by simpa using hi
      have := l.property
      have bl : b.val.length = i.val := by simpa using g2.length
      simp only [names.view_loop.body, e, bind_tc_ok]
      step with field_spec a g1 as ⟨y, a', y1, y2⟩
      step as ⟨b', hb⟩
      exact ⟨_, rfl, by rwa [Nat.mul_succ, ← Nat.add_assoc], by rw [hb, List.range_succ, List.map_append]; exact g2.snoc y1⟩
    · rintro it it' ⟨a, b⟩ e ⟨-, g2⟩
      simp only [names.view_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g2⟩
  step with w as ⟨γ, hγ⟩
  refine ⟨?_, ?_⟩
  · simp only [dig, fixed]
    rw [back_val _ _ h1, h2]
  · rwa [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map] at *

theorem views : Views := fun _ x l hl => ⟨list_spec x l hl, view_spec x l hl⟩

end Refine.Pingo
