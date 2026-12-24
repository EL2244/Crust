import Refine.Nunatak.Proof.Signer.Views
import Refine.Nunatak.Proof.Party.Defs
/-! # The loops of the signer's adder -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open Aeneas.Std.WP ControlFlow nunatak.engine
open nunatak.adder (Planes)

/-- A loop that appends copies of the first n vectors of v. -/
theorem copy_loop (body : Span × alloc.vec.Vec (alloc.vec.Vec U8) → Result (ControlFlow (Span × alloc.vec.Vec (alloc.vec.Vec U8))
    (alloc.vec.Vec (alloc.vec.Vec U8)))) (v all : alloc.vec.Vec (alloc.vec.Vec U8)) (n : Usize)
    (hb : ∀ it s, body (it, s) = Signer.fresh_roundings_loop.body v it s) (hn : n.val ≤ v.val.length)
    (room : all.val.length + n.val < 2 ^ 20) : loop body (⟨0#usize, n⟩, all) ⦃ r => r.val = all.val ++ v.val.take n.val ⦄ := by
  have := usize_big
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8)) => z.val = all.val ++ v.val.take k) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro k it it' z hk e h
    simp only [hb, Signer.fresh_roundings_loop.body, e, bind_tc_ok]
    step as ⟨u, eu⟩
    rw [vec_clone, bind_tc_ok]
    step as ⟨w, ew⟩
    · rw [h]; simp; omega
    exact ⟨_, rfl, by rw [ew, h, eu, List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp⟩
  · intro it it' z e h
    simp only [hb, Signer.fresh_roundings_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem cast_byte (a : U32) (h : a.val < 256) : (UScalar.cast .U8 a).val = a.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem nonce_words : nunatak.params.NONCE_LEN.val = 1280 := by unfold nunatak.params.NONCE_LEN; rfl
theorem commit_words : nunatak.params.COMMIT_LEN.val = 1536 := by unfold nunatak.params.COMMIT_LEN; rfl
/-- Item j of a list of small values, as bytes. -/
def Cut (values : List U32) (n j : ℕ) (g : alloc.vec.Vec U8) : Prop :=
  g.val.length = n ∧ ∀ i < n, (g.val[i]!).val = (values[j * n + i]!).val
theorem w1_of_spec (values : Slice U32) (t : Usize) (h : (t.val + 1) * 1536 ≤ values.val.length)
    (small : ∀ c < values.val.length, (values.val[c]!).val < 256) : w1_of values t ⦃ g => Cut values.val 1536 t.val g ⦄ := by
  have n := commit_words
  have := values.property
  unfold w1_of w1_of_loop
  step with zeros core.clone.CloneU8 (fun _ => rfl) as ⟨z, ez⟩
  refine spec_mono (vec_fill _ id id (fun i y => y.val = (values.val[t.val * 1536 + i]!).val) _ _ z (by simp)
    (by simp [ez]) ?_ ?_) ?_
  · intro i it it' y _ hi e hl _
    simp only [w1_of_loop.body, e, bind_tc_ok, id, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨a, ea⟩
    rw [n] at ea
    step as ⟨b, eb⟩
    rw [ea] at eb
    step with slice_read as ⟨u, eu⟩
    step with vec_write as ⟨old, back, _, hb⟩
    simp only [Std.lift, bind_tc_ok, spec_ok]
    refine ⟨UScalar.cast .U8 u, _, ?_, hb _, rfl⟩
    rw [cast_byte _ (by rw [eu]; exact small _ (by omega)), eu, eb]
  · intro it it' y e
    simp only [w1_of_loop.body, e, bind_tc_ok, id]
    exact (spec_ok _).2 rfl
  · rintro _ ⟨y, rfl, a, b, -⟩
    exact ⟨a.trans (by rw [ez, List.length_replicate, n]), fun i hi => b i (by simp) (by omega)⟩
theorem g_of_spec (values : alloc.vec.Vec U32) (t : Usize) (z : alloc.vec.Vec U8) (ez : z.val.length = 1280)
    (h : (t.val + 1) * 1280 ≤ values.val.length) (small : ∀ c < values.val.length, (values.val[c]!).val < 256) :
    Signer.roundings_loop1_loop0 ⟨0#usize, nunatak.params.NONCE_LEN⟩ values t z ⦃ g => Cut values.val 1280 t.val g ⦄ := by
  have n := nonce_words
  have := values.property
  unfold Signer.roundings_loop1_loop0
  refine spec_mono (vec_fill _ id id (fun i y => y.val = (values.val[t.val * 1280 + i]!).val) _ _ z (by simp)
    (by simp [ez, n]) ?_ ?_) ?_
  · intro i it it' y _ hi e hl _
    simp only [Signer.roundings_loop1_loop0.body, e, bind_tc_ok, id, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    step as ⟨a, ea⟩
    rw [n] at ea
    step as ⟨b, eb⟩
    rw [ea] at eb
    step with vec_read as ⟨u, eu⟩
    step with vec_write as ⟨old, back, _, hb⟩
    simp only [Std.lift, bind_tc_ok, spec_ok]
    refine ⟨UScalar.cast .U8 u, _, ?_, hb _, rfl⟩
    rw [cast_byte _ (by rw [eu]; exact small _ (by omega)), eu, eb]
  · intro it it' y e
    simp only [Signer.roundings_loop1_loop0.body, e, bind_tc_ok, id]
    exact (spec_ok _).2 rfl
  · rintro _ ⟨y, rfl, a, b, -⟩
    exact ⟨by simp [a, ez], fun i hi => b i (by simp) (by omega)⟩
/-- The list holds the first k items. -/
def Cuts (values : List U32) (n k : ℕ) (all : List (alloc.vec.Vec U8)) : Prop :=
  all.length = k ∧ ∀ j, ∀ g ∈ all[j]?, Cut values n j g
theorem Cuts.push {values n k all g} (h : Cuts values n k all) (c : Cut values n k g) : Cuts values n (k + 1) (all ++ [g]) := by
  refine ⟨by simp [h.1], fun j y hy => ?_⟩
  by_cases l : j < all.length
  · exact h.2 j y (by rwa [List.getElem?_append_left l] at hy)
  · have := (List.getElem?_eq_some_iff.1 hy).1
    obtain rfl : j = k := by simp at this; have := h.1; omega
    obtain rfl : g = y := by simpa [← h.1] using hy
    exact c
theorem masked_of_spec (values : Slice U32) (count : Usize) (h : count.val * 1536 ≤ values.val.length) (hc : count.val ≤ 64)
    (small : ∀ c < values.val.length, (values.val[c]!).val < 256) :
    masked_of values count ⦃ w => Cuts values.val 1536 count.val w.val ⦄ := by
  have := usize_big
  unfold masked_of masked_of_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8)) => Cuts values.val 1536 k z.val) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · intro k it it' z hk e i
    simp only [masked_of_loop.body, e, bind_tc_ok]
    step with w1_of_spec values k ((Nat.mul_le_mul_right _ hk).trans h) small as ⟨g, eg⟩
    have := i.1
    step as ⟨w, ew⟩
    exact ⟨_, rfl, ew ▸ i.push eg⟩
  · intro it it' z e i
    simp only [masked_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, i⟩
theorem fresh_loop_spec (values : alloc.vec.Vec U32) (count : Usize) (h : count.val * 1280 ≤ values.val.length)
    (hc : count.val ≤ 64) (small : ∀ c < values.val.length, (values.val[c]!).val < 256) :
    Signer.roundings_loop1 ⟨0#usize, count⟩ (alloc.vec.Vec.new _) values ⦃ w => Cuts values.val 1280 count.val w.val ⦄ := by
  have := usize_big
  unfold Signer.roundings_loop1
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8)) => Cuts values.val 1280 k z.val) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · intro k it it' z hk e i
    simp only [Signer.roundings_loop1.body, e, bind_tc_ok]
    step with zeros core.clone.CloneU8 (fun _ => rfl) as ⟨y, ey⟩
    step with g_of_spec values k y (by rw [ey, List.length_replicate, nonce_words]) ((Nat.mul_le_mul_right _ hk).trans h) small as ⟨g, eg⟩
    have := i.1
    step as ⟨w, ew⟩
    exact ⟨_, rfl, ew ▸ i.push eg⟩
  · intro it it' z e i
    simp only [Signer.roundings_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, i⟩
/-- The words of a half, from their bytes. -/
theorem words_loop (body : Span × alloc.vec.Vec U64 → Result (ControlFlow (Span × alloc.vec.Vec U64) (alloc.vec.Vec U64)))
    (y : Slice U8) (n : Usize) (z : alloc.vec.Vec U64) (hb : ∀ it s, body (it, s) = Signer.read_half_loop0.body y it s)
    (hz : z.val.length = n.val) (hy : y.val.length = 8 * n.val) : loop body (⟨0#usize, n⟩, z) ⦃ v => v.val.length = n.val ∧
      ∀ w < n.val, (v.val[w]!).val = number (((bytes y.val).drop (8 * w)).take 8) ⦄ := by
  have := y.property
  refine spec_mono (vec_fill _ id id (fun w u => u.val = number (((bytes y.val).drop (8 * w)).take 8)) _ _ z (by simp)
    (by omega) ?_ ?_) ?_
  · intro i it it' v _ hi e hl _
    simp only [hb, Signer.read_half_loop0.body, e, bind_tc_ok, id, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨u, back, eu, eb⟩
    step as ⟨a, ea⟩
    step as ⟨a', ea'⟩
    step as ⟨p1, ep⟩
    step as ⟨w, ew, lw⟩
    step as ⟨u', eu'⟩
    step with from_le8 as ⟨q, eq⟩
    have eq' : le 8 q.val = ((bytes y.val).drop (8 * i.val)).take 8 := by
      rw [eq, eb, Array.from_slice_val _ _ (by rw [eu']; simp at lw ⊢; omega), eu', ew, ← bytes_drop, ← bytes_take,
        List.slice, ep, ea', ea, Nat.add_sub_cancel_left]
    step with vec_write as ⟨old, back', _, hb⟩
    exact ⟨_, _, by rw [← eq', number_le, Nat.mod_eq_of_lt (show q.val < 256 ^ 8 from q.hBounds)], hb _, rfl⟩
  · intro it it' v e
    simp only [hb, Signer.read_half_loop0.body, e, bind_tc_ok, id]
    exact (spec_ok _).2 rfl
  · rintro _ ⟨v, rfl, a, b, -⟩
    exact ⟨a.trans hz, fun i hi => b i (by simp) hi⟩
theorem record_loop_spec (half : Slice U64) (planes : Planes) (j : Usize) {n words : ℕ} (s : Shaped planes n words) (hj : j.val < n)
    (hl : half.val.length = words) : Signer.record_loop ⟨0#usize, half.len⟩ half planes j ⦃ q => Shaped q n words ∧
      ∀ p, ∀ c < 64 * words, bitAt q p c = if p = j.val then laneAt half.val c else bitAt planes p c ⦄ := by
  unfold Signer.record_loop
  refine index_loop _ (fun k (q : Planes) => Shaped q n words ∧ ∀ p, ∀ w < words,
    wd q p w = if p = j.val ∧ w < k then half.val[w]! else wd planes p w) _ _ _ _ (by simp) ⟨s, by simp⟩ ?_ ?_
  · intro k it it' q hk e i
    have hk' : k.val < words := by simpa [hl] using hk
    simp only [Signer.record_loop.body, e, bind_tc_ok]
    step with slice_read as ⟨u, eu⟩
    step with planes_set_spec i.1 j k u hj hk' as ⟨q', a, b⟩
    refine ⟨_, rfl, a, fun p w hw => ?_⟩
    rw [b p w hw, i.2 p w hw]
    by_cases x₁ : p = j.val
    · by_cases x₂ : w = k.val
      · simp [x₁, x₂, eu]
      · simp only [x₁, x₂, true_and, if_false]; exact if_congr (by omega) rfl rfl
    · simp [x₁]
  · intro it it' q e i
    simp only [Signer.record_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, i.1, fun p c hc => ?_⟩
    have : c / 64 < words := by omega
    rw [bitAt_wd, i.2 p _ this]
    by_cases x₁ : p = j.val
    · rw [if_pos ⟨x₁, by simpa [hl] using this⟩, if_pos x₁]; rfl
    · rw [if_neg (by simp [x₁]), if_neg x₁]; rfl

end Refine.Nunatak.Engine.Exchange
