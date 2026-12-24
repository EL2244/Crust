import Refine.Ogive.Abs
import Rust.Std.Spec
import Refine.Gauss.Main
import Refine.AllLive.Proof.Piece
/-! # Reading and writing vectors, and the range of the sampler -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar ogive Finset ControlFlow
set_option linter.unusedSectionVars false
open Common hiding fixed
open Refine.Mldsa (Poly AllRed)
open AllLive.Tie (word fqs)
open Rime.Lemmas.Sampler (blk bound sampleVec value)
namespace Fx
theorem vec_write {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i
      ⦃ a back => a = v.val[i.val]! ∧ ∀ b, (back b).val = v.val.set i.val b ⦄ := by
  step as ⟨a, back, e, e'⟩
  exact ⟨by rw [e, getElem!_pos], fun b => by simp [e']⟩
theorem slice_write {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ a back => a = v.val[i.val]! ∧ ∀ b, (back b).val = v.val.set i.val b ⦄ := by
  step as ⟨a, back, e, e'⟩
  exact ⟨by rw [e, getElem!_pos], fun b => by simp [e']⟩
theorem rows_spec {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) {N : Usize} (a : Array T N) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N inst) a n ⦃ v => v.val.length = n.val ⦄ := by
  obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact spec_mono (alloc.vec.from_elem_spec _ a n (by rw [← e'] at e; exact e)) fun v hv => hv.2
theorem list_set {T : Type} [Inhabited T] (v : List T) (i j : ℕ) (b : T) (h : i < v.length) :
    (v.set i b)[j]! = if j = i then b else v[j]! := by
  split_ifs with c
  · subst c; simp_lists
  · simp_lists
theorem entry_fqs {n : ℕ} {v : List Poly} (h : AllRed v n) {p : ℕ} (hp : p < n * 256) : entry (fqs n v) p = word v p := by
  rw [entry, dif_pos hp]
  exact ZMod.val_cast_of_lt (h.2 (p / 256) (by omega) (p % 256) (by omega))
theorem entry_lt {n : ℕ} (v : Vec n Fq) (p : ℕ) : entry v p < q := by
  unfold entry; split
  · exact ZMod.val_lt _
  · decide
theorem sample_bound {v₁ v₂ : ℕ × ℕ} (a₁ : Gauss.Allowed v₁) (a₂ : Gauss.Allowed v₂) {X : Rime.Strings} {y : Pair}
    (h : Rime.gaussianSample v₁ v₂ X = some y) : (∀ p, |y.1 p| ≤ bound v₁.1 v₁.2) ∧ ∀ p, |y.2 p| ≤ bound v₂.1 v₂.2 := by
  unfold Rime.gaussianSample at h
  have v (p : ℕ) (hp : p < 2816) : (sampleVec X.bit (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).1.getD p 0 =
      (value (X.bit (p % 256 % 64)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) (4 * (p / 256) + p % 256 / 64)).1 := by
    unfold sampleVec; rw [Gauss.map_range_getD _ _ hp]
  generalize sampleVec X.bit (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) = r at h v
  dsimp only at h
  split at h; · cases h
  cases h
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> have := p.isLt <;> dsimp only
  · rw [v _ (by omega), Gauss.value_lane, if_pos (by omega)]; exact Gauss.lane_le a₁ ..
  · rw [v _ (by omega), Gauss.value_lane, if_neg (by omega)]; exact Gauss.lane_le a₂ ..
end Fx
end Refine.Ogive
