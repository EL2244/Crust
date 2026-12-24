import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinCore.Proof.Field.Each
import Refine.MoulinCore.Proof.Field.Fq
import Refine.MoulinCore.Proof.Secret
import Refine.MoulinCore.Statement.Readings.Held
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
open Moulin MoulinMajority
/-! # Rows of values mod P under the calls on vectors and slices -/
noncomputable section
namespace Refine.Moulin
open Rust
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core Refine.Moulin.Circ
variable {l l' : List U64} {n m : ℕ} {f g : ℕ → Fp}

theorem Fps.at (h : Fps l n f) {i : ℕ} (hi : i < l.length) : Fp1 l[i] (f i) := by
  have := h.2 i (h.1 ▸ hi); rwa [getElem!_pos l i hi] at this
theorem Fps.of (hl : l.length = n) (h : ∀ i (hi : i < l.length), Fp1 l[i] (f i)) : Fps l n f :=
  ⟨hl, fun i hi => by rw [getElem!_pos l i (hl ▸ hi)]; exact h i _⟩
theorem Fps.nil (f : ℕ → Fp) : Fps [] 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Fps.append (h : Fps l n f) (h' : Fps l' m fun i => f (n + i)) : Fps (l ++ l') (n + m) f :=
  Fps.of (by simp [h.1, h'.1]) fun i hi => by
    by_cases c : i < l.length
    · rw [List.getElem_append_left c]; exact h.at c
    · rw [List.getElem_append_right (by omega)]
      have := h'.at (i := i - l.length) (by simp at hi; omega)
      rwa [show n + (i - l.length) = i by have := h.1; omega] at this
theorem Fps.push (h : Fps l n f) {x : U64} (hx : Fp1 x (f n)) : Fps (l ++ [x]) (n + 1) f :=
  h.append (Fps.of rfl fun i hi => by obtain rfl : i = 0 := by simpa using hi
                                      exact hx)
theorem Fps.put (h : Fps l n f) {i : ℕ} {x : U64} (hx : Fp1 x (g i)) (e : ∀ j < n, j ≠ i → f j = g j) : Fps (l.set i x) n g :=
  Fps.of (by simp [h.1]) fun j hj => by
    have hj' : j < l.length := by simpa using hj
    rw [List.getElem_set]
    split
    · subst_vars; exact hx
    · rw [← e j (h.1 ▸ hj') (by omega)]; exact h.at hj'
theorem Fps.take (h : Fps l n f) (hm : m ≤ n) : Fps (l.take m) m f :=
  Fps.of (by simp [h.1, hm]) fun i hi => by rw [List.getElem_take]; exact h.at _
theorem Fps.drop (h : Fps l n f) (m : ℕ) : Fps (l.drop m) (n - m) fun i => f (m + i) :=
  Fps.of (by simp [h.1]) fun i hi => by rw [List.getElem_drop]; exact h.at _
theorem Fps.piece (h : Fps l n f) {a k : ℕ} (hc : a + k ≤ n) : Fps (l.slice a (a + k)) k fun i => f (a + i) := by
  simpa using Fps.slice h (a := a) hc
theorem Fps.zeros (n : ℕ) : Fps (List.replicate n field.Fp.ZERO) n 0 :=
  Fps.of (by simp) fun i hi => by rw [List.getElem_replicate]; exact zero_fp
theorem Fps.cast (h : Fps l n f) (e : n = m) : Fps l m f := e ▸ h
theorem fps_iff_holds {x : Vals} : HoldsP l n x ↔ Fps l n fun i => (x i).1 := by
  refine ⟨fun h => ?_, fun h => List.ext_getElem (by simp [nats, h.1]) fun i h1 h2 => ?_⟩
  · have hl : l.length = n := by simpa [nats] using congrArg List.length h
    refine Fps.of hl fun i hi => ?_
    have e : l[i].val = (x i).1.val := by
      have := congrArg (·[i]?) h
      simpa [nats, hi, hl ▸ hi] using this
    exact ⟨e ▸ ZMod.val_lt _, by rw [e, ZMod.natCast_zmod_val]⟩
  · simpa [nats] using (h.at (by simpa [nats] using h1)).val
theorem Fps.holds {x : Vals} (h : Fps l n fun i => (x i).1) : HoldsP l n x := fps_iff_holds.2 h
theorem HoldsP.fps {x : Vals} (h : HoldsP l n x) : Fps l n fun i => (x i).1 := fps_iff_holds.1 h

theorem fps_slice {s : Slice U64} (h : Fps s.val n f) (i : Usize) (hi : i.val < n) : Slice.index_usize s i ⦃ x => Fp1 x (f i.val) ⦄ := by
  have := h.1
  step as ⟨x, e⟩; exact e ▸ h.at _
theorem fps_vec {v : alloc.vec.Vec U64} (h : Fps v.val n f) (i : Usize) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v i ⦃ x => Fp1 x (f i.val) ⦄ := by
  have := h.1
  step as ⟨x, e⟩; exact e ▸ h.at _
theorem vec_range {T : Type} (v : alloc.vec.Vec T) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ s => s.val = v.val.slice a.val b.val ⦄ := by
  step as ⟨s, e⟩; exact e
theorem fps_vec_range {v : alloc.vec.Vec U64} (h : Fps v.val n f) (a b : Usize) (k : ℕ) (e : b.val = a.val + k) (hb : b.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) v ⟨a, b⟩ ⦃ s => Fps s.val k fun i => f (a.val + i) ⦄ :=
  spec_mono (vec_range v a b (by omega) (h.1 ▸ hb)) fun s es => by rw [es, e]; exact h.piece (e ▸ hb)
theorem fps_slice_range {v : Slice U64} (h : Fps v.val n f) (a b : Usize) (k : ℕ) (e : b.val = a.val + k) (hb : b.val ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U64) v ⟨a, b⟩ ⦃ s => Fps s.val k fun i => f (a.val + i) ⦄ := by
  have := h.1
  step as ⟨s, es⟩; rw [es, e]; exact h.piece (e ▸ hb)
theorem fp_clone (x : U64) : field.Fp.Insts.CoreCloneClone.clone x = ok x := rfl
theorem fp_to_vec (s : Slice U64) : alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec field.Fp.Insts.CoreCloneClone s fun _ _ => rfl)
  rw [e]; exact (spec_ok _).2 rfl
theorem secret_push {T : Type} (z : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    secret.SecretVec.push z v x ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e
theorem secret_extend {T : Type} (z : zeroize.DefaultIsZeroes T) (hc : ∀ x, z.coremarkerCopyInst.cloneInst.clone x = ok x)
    (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice z v s ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_bind (extend_spec' _ hc v s h) fun _ e => (spec_ok _).2 e
end Refine.Moulin
