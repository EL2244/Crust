import Refine.GlazeLasting.Statement.SetupTransfers
import Refine.GlazeLasting.Proof.Setup.Transfers.Bits
import Refine.GlazeLasting.Proof.Use.Streams
import Refine.GlazeLasting.Proof.Use.Trees
import Refine.MoulinCore.Proof.Secret
import Refine.Glaze.Proof.Draw.Stream
/-! # Rules for wrappers, ranges and writes in chunks -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Turns
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (Words64)

theorem zd {Z : Type} (i : zeroize.Zeroize Z) (x) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
theorem zn {Z : Type} (i : zeroize.Zeroize Z) (x) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
theorem zm {Z : Type} (i : zeroize.Zeroize Z) (x) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem sd {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
theorem sm {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
theorem sn {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.new W x = ok x := rfl
theorem branch_ok {α E : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α E) = ok (.Continue a) := rfl
theorem branch_err {α E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α E) = ok (.Break (.Err e)) := rfl
theorem residual (T : Type) (e : error.Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame error.Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem check_eq (a : error.Abort) (b : Bool) : error.check a b = ok (if b then .Ok () else .Err a) := by
  cases b <;> simp [error.check, ct.open]
theorem need_pos {p : Prop} (h : p) (e) : need p e = .ok () := if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (e) : need p e = .error e := if_neg h
theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : ((Except.ok a : Except ε α) >>= f) = f a := rfl
theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) : ((Except.error e : Except ε α) >>= f) = .error e := rfl
theorem max64 (w : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have : System.Platform.numBits = 64 := w
  simp [Usize.max, Usize.numBits, this]

section
variable {T : Type} {N : Usize}
theorem slice_range (s : Slice T) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ s.val.length) : 
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ s ⦃ r => r.val = (s.val.drop a.val).take (b.val - a.val) ⦄ := by
  obtain ⟨h1, h2⟩ := h
  step as ⟨r, e, _⟩
  simpa [List.slice] using e
theorem slice_from (s : Slice T) (a : Usize) (h : a.val ≤ s.val.length) : 
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨a⟩ s ⦃ r => r.val = s.val.drop a.val ⦄ := by
  step as ⟨r, e, _⟩
  exact e
theorem slice_to (s : Slice T) (a : Usize) (h : a.val ≤ s.val.length) : 
    core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨a⟩ s ⦃ r => r.val = s.val.take a.val ⦄ := by
  step as ⟨r, e, _⟩
  simpa [List.slice] using e
theorem vec_to (s : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ s.val.length) : alloc.vec.Vec.index
    (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨a⟩ ⦃ r => r.val = s.val.take a.val ⦄ := slice_to s.slice a h
theorem vec_from (s : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ s.val.length) : alloc.vec.Vec.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ r => r.val = s.val.drop a.val ⦄ := slice_from s.slice a h
theorem vec_range_mut (s : alloc.vec.Vec T) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ s.val.length) : alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r back => r.val = (s.val.drop a.val).take (b.val - a.val) ∧ r.val.length = b.val - a.val ∧
      ∀ x : Slice T, (back x).val = s.val.setSlice! a.val x.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s.slice h.1 h.2) ?_
  rintro ⟨r, back⟩ ⟨e0, e, e'⟩
  exact (spec_ok _).2 ⟨by simpa [List.slice] using (show r.val = s.val.slice a.val b.val from e0), e, fun x => by simp only [vec_mk_val, e', Slice.setSlice!, Slice.from_val]; rfl⟩
theorem vec_from_mut (s : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ s.val.length) : alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ r back => r.val = s.val.drop a.val ∧
      ∀ x : Slice T, (back x).val = s.val.setSlice! a.val x.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ s.slice h) ?_
  rintro ⟨r, back⟩ ⟨e0, e, e'⟩
  exact (spec_ok _).2 ⟨e0, fun x => by simp only [vec_mk_val, e', Slice.setSlice!, Slice.from_val]; rfl⟩
theorem vec_at [Inhabited T] (s : alloc.vec.Vec T) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index_usize s i ⦃ r => r = s.val[i.val]! ⦄ := by
  step as ⟨r, e⟩
  rw [e, getElem!_pos s.val _ h]
theorem vec_mut [Inhabited T] (s : alloc.vec.Vec T) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index_mut_usize s i ⦃ r back => r = s.val[i.val]! ∧ ∀ x, (back x).val = s.val.set i.val x ⦄ := by
  step as ⟨r, back, e, e'⟩
  exact ⟨by rw [e, getElem!_pos s.val _ h], fun x => by simp [e']⟩
theorem full_at (a : Std.Array T N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
theorem full_mut (a : Std.Array T N) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok (a.to_slice, a.from_slice) := by
  unfold core.array.Array.index_mut
  show Std.bind (ok (a.to_slice, fun u : Slice T => u)) _ = _
  simp
theorem back_val (a : Std.Array T N) (s : Slice T) (h : s.val.length = N.val) : (a.from_slice s).val = s.val := by
  simp only [Array.from_slice]
  rw [dif_pos h]
  simp
theorem filled (c : core.clone.Clone T) (x : T) (hc : c.clone x = ok x) (n : Usize) : alloc.vec.from_elem c x n ⦃ v => v.val = List.replicate n.val x ⦄ := by
  step as ⟨v, h⟩
  exact h
theorem copied (c : core.marker.Copy T) (hc : ∀ x, c.cloneInst.clone x = ok x) (a b : Slice T) (h : a.val.length = b.val.length) :
    core.slice.Slice.copy_from_slice c a b ⦃ r => r.val = b.val ⦄ := by
  step as ⟨r, e⟩
  rw [e]
end

/-- The list has its length, and y stands before the place pos. -/
def Wrote {α β : Type} (f : α → β) (v : List α) (total pos : ℕ) (y : List β) : Prop := v.length = total ∧ (v.take pos).map f = y
section
variable {α β : Type} {f : α → β} {v : List α} {total pos : ℕ} {y : List β}
theorem Wrote.start (h : v.length = total) : Wrote f v total 0 [] := ⟨h, rfl⟩
theorem Wrote.put (h : Wrote f v total pos y) {x : List α} {n : ℕ} (hx : x.length = n) (hn : pos + n ≤ total) :
    Wrote f (v.setSlice! pos x) total (pos + n) (y ++ x.map f) := by
  obtain ⟨rfl, rfl⟩ := h
  subst hx
  refine ⟨by simp, ?_⟩
  simp only [List.setSlice!, show min x.length (v.length - pos) = x.length by omega, List.take_length]
  rw [List.take_left' (by simp; omega), List.map_append]
theorem Wrote.set (h : Wrote f v total pos y) (x : α) (hn : pos < total) : Wrote f (v.set pos x) total (pos + 1) (y ++ [f x]) := by
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨by simp, ?_⟩
  rw [List.take_succ, List.take_set_of_le le_rfl, List.getElem?_set_self hn, List.map_append]; rfl
theorem Wrote.all (h : Wrote f v total total y) : v.map f = y := by rw [← h.2, ← h.1, List.take_length]
end
/-- A loop over 0..n whose turn i sets item i of a list. -/
theorem each_loop {σ β α : Type} [Inhabited α] (val : σ → List α) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (P : ℕ → α → Prop)
    (post : β → Prop) (n : Usize) (s : σ) (hn : n.val ≤ (val s).length)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → (val x).length = (val s).length → (val x)[i.val]! = (val s)[i.val]! →
      body (it, x) ⦃ r => ∃ x' v, r = .cont (it', x') ∧ val x' = (val x).set i.val v ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → (val x).length = (val s).length → (∀ j < n.val, P j (val x)[j]!) →
      (∀ j, n.val ≤ j → (val x)[j]! = (val s)[j]!) → body (it, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k x => (val x).length = (val s).length ∧ (∀ j < k, P j (val x)[j]!) ∧ ∀ j, k ≤ j → (val x)[j]! = (val s)[j]!) _ _ _ _
    (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ fun it it' x e h => hd it it' x e h.1 h.2.1 h.2.2
  rintro i it it' x hi e ⟨a1, a2, a3⟩
  refine spec_mono (hs i it it' x hi e a1 (a3 _ le_rfl)) ?_
  rintro _ ⟨x', v, rfl, ex, hv⟩
  refine ⟨x', rfl, by simp [ex, a1], fun j hj => ?_, fun j hj => ?_⟩
  · rw [ex]
    by_cases c : j = i.val
    · subst c; rw [List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩]; exact hv
    · rw [List.set_getElem!_ne _ _ _ _ (by omega)]; exact a2 j (by omega)
  · rw [ex, List.set_getElem!_ne _ _ _ _ (by omega)]; exact a3 j (by omega)
theorem flat_succ {β : Type} (F : ℕ → List β) (k : ℕ) : (List.range (k + 1)).flatMap F = (List.range k).flatMap F ++ F k := by
  simp [List.range_succ]
theorem map_succ {β : Type} (F : ℕ → β) (k : ℕ) : (List.range (k + 1)).map F = (List.range k).map F ++ [F k] := by simp [List.range_succ]
@[simp] theorem bytesOf_length (n x) : (bytesOf n x).length = n := by simp [bytesOf]
@[simp] theorem read_length (f i n) : (Mldsa.read f i n).length = n := by simp [Mldsa.read]
theorem flat_length {β : Type} (F : ℕ → List β) (n : ℕ) (h : ∀ k, (F k).length = n) (k : ℕ) : ((List.range k).flatMap F).length = n * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [flat_succ, List.length_append, ih, h]; ring
theorem depth_val : setup.transfers.DEPTH.val = 8 := by simp [setup.transfers.DEPTH]
theorem sums_val : setup.transfers.SUMS.val = 20 := by simp [setup.transfers.SUMS]
theorem words_val : setup.transfers.WORDS.val = 12 := by simp [setup.transfers.WORDS]
theorem wide_val : setup.transfers.WIDE.val = 5 := by simp [setup.transfers.WIDE]
theorem seed_val : setup.transfers.SEED.val = 32 := by simp [setup.transfers.SEED]
theorem base_val : params.BASE.val = 216 := by simp [params.BASE]
@[step] theorem trees_spec : setup.transfers.TREES ⦃ r => r.val = 27 ⦄ := by
  unfold setup.transfers.TREES; have := depth_val; have := base_val; step*
@[step] theorem spent_spec : setup.transfers.SPENT ⦃ r => r.val = 160 ⦄ := by
  unfold setup.transfers.SPENT; have := sums_val; step*
@[step] theorem answer_spec : setup.transfers.ANSWER ⦃ r => r.val = 560 ⦄ := by
  unfold setup.transfers.ANSWER; have := sums_val; step*
end Refine.GlazeLasting.Setup.Turns
