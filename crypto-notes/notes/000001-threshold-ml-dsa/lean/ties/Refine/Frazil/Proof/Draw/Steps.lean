import Refine.Frazil.Proof.Draw.Kernels
/-! # Small facts on sums over sets -/
noncomputable section
namespace Refine.Frazil.Draw.Add
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
variable {σ : Source} {p : Profile}

theorem nth_eq {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) : nth l i = (l[i]!).val := Proof.Gr.nats_at l i
theorem nth_get {ty : UScalarTy} {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) : nth l i = l[i].val := by
  rw [nth_eq, getElem!_pos l i h]
theorem nth_lt {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) : nth l i < 2 ^ ty.numBits := by
  rw [nth_eq]; exact (l[i]!).hBounds
theorem nth_set {ty : UScalarTy} {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) (x : UScalar ty) (j : ℕ) :
    nth (l.set i x) j = if j = i then x.val else nth l j := by
  rw [nth_eq, nth_eq]
  simp only [List.getElem!_eq_getElem?_getD]
  split
  · subst j; simp [List.getElem?_set_self h]
  · rw [List.getElem?_set_ne (Ne.symm ‹_›)]
theorem mem_nth {ty : UScalarTy} {l : List (UScalar ty)} {x : UScalar ty} (h : x ∈ l) : ∃ i < l.length, nth l i = x.val := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, nth_get hi⟩
theorem map_ext {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {g : ℕ → ℕ} {f : ℕ → ℕ} (h : l.length = n) (e : ∀ i < n, g (nth l i) = f i) :
    (nats l).map g = (List.range n).map f := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, ← e i hi, nth, getElem!_pos]
theorem nth_of_map {ty ty' : UScalarTy} {l : List (UScalar ty)} {r : List (UScalar ty')} {g : ℕ → ℕ} (e : nats r = (nats l).map g) :
    r.length = l.length ∧ ∀ i < l.length, nth r i = g (nth l i) := by
  refine ⟨by simpa using congrArg List.length e, fun i hi => ?_⟩
  rw [nth, e, getElem!_pos _ i (by simpa using hi), List.getElem_map, nth, getElem!_pos _ i (by simpa using hi)]

theorem and_pow (U j : ℕ) : U &&& 2 ^ j = 0 ↔ U.testBit j = false := by
  rw [Nat.and_two_pow]; cases U.testBit j <;> simp
theorem formTo_free {R : Type} [CommRing R] (u : ℕ → ℕ) (π : ℕ → R) (z : R) (x : ℕ → ℕ) (a : ℕ) :
    formTo σ u π z 0 x (a + 1) = formTo σ u π z 0 x a + x a * weightOf σ u π z a := by
  rw [formTo_succ, if_pos (by simp)]
theorem val_of_cast {M v : ℕ} {y : ZMod M} (h : (v : ZMod M) = y) : v % M = y.val := by rw [← h, ZMod.val_natCast]
theorem two_m (h : ¬ Three p) : m₀ p = M₀ p := if_neg h
theorem three_m (h : Three p) : m₀ p = P := if_pos h
theorem m_lt (G : Good σ p) : m₀ p < 2 ^ 49 := by
  have := G.sizes
  by_cases h : Three p
  · rw [three_m h]; norm_num [P, q]
  · rw [two_m h]; omega
theorem is_three (p : Profile) : profile.Form.Insts.CoreCmpPartialEqForm.eq p.form .Three = ok (decide (Three p)) := by
  unfold Three; cases p.form <;> simp [profile.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, profile.Form.read_discriminant]

theorem from_mut {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨i⟩ ⦃ s back =>
      s.val = v.val.drop i.val ∧ ∀ s', (back s').val = v.val.setSlice! i.val s'.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  have : i.val ≤ v.slice.length := h
  step as ⟨s, h1, h2, h3⟩
  exact ⟨h1, h3⟩
theorem to_mut {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val = v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨i⟩ ⦃ s back =>
      s.val = v.val ∧ ∀ s' : Slice T, s'.val.length = v.val.length → (back s').val = s'.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  have : i.val ≤ v.slice.length := h.le
  step as ⟨s, h1, h2, h3⟩
  refine ⟨h1.trans ?_, fun s' e => (h3 s').trans ?_⟩
  · show List.slice 0 i.val v.val = _
    simp [List.slice, h]
  · show v.val.setSlice! 0 s'.val = _
    simp [List.setSlice!, e]
theorem to_index {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨i⟩ ⦃ s => s.val = v.val.take i.val ⦄ := by
  unfold alloc.vec.Vec.index
  have : i.val ≤ v.slice.length := h
  step as ⟨s, h1, h2⟩
  refine h1.trans ?_
  show List.slice 0 i.val v.val = _
  simp [List.slice]
theorem slice_to {T : Type} (v : Slice T) (i : Usize) (h : i.val ≤ v.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨i⟩ ⦃ s => s.val = v.val.take i.val ⦄ := by
  have : i.val ≤ v.length := h
  step as ⟨s, h1, h2⟩
  rw [h1]; simp [List.slice]
theorem nth_take {ty : UScalarTy} (l : List (UScalar ty)) {n i : ℕ} (h : i < n) : nth (l.take n) i = nth l i := by
  rw [nth_eq, nth_eq]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, h]
theorem nth_drop {ty : UScalarTy} (l : List (UScalar ty)) (n i : ℕ) : nth (l.drop n) i = nth l (n + i) := by
  rw [nth_eq, nth_eq, List.getElem!_drop]
/-- Writing back all from place n on. -/
theorem nth_back {ty : UScalarTy} {l r : List (UScalar ty)} {n : ℕ} (h : r.length = l.length - n) (hn : n ≤ l.length) (i : ℕ) :
    nth (l.setSlice! n r) i = if i < n then nth l i else nth r (i - n) := by
  rw [nth_eq, nth_eq, nth_eq]
  split
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ ‹_›]
  · by_cases d : i < l.length
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
    · rw [getElem!_neg _ i (by rw [List.length_setSlice!]; exact d), getElem!_neg r _ (by omega)]

end Refine.Frazil.Draw.Add
