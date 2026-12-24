import Sylvanite.Proof.Impl.NizkDefs
import Sylvanite.Proof.Impl.ZqVec
/-! `IsVec` and `IsMat` under list operations, and specifications of the vector calls of the standard library. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {q : ℕ}

theorem get_append {α} [Inhabited α] (a b : List α) (i : ℕ) :
    (a ++ b)[i]! = if i < a.length then a[i]! else b[i - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl

theorem get_take {α} [Inhabited α] (a : List α) {n i : ℕ} (h : i < n) : (a.take n)[i]! = a[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, h, if_true]

theorem get_drop {α} [Inhabited α] (a : List α) (n i : ℕ) : (a.drop n)[i]! = a[n + i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

theorem get_slice {α} [Inhabited α] (a : List α) {lo hi i : ℕ} (h : i < hi - lo) :
    (a.slice lo hi)[i]! = a[lo + i]! := by
  rw [List.slice, get_take _ h, get_drop]

theorem get_replicate {α} [Inhabited α] (x : α) {n i : ℕ} (h : i < n) : (List.replicate n x)[i]! = x := by
  simp [h]

theorem length_slice {α} (a : List α) {lo hi : ℕ} (h : hi ≤ a.length) : (a.slice lo hi).length = hi - lo := by
  rw [List.slice_length]; omega

/-- Builds `IsVec` from a statement about each entry. -/
theorem IsVec.of_get {n} {l : List U64} {f : ℕ → ZMod q} (hl : l.length = n)
    (h : ∀ i < n, l[i]!.val < q ∧ (l[i]!.val : ZMod q) = f i) : IsVec q n l f :=
  ⟨hl, fun i hi => (h i (hl ▸ hi)).1, fun i hi => (h i hi).2⟩

theorem IsVec.get {n l} {f : ℕ → ZMod q} (h : IsVec q n l f) {i} (hi : i < n) :
    l[i]!.val < q ∧ (l[i]!.val : ZMod q) = f i := ⟨h.bd i (h.len ▸ hi), h.val i hi⟩

theorem IsVec.nil (f : ℕ → ZMod q) : IsVec q 0 [] f := .of_get rfl fun _ h => absurd h (Nat.not_lt_zero _)

theorem IsVec.cast {n n' l} {f : ℕ → ZMod q} (h : IsVec q n l f) (e : n = n') : IsVec q n' l f := e ▸ h

theorem IsVec.append {n m a b} {f g : ℕ → ZMod q} (ha : IsVec q n a f) (hb : IsVec q m b g) :
    IsVec q (n + m) (a ++ b) fun i => if i < n then f i else g (i - n) :=
  .of_get (by rw [List.length_append, ha.len, hb.len]) fun i hi => by
    rw [get_append, ha.len]; split_ifs with h
    exacts [ha.get h, hb.get (by omega)]

/-- Appending the next `m` values of `f`. -/
theorem IsVec.extend {n m a b} {f g : ℕ → ZMod q} (ha : IsVec q n a f) (hb : IsVec q m b g)
    (h : ∀ i < m, g i = f (n + i)) : IsVec q (n + m) (a ++ b) f :=
  (ha.append hb).congr fun i hi => by
    split_ifs with c; · rfl
    rw [h _ (by omega)]; congr 1; omega

theorem IsVec.push {n a} {f : ℕ → ZMod q} (ha : IsVec q n a f) {x : U64} (hx : x.val < q)
    (hf : (x.val : ZMod q) = f n) : IsVec q (n + 1) (a ++ [x]) f :=
  ha.extend (g := fun _ => f n) (.of_get rfl fun i hi => by
    obtain rfl : i = 0 := by omega
    exact ⟨hx, hf⟩) fun i hi => by obtain rfl : i = 0 := by omega
                                   rfl

theorem IsVec.slice {n a} {f : ℕ → ZMod q} (ha : IsVec q n a f) {lo hi : ℕ} (h : hi ≤ n) :
    IsVec q (hi - lo) (a.slice lo hi) fun i => f (lo + i) :=
  .of_get (length_slice _ (ha.len ▸ h)) fun i hi => by rw [get_slice _ hi]; exact ha.get (by omega)

theorem IsVec.zeros (hq : 0 < q) (n : ℕ) : IsVec q n (List.replicate n 0#u64) fun _ => 0 :=
  .of_get List.length_replicate fun i hi => by rw [get_replicate _ hi]; exact ⟨hq, Nat.cast_zero⟩

theorem IsVec.set {n a} {f : ℕ → ZMod q} (ha : IsVec q n a f) {i : ℕ} (hi : i < n) {x : U64} (hx : x.val < q) :
    IsVec q n (a.set i x) fun j => if j = i then (x.val : ZMod q) else f j :=
  .of_get (by rw [List.length_set, ha.len]) fun j hj => by
    rw [get_set _ _ (ha.len ▸ hi)]; split_ifs
    exacts [⟨hx, rfl⟩, ha.get hj]

/-- Padding with zeros. -/
theorem IsVec.resize (hq : 0 < q) {n a} {f : ℕ → ZMod q} (ha : IsVec q n a f) {m : ℕ} (h : n ≤ m) :
    IsVec q m (a.resize m 0#u64) fun i => if i < n then f i else 0 := by
  have : a.resize m 0#u64 = a ++ List.replicate (m - n) 0#u64 := by
    simp [List.resize, List.take_of_length_le (ha.len ▸ h), ha.len]
  rw [this]
  exact (ha.append (.zeros hq (m - n))).cast (by omega)

/-- The entries as natural numbers. -/
theorem IsVec.map_val [NeZero q] {n a} {f : ℕ → ZMod q} (ha : IsVec q n a f) :
    a.map (·.val) = (List.range n).map fun i => (f i).val := by
  apply List.ext_getElem (by simp [ha.len])
  intro i h1 h2
  have hi : i < n := by simpa using h2
  have := ha.get hi
  rw [getElem!_pos a i (ha.len ▸ hi)] at this
  simp only [List.getElem_map, List.getElem_range, ← this.2, ZMod.val_natCast, Nat.mod_eq_of_lt this.1]

theorem IsMat.nil (c : ℕ) (f : ℕ → ℕ → ZMod q) : IsMat q 0 c [] f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem IsMat.cast {r r' c c' M} {f : ℕ → ℕ → ZMod q} (h : IsMat q r c M f) (e : r = r') (e' : c = c') :
    IsMat q r' c' M f := e ▸ e' ▸ h

theorem IsMat.append {r s c A B} {f g : ℕ → ℕ → ZMod q} (ha : IsMat q r c A f) (hb : IsMat q s c B g) :
    IsMat q (r + s) c (A ++ B) fun i => if i < r then f i else g (i - r) :=
  ⟨by rw [List.length_append, ha.len, hb.len], fun i hi => by
    rw [get_append, ha.len]; split_ifs with h
    exacts [ha.row i h, hb.row _ (by omega)]⟩

theorem IsMat.push {r c A} {f : ℕ → ℕ → ZMod q} (ha : IsMat q r c A f) {x : VecU} (hx : IsVec q c x.val (f r)) :
    IsMat q (r + 1) c (A ++ [x]) f :=
  ⟨by rw [List.length_append, ha.len]; rfl, fun i hi => by
    rw [get_append, ha.len]; split_ifs with h
    · exact ha.row i h
    · obtain rfl : i = r := by omega
      simpa using hx⟩

theorem IsMat.slice {r c A} {f : ℕ → ℕ → ZMod q} (ha : IsMat q r c A f) {lo hi : ℕ} (h : hi ≤ r) :
    IsMat q (hi - lo) c (A.slice lo hi) fun i => f (lo + i) :=
  ⟨length_slice _ (ha.len ▸ h), fun i hi => by rw [get_slice _ hi]; exact ha.row _ (by omega)⟩

theorem IsMat.set {r c A} {f : ℕ → ℕ → ZMod q} (ha : IsMat q r c A f) {i : ℕ} (hi : i < r) {x : VecU} {g}
    (hx : IsVec q c x.val g) : IsMat q r c (A.set i x) fun j => if j = i then g else f j :=
  ⟨by rw [List.length_set, ha.len], fun j hj => by
    have : (A.set i x)[j]! = if j = i then x else A[j]! := by
      split_ifs with h
      · subst h; simp [ha.len, hi]
      · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]
    rw [this]; split_ifs
    exacts [hx, ha.row j hj]⟩

theorem Zq.WF.pos {z : zq.Zq} (h : Zq.WF z q) : 0 < q := by
  have := h.ok; unfold QOk at this; omega

theorem Zq.WF.lt48 {z : zq.Zq} (h : Zq.WF z q) : q < 2 ^ 48 := by
  have := h.ok; unfold QOk at this; omega

@[simp] theorem val_deref {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

@[simp] theorem val_new (α) : (alloc.vec.Vec.new α).val = [] := by
  simp [alloc.vec.Vec.new]

@[simp] theorem val_with_capacity (α) (n : Usize) : (alloc.vec.Vec.with_capacity α n).val = [] := val_new α

theorem to_vec_gen {α} (inst : core.clone.Clone α) (hc : ∀ x, inst.clone x = .ok x) (s : Slice α) :
    alloc.slice.Slice.to_vec inst s ⦃ r => r.val = s.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec inst s fun x _ => hc x)
  rintro r rfl; rfl

theorem to_vec_u64 (s : Slice U64) : alloc.slice.Slice.to_vec core.clone.CloneU64 s ⦃ r => r.val = s.val ⦄ :=
  to_vec_gen _ (fun _ => rfl) s

theorem extend_gen {α} (inst : core.clone.Clone α) (hc : ∀ x, inst.clone x = .ok x) (v : alloc.vec.Vec α)
    (s : Slice α) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice inst v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := s) fun x _ => hc x)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all

@[step] theorem extend_u64 (v : VecU) (s : Slice U64) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_gen _ (fun _ => rfl) v s h

theorem clone_vec_eq {α} (inst : core.clone.Clone α) (hc : ∀ x, inst.clone x = .ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone inst v = .ok v := by
  obtain ⟨s', e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => hc x)
  unfold alloc.vec.CloneVec.clone
  simp [e, ← h]

@[step] theorem clone_u64 (v : VecU) : alloc.vec.CloneVec.clone core.clone.CloneU64 v ⦃ r => r = v ⦄ := by
  rw [clone_vec_eq _ (fun _ => rfl)]; simp

theorem clone_vecU (v : VecU) : (core.clone.CloneallocvecVec core.clone.CloneU64).clone v = .ok v :=
  clone_vec_eq _ (fun _ => rfl) v

@[step] theorem extend_rows (v : alloc.vec.Vec VecU) (s : Slice VecU) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice (core.clone.CloneallocvecVec core.clone.CloneU64) v s
      ⦃ r => r.val = v.val ++ s.val ⦄ := extend_gen _ clone_vecU v s h

/-- `&s[lo..hi]` on a slice. -/
theorem range_spec {α} (s : Slice α) (lo hi : Usize) (h0 : lo.val ≤ hi.val) (h1 : hi.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := lo, «end» := hi } s
      ⦃ r => r.val = s.val.slice lo.val hi.val ⦄ := by
  step as ⟨r, h, _⟩
  exact h

/-- `&v[lo..hi]` on a vector. -/
theorem vrange_spec {α} (s : alloc.vec.Vec α) (lo hi : Usize) (h0 : lo.val ≤ hi.val) (h1 : hi.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) s { start := lo, «end» := hi }
      ⦃ r => r.val = s.val.slice lo.val hi.val ⦄ := by
  step as ⟨r, h, _⟩
  exact h

/-- `&mut v[i]` on a vector. -/
theorem vget_mut_spec {α} [Inhabited α] (s : alloc.vec.Vec α) (i : Usize) (h : i.val < s.val.length) :
    s.index_mut_usize i
      ⦃ x back => x = s.val[i.val]! ∧ ∀ y, (back y).val = s.val.set i.val y ⦄ := by
  step as ⟨x, b, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos], fun y => by simp [hb]⟩

theorem deref_mut_spec {α} (v : alloc.vec.Vec α) :
    (lift (alloc.vec.Vec.deref_mut v) : Result _) ⦃ s back => s.val = v.val ∧ ∀ s', (back s').val = s'.val ⦄ := by
  simp [lift, alloc.vec.Vec.deref_mut, alloc.vec.Vec.val]

theorem zeros_isVec (hq : 0 < q) (n : Usize) :
    alloc.vec.from_elem core.clone.CloneU64 0#u64 n ⦃ r => IsVec q n.val r.val fun _ => 0 ⦄ := by
  step as ⟨r, h, _⟩
  exact h ▸ .zeros hq _

end Sylvanite.Impl
