import Lang.HeapDef
import Lang.LogicFrame
import Lang.ArraysMore
/-! Places in memory: what a write through one reference does to the view through all others. -/
namespace Threshold.Lang
variable {W : Nat → Prop} {ρ : Places} {m m' m'' : St} {a c : Nat} {r : Region}

def Region.has (r : Region) (b i : Nat) : Prop := r.a = b ∧ r.off ≤ i ∧ i < r.off + r.len

/-- All places lie within their blocks, and a place that may be written (W) meets no other. -/
structure Apart (W : Nat → Prop) (ρ : Places) (m : St) : Prop where
  inb : ∀ a, (ρ.at a).off + (ρ.at a).len ≤ (m.arr (ρ.at a).a).size
  sep : ∀ a c b i, W a → a ≠ c → (ρ.at a).has b i → ¬(ρ.at c).has b i
/-- The blocks keep their sizes, and their contents outside P. -/
structure Kept (P : Nat → Nat → Prop) (m m' : St) : Prop where
  n : m'.arrs.size = m.arrs.size
  size : ∀ b, (m'.arr b).size = (m.arr b).size
  same : ∀ b i, ¬P b i → rd (m'.arr b) i = rd (m.arr b) i
/-- The places that may be written. -/
def Open (W : Nat → Prop) (ρ : Places) (b i : Nat) : Prop := ∃ a, W a ∧ (ρ.at a).has b i

theorem Kept.refl {P : Nat → Nat → Prop} (m : St) : Kept P m m := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩
theorem Kept.trans {P : Nat → Nat → Prop} (h : Kept P m m') (h' : Kept P m' m'') : Kept P m m'' :=
  ⟨h'.n.trans h.n, fun b => (h'.size b).trans (h.size b), fun b i p => (h'.same b i p).trans (h.same b i p)⟩
theorem Kept.mono {P Q : Nat → Nat → Prop} (h : Kept P m m') (e : ∀ b i, P b i → Q b i) : Kept Q m m' :=
  ⟨h.n, h.size, fun b i q => h.same b i fun p => q (e b i p)⟩
theorem Kept.set {P : Nat → Nat → Prop} (m : St) (x v : Nat) : Kept P m (m.set x v) := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩
theorem Apart.kept {P : Nat → Nat → Prop} (h : Apart W ρ m) (k : Kept P m m') : Apart W ρ m' :=
  ⟨fun a => k.size _ ▸ h.inb a, h.sep⟩
theorem Kept.change (m : St) {P : Nat → Nat → Prop} {b : Nat} {f : Vec → Vec} (hs : ∀ A, (f A).size = A.size)
    (hf : ∀ i, ¬P b i → rd (f (m.arr b)) i = rd (m.arr b) i) : Kept P m (m.change b f) :=
  ⟨by simp [St.change], fun c => by rw [arr_change]; split <;> simp_all, fun c i p => by
    rw [arr_change]; split
    · rename_i e; obtain ⟨rfl, -⟩ := e; exact hf i p
    · rfl⟩

theorem view_arr (ρ : Places) (m : St) (a : Nat) : (ρ.view m).arr a = m.read (ρ.at a) := by
  simp only [Places.view, St.arr, Places.at, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  cases ρ[a]? with
  | none => exact slice_zero.symm
  | some r => rfl
theorem rd_view (k : Nat) : rd ((ρ.view m).arr a) k = if k < (ρ.at a).len then rd (m.arr (ρ.at a).a) ((ρ.at a).off + k) else 0 := by
  rw [view_arr]; exact rd_slice
theorem Apart.size (h : Apart W ρ m) (a : Nat) : ((ρ.view m).arr a).size = (ρ.at a).len := by
  rw [view_arr]; exact size_slice (h.inb a)
theorem Apart.read (h : Apart W ρ m) (hr : r.off + r.len ≤ ((ρ.view m).arr r.a).size) : m.read (ρ.ptr r) = (ρ.view m).read r := by
  rw [h.size] at hr
  simp only [St.read, view_arr]
  exact (slice_slice hr).symm
theorem st_ext {s t : St} (hv : s.vars = t.vars) (hn : s.arrs.size = t.arrs.size) (ha : ∀ a, s.arr a = t.arr a) : s = t := by
  obtain ⟨v, A⟩ := s
  obtain ⟨w, B⟩ := t
  obtain rfl : v = w := hv
  congr 1
  refine Array.ext hn fun i h1 h2 => ?_
  simpa [St.arr, Array.getD, h1, h2] using ha i
theorem view_size : (ρ.view m).arrs.size = ρ.length := by simp [Places.view]
theorem at_of_le (h : ρ.length ≤ a) : ρ.at a = ⟨0, 0, 0⟩ := by simp [Places.at, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- A write within the place of a shows in array a and nowhere else. -/
theorem Apart.view_change (h : Apart W ρ m) (hw : W a) (k : Kept (ρ.at a).has m m') (hv : m'.vars = m.vars) {f : Vec → Vec}
    (hs : ∀ A, (f A).size = A.size)
    (hf : ∀ j, j < (ρ.at a).len → rd (f ((ρ.view m).arr a)) j = rd (m'.arr (ρ.at a).a) ((ρ.at a).off + j)) :
    (ρ.view m).change a f = ρ.view m' := by
  refine st_ext hv.symm (by simp [St.change, Places.view]) fun c => ?_
  have h' := h.kept k
  rw [arr_change]
  split
  · rename_i e
    obtain ⟨rfl, -⟩ := e
    exact vec_ext (by rw [hs, h.size, h'.size]) fun j hj => by
      rw [hs, h.size] at hj
      rw [hf j hj, rd_view, if_pos hj]
  · rename_i e
    refine vec_ext (by rw [h.size, h'.size]) fun j hj => ?_
    rw [h.size] at hj
    rw [rd_view, rd_view, if_pos hj, if_pos hj]
    refine (k.same _ _ fun p => ?_).symm
    by_cases e' : a = c
    · subst e'
      rw [view_size] at e
      rw [at_of_le (Nat.le_of_not_lt fun l => e ⟨rfl, l⟩)] at hj
      exact absurd hj (Nat.not_lt_zero _)
    · exact h.sep a c _ _ hw e' p ⟨rfl, Nat.le_add_right .., by omega⟩

theorem lt_of_size {b : Nat} (h : 0 < (m.arr b).size) : b < m.arrs.size := by
  refine Nat.lt_of_not_le fun l => ?_
  simp [St.arr, Array.getD, Nat.not_lt.2 l] at h
theorem arr_change_self {b : Nat} {f : Vec → Vec} (h : 0 < (m.arr b).size) : (m.change b f).arr b = f (m.arr b) := by
  rw [arr_change, if_pos ⟨rfl, lt_of_size h⟩]

theorem Apart.put (h : Apart W ρ m) (hw : W a) {j v : Nat} (hj : j < (ρ.at a).len) :
    Kept (ρ.at a).has m (m.change (ρ.at a).a (wr · ((ρ.at a).off + j) v)) ∧
      (ρ.view m).change a (wr · j v) = ρ.view (m.change (ρ.at a).a (wr · ((ρ.at a).off + j) v)) := by
  have hb := h.inb a
  have k : Kept (ρ.at a).has m (m.change (ρ.at a).a (wr · ((ρ.at a).off + j) v)) :=
    Kept.change m (fun _ => size_wr) fun i p => rd_wr_ne fun e => p ⟨rfl, by omega, by omega⟩
  refine ⟨k, h.view_change hw k rfl (fun _ => size_wr) fun i hi => ?_⟩
  rw [arr_change_self (by omega), rd_wr, rd_wr, h.size, rd_view, if_pos hi]
  by_cases e : i = j
  · rw [if_pos ⟨e, hj⟩, if_pos ⟨by omega, by omega⟩]
  · rw [if_neg fun x => e x.1, if_neg fun x => e (by omega)]

/-- m' holds B at the place of r, and else what m holds. -/
theorem Apart.wrote (h : Apart W ρ m) (hw : W r.a) (hr : r.off + r.len ≤ ((ρ.view m).arr r.a).size) {B : Vec} (hB : B.size = r.len)
    (k : Kept (ρ.ptr r).has m m') (hv : m'.vars = m.vars)
    (hf : ∀ j, j < r.len → rd (m'.arr (ρ.ptr r).a) ((ρ.ptr r).off + j) = rd B j) :
    Kept (ρ.at r.a).has m m' ∧ (ρ.view m).write r B = ρ.view m' := by
  rw [h.size] at hr
  have k' : Kept (ρ.at r.a).has m m' := k.mono fun b i p => by
    simp only [Region.has, Places.ptr] at p ⊢; omega
  refine ⟨k', h.view_change hw k' hv (fun _ => size_splice) fun j hj => ?_⟩
  rw [rd_splice, h.size, hB]
  split
  · rename_i e
    rw [← hf (j - r.off) (by omega)]; congr 1; simp only [Places.ptr]; omega
  · rename_i e
    rw [rd_view, if_pos hj]
    exact (k.same _ _ fun p => e (by simp only [Region.has, Places.ptr] at p; omega)).symm

theorem Apart.write (h : Apart W ρ m) (hw : W r.a) (hr : r.off + r.len ≤ ((ρ.view m).arr r.a).size) {B : Vec} (hB : B.size = r.len) :
    Kept (ρ.at r.a).has m (m.write (ρ.ptr r) B) ∧ (ρ.view m).write r B = ρ.view (m.write (ρ.ptr r) B) := by
  have hb := h.inb r.a
  have hr' := h.size r.a ▸ hr
  refine h.wrote hw hr hB (Kept.change m (fun _ => size_splice) fun i p => rd_splice_out ?_) rfl fun j hj => ?_
  · simp only [Region.has, Places.ptr, true_and] at p ⊢; omega
  · rw [St.write, arr_change_self (by simp only [Places.ptr]; omega)]
    exact rd_splice_add (by omega) (by simp only [Places.ptr]; omega)

/-- A copy in place between places that are equal or do not meet. -/
theorem copy_spec {d s : Region} (hd : d.off + d.len ≤ (m.arr d.a).size) (hl : d.len = s.len)
    (hs : d = s ∨ ∀ b i, d.has b i → ¬s.has b i) :
    (copy d s m).vars = m.vars ∧ Kept d.has m (copy d s m) ∧
      ∀ j, j < d.len → rd ((copy d s m).arr d.a) (d.off + j) = rd (m.arr s.a) (s.off + j) := by
  have key : ∀ n, n ≤ d.len → ∀ t, t = (List.range n).foldl (fun m i => m.change d.a (wr · (d.off + i) (rd (m.arr s.a) (s.off + i)))) m →
      t.vars = m.vars ∧ Kept (fun b i => d.a = b ∧ d.off ≤ i ∧ i < d.off + n) m t ∧
        ∀ j, j < n → rd (t.arr d.a) (d.off + j) = rd (m.arr s.a) (s.off + j) := by
    intro n
    induction n with
    | zero => rintro _ _ rfl; exact ⟨rfl, Kept.refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      rintro hn _ rfl
      rw [foldl_range_succ]
      obtain ⟨h1, h2, h3⟩ := ih (by omega) _ rfl
      generalize List.foldl _ m (List.range n) = t at h1 h2 h3
      have e : rd (t.arr s.a) (s.off + n) = rd (m.arr s.a) (s.off + n) := h2.same _ _ fun p => by
        rcases hs with rfl | hs
        · omega
        · exact hs _ _ ⟨p.1, p.2.1, by omega⟩ ⟨rfl, by omega, by omega⟩
      have z := h2.size d.a
      refine ⟨h1, (h2.mono fun b i p => ⟨p.1, p.2.1, by omega⟩).trans
        (Kept.change t (fun _ => size_wr) fun i p => rd_wr_ne fun x => p ⟨rfl, by omega, by omega⟩), fun j hj => ?_⟩
      rw [arr_change_self (by omega), rd_wr]
      split
      · rename_i x; rw [e]; congr 1; omega
      · exact h3 j (by omega)
  exact key d.len (Nat.le_refl _) _ rfl

theorem Apart.copy (h : Apart W ρ m) {r' : Region} (hw : W r.a) (hr : r.off + r.len ≤ ((ρ.view m).arr r.a).size)
    (hr' : r'.off + r'.len ≤ ((ρ.view m).arr r'.a).size) (hl : r.len = r'.len) (hs : r.a ≠ r'.a ∨ r = r') :
    Kept (ρ.at r.a).has m (copy (ρ.ptr r) (ρ.ptr r') m) ∧
      (ρ.view m).write r ((ρ.view m).read r') = ρ.view (copy (ρ.ptr r) (ρ.ptr r') m) := by
  have hb := h.inb r.a
  have h1 := h.size r.a ▸ hr
  have h2 := h.size r'.a ▸ hr'
  obtain ⟨c1, c2, c3⟩ := copy_spec (m := m) (d := ρ.ptr r) (s := ρ.ptr r') (by simp only [Places.ptr]; omega) hl (by
    rcases hs with hs | rfl
    · exact .inr fun b i p q => h.sep r.a r'.a b i hw hs (by simp only [Region.has, Places.ptr] at p ⊢; omega)
        (by simp only [Region.has, Places.ptr] at q ⊢; omega)
    · exact .inl rfl)
  refine h.wrote hw hr ((size_slice hr').trans hl.symm) c2 c1 fun j hj => ?_
  rw [c3 j hj, ← h.read hr', St.read, rd_slice_lt (hl ▸ hj)]

end Threshold.Lang
