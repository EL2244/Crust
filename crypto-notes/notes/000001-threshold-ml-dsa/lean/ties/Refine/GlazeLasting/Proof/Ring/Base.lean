import Refine.GlazeLasting.Statement.Arith
import Refine.MoulinCore.Proof.Secret
import Rust.Std.Spec
/-! # Lists of residues and of groups of four, place by place -/
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset

theorem get_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (a : α) : (l.set i a)[j]! = if j = i ∧ i < l.length then a else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h; by_cases h' : i < l.length <;> simp [h']
  · simp [h, Ne.symm h]
theorem getD_bang (v : List ZQ) (i : ℕ) : v.getD i 0 = v[i]! := by simp [List.getElem!_eq_getElem?_getD]; rfl
theorem bang_far (v : List ZQ) {i : ℕ} (h : v.length ≤ i) : v[i]! = 0 := by rw [← getD_bang, List.getD_eq_default _ _ h]
theorem map_range_get {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h)]; simp

/-- The list has n places, and place i holds f i. -/
def Pt (x : List zq.Zq) (n : ℕ) (f : ℕ → ZQ) : Prop := x.length = n ∧ ∀ i < n, IsZ x[i]! (f i)
variable {x : List zq.Zq} {n : ℕ} {f g : ℕ → ZQ} {v : List ZQ}
theorem Pt.congr (h : Pt x n f) (e : ∀ i < n, f i = g i) : Pt x n g := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Pt.areZ (h : Pt x n f) : AreZ x ((List.range n).map f) := by
  refine List.forall₂_iff_get.2 ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  have := h.2 i (h.1 ▸ h1)
  rw [getElem!_pos x i h1] at this
  simpa using this
theorem AreZ.pt (h : AreZ x v) : Pt x v.length (v[·]!) := by
  obtain ⟨h1, h2⟩ := List.forall₂_iff_get.1 h
  refine ⟨h1, fun i hi => ?_⟩
  show IsZ x[i]! v[i]!
  rw [getElem!_pos x i (h1 ▸ hi), getElem!_pos v i hi]
  exact h2 i (h1 ▸ hi) hi
theorem AreZ.len (h : AreZ x v) : x.length = v.length := h.pt.1
theorem Pt.areZ' (h : Pt x n f) (hl : v.length = n) (e : ∀ i < n, f i = v[i]!) : AreZ x v := by
  have : v = (List.range n).map f := List.ext_getElem (by simp [hl]) fun i h1 h2 => by
    rw [List.getElem_map, List.getElem_range, e i (hl ▸ h1), getElem!_pos v i h1]
  exact this ▸ h.areZ
theorem Pt.set (h : Pt x n f) (i : ℕ) {a : zq.Zq} {b : ZQ} (hab : IsZ a b) : Pt (x.set i a) n fun k => if k = i then b else f k := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  rw [get_set]
  by_cases e : k = i
  · rw [if_pos ⟨e, by rw [h.1]; omega⟩]; simpa [e] using hab
  · simpa [e] using h.2 k hk
theorem Pt.replicate {z : zq.Zq} (hz : IsZ z 0) (n : ℕ) : Pt (List.replicate n z) n fun _ => 0 :=
  ⟨by simp, fun i hi => by rw [getElem!_pos _ i (by simpa using hi)]; simpa using hz⟩
theorem Pt.slice (h : Pt x n f) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : Pt (x.slice a b) (b - a) fun i => f (a + i) := by
  have := h.1
  refine ⟨by simp [List.slice]; omega, fun i hi => ?_⟩
  rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; exact h.2 _ (by omega)

theorem IsFour.mono {b b' y u} (h : IsFour b y u) (e : b ≤ b') : IsFour b' y u := fun l hl => ⟨fun i hi => ((h l hl).1 i hi).trans_le e, (h l hl).2⟩
theorem IsFour.congr {b y u w} (h : IsFour b y u) (e : ∀ l < 4, u l = w l) : IsFour b y w := fun l hl => ⟨(h l hl).1, e l hl ▸ (h l hl).2⟩
theorem IsSums.congr {b y u w} (h : IsSums b y u) (e : ∀ l < 4, u l = w l) : IsSums b y w := fun l hl => ⟨(h l hl).1, e l hl ▸ (h l hl).2⟩

theorem degree_val : params.DEGREE.val = 256 := by unfold params.DEGREE; rfl
theorem width_val : params.WIDTH.val = 12 := by unfold params.WIDTH; rfl
theorem columns_val : params.COLUMNS.val = 31 := by unfold params.COLUMNS; rfl
theorem lanes_val : zq.four.LANES.val = 4 := by unfold zq.four.LANES; rfl
theorem opened_eq : params.OPENED = ok 23#usize := by
  obtain ⟨r, e, h⟩ : ∃ r, params.OPENED = ok r ∧ r.val = 23 := spec_imp_exists (by
    unfold params.OPENED; have := width_val; step as ⟨i, hi⟩; step as ⟨j, hj⟩; omega)
  rw [e]; congr 1; exact UScalar.eq_of_val_eq h
theorem free_eq : params.FREE = ok 22#usize := by
  obtain ⟨r, e, h⟩ : ∃ r, params.FREE = ok r ∧ r.val = 22 := spec_imp_exists (by
    unfold params.FREE; rw [opened_eq]; simp only [bind_tc_ok]; step as ⟨j, hj⟩; omega)
  rw [e]; congr 1; exact UScalar.eq_of_val_eq h
theorem zeros_spec (z : zq.Zq) (n : Usize) : alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone z n ⦃ r => r.val = List.replicate n.val z ⦄ := by
  step as ⟨r, hr⟩ <;> first | exact hr | rfl
theorem fours_spec (z : zq.four.Four) (n : Usize) : alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone z n ⦃ r => r.val = List.replicate n.val z ⦄ := by
  step as ⟨r, hr⟩ <;> first | exact hr | rfl

section
variable [L : Quad.Laws]
theorem gather_pt {s : Slice zq.Zq} (h : Pt s.val n f) (first step : Usize) (fit : first.val + step.val * 3 ≤ Usize.max) :
    zq.four.Four.gather s first step ⦃ r => IsFour (2 ^ 27) r fun l => if first.val + step.val * l < n then f (first.val + step.val * l) else 0 ⦄ := by
  refine spec_mono (L.gather s first step h.areZ fit) fun r hr => hr.congr fun l _ => ?_
  rw [getD_bang]; split_ifs with c
  · exact map_range_get f c
  · exact bang_far _ (by simpa using c)
theorem at_pt {s : Slice zq.Zq} (h : Pt s.val n f) (first : Usize) (fit : first.val + 4 ≤ n) :
    zq.four.Four.at s first ⦃ r => IsFour (2 ^ 27) r fun l => f (first.val + l) ⦄ :=
  spec_mono (L.part s first h.areZ (fit.trans_eq h.1.symm)) fun r hr => hr.congr fun l _ => map_range_get f (by omega)
theorem scatter_pt {s : Slice zq.Zq} {y w} (h : Pt s.val n f) (hy : IsFour (2 ^ 32) y w) (first step : Usize) (h0 : 0 < step.val)
    (fit : first.val + step.val * 3 ≤ Usize.max) (e1 : ∀ l < 4, first.val + step.val * l < n → g (first.val + step.val * l) = w l)
    (e2 : ∀ i < n, (∀ l < 4, i ≠ first.val + step.val * l) → g i = f i) : y.scatter s first step ⦃ r => Pt r.val n g ⦄ := by
  refine spec_mono (L.scatter s first step hy h0 fit) fun r ⟨h1, h2, h3⟩ => ⟨h1.trans h.1, fun i hi => ?_⟩
  by_cases c : ∀ l < 4, i ≠ first.val + step.val * l
  · rw [h3 i c, e2 i hi c]; exact h.2 i hi
  · push Not at c
    obtain ⟨l, hl, rfl⟩ := c
    rw [e1 l hl hi]; exact h2 l hl (hi.trans_eq h.1.symm)
end
end Refine.GlazeLasting
