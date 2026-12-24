import Refine.SeedEngine.Proof.Check.Math
import Refine.SeedEngine.Proof.Plan
/-! # Cells, writes and wipes of lists of elements -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}

theorem Are.length {l : List T} {y : List R} (h : Are good el l y) : l.length = y.length := by rw [← h.2, List.length_map]
theorem are_self {l : List T} (h : ∀ a ∈ l, good a) : Are good el l (l.map el) := ⟨h, rfl⟩
theorem are_nil : Are good el [] [] := ⟨by simp, rfl⟩
theorem Are.append {a b : List T} {x y : List R} (h : Are good el a x) (h' : Are good el b y) : Are good el (a ++ b) (x ++ y) :=
  ⟨fun c hc => (List.mem_append.1 hc).elim (h.1 c) (h'.1 c), by rw [List.map_append, h.2, h'.2]⟩
theorem Are.push {a : List T} {x : List R} {c : T} {y : R} (h : Are good el a x) (h' : Is good el c y) : Are good el (a ++ [c]) (x ++ [y]) :=
  h.append ⟨by simpa using h'.1, by simp [h'.2]⟩
theorem Are.get {l : List T} {y : List R} (h : Are good el l y) {i : ℕ} (hi : i < l.length) : Is good el l[i] (y.getD i 0) :=
  ⟨h.1 _ (List.getElem_mem hi), by rw [← h.2, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]⟩
theorem Are.set {l : List T} {y : List R} (h : Are good el l y) {c : T} {z : R} (h' : Is good el c z) (i : ℕ) :
    Are good el (l.set i c) (y.set i z) :=
  ⟨fun a ha => (List.mem_or_eq_of_mem_set ha).elim (h.1 a) fun e => e ▸ h'.1, by rw [List.map_set, h.2, h'.2]⟩
theorem Are.take {l : List T} {y : List R} (h : Are good el l y) (n : ℕ) : Are good el (l.take n) (y.take n) :=
  ⟨fun a ha => h.1 a (List.mem_of_mem_take ha), by rw [List.map_take, h.2]⟩
theorem Are.drop {l : List T} {y : List R} (h : Are good el l y) (n : ℕ) : Are good el (l.drop n) (y.drop n) :=
  ⟨fun a ha => h.1 a (List.mem_of_mem_drop ha), by rw [List.map_drop, h.2]⟩
theorem are_replicate {c : T} {z : R} (h : Is good el c z) (n : ℕ) : Are good el (List.replicate n c) (List.replicate n z) :=
  ⟨fun a ha => List.eq_of_mem_replicate ha ▸ h.1, by rw [List.map_replicate, h.2]⟩
theorem Grows.are {a b : List T} {x y : List R} (h : Grows good el a b y) (h' : Are good el a x) : Are good el b (x ++ y) := by
  obtain ⟨v, rfl, hv⟩ := h; exact h'.append hv
theorem _root_.Refine.SeedEngine.Batch.Regular.base {P : Plan} (h : Regular P) : All.Base P := ⟨h.terms, fun w hw => (h.nodes w hw).2.2.1⟩
theorem grows_nil (a : List T) : Grows good el a a [] := ⟨[], by simp, are_nil⟩
/-- Only values modulo 2^n and the two primes have stars. -/
theorem no_star {P : Plan} {F : Form} {r : Ring} {c : ℕ} (h : FormOk P F r c) (hz : ∀ n, r ≠ .Z n) (hp : r ≠ .P) (hl : r ≠ .Large) :
    F.star = none := by
  cases e : F.star with
  | none => rfl
  | some a =>
    obtain ⟨_, -, ⟨⟨n, k⟩, -⟩ | ⟨k, -⟩⟩ := h.1 a e
    exacts [absurd k (hz n), (k.elim hp hl).elim]
theorem no_stars {P : Plan} {x L} (h : Small C P x L) (hz : ∀ n, C.small ≠ .Z n) (hp : C.small ≠ .P) (hl : C.small ≠ .Large) (w : List R)
    (u v : List T) :
    Grows good el u u (starLefts C x.points (L, w)) ∧ Grows good el v v (starRights C x.points (L, w)) := by
  simp only [starLefts, starRights, no_star h.form.1 hz hp hl]
  exact ⟨grows_nil _, grows_nil _⟩
theorem getD_set (l : List R) (i j : ℕ) (z : R) : (l.set i z).getD j 0 = if i = j ∧ i < l.length then z else l.getD j 0 := by
  by_cases e : i = j
  · subst e
    by_cases h : i < l.length <;> simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne e, e]
theorem getD_drop (l : List R) (n j : ℕ) : (l.drop n).getD j 0 = l.getD (n + j) 0 := by simp [List.getD_eq_getElem?_getD]
theorem getD_take (l : List R) (n j : ℕ) : (l.take n).getD j 0 = if j < n then l.getD j 0 else 0 := by
  split <;> simp [List.getD_eq_getElem?_getD, *]
theorem getD_past {l : List R} {j : ℕ} (h : l.length ≤ j) : l.getD j 0 = 0 := List.getD_eq_default _ _ h

/-- Reading a cell of a slice or a vector of elements. -/
theorem slice_is {s : Slice T} {y : List R} (h : Are good el s.val y) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i ⦃ r => Is good el r (y.getD i.val 0) ⦄ :=
  spec_mono (Slice.index_usize_spec s i hi) fun _ e => e ▸ h.get hi
theorem vec_is {s : alloc.vec.Vec T} {y : List R} (h : Are good el s.val y) (i : Usize) (hi : i.val < s.val.length) :
    Batch.Proof.cell s i ⦃ r => Is good el r (y.getD i.val 0) ⦄ := by
  exact spec_mono (alloc.vec.Vec.index_usize_spec s i hi) fun _ e => e ▸ h.get hi

section Laws
variable {I : check.Whole T} (h : WholeLaws C good el I)
include h
theorem WholeLaws.plus' {a b x y} (ha : Is good el a x) (hb : Is good el b y) : I.plus a b ⦃ r => Is good el r (x + y) ⦄ :=
  ha.2 ▸ hb.2 ▸ h.plus a b ha.1 hb.1
theorem WholeLaws.minus' {a b x y} (ha : Is good el a x) (hb : Is good el b y) : I.minus a b ⦃ r => Is good el r (x - y) ⦄ :=
  ha.2 ▸ hb.2 ▸ h.minus a b ha.1 hb.1
theorem WholeLaws.times' {a b x y} (ha : Is good el a x) (hb : Is good el b y) : I.times a b ⦃ r => Is good el r (x * y) ⦄ :=
  ha.2 ▸ hb.2 ▸ h.times a b ha.1 hb.1
theorem WholeLaws.dot' {a b : Slice T} {x y} (ha : Are good el a.val x) (hb : Are good el b.val y) (e : a.val.length = b.val.length) :
    I.dot a b ⦃ r => Is good el r (SeedEngine.dot x y) ⦄ := ha.2 ▸ hb.2 ▸ h.dot a b ha.1 hb.1 e
theorem WholeLaws.each (l : List T) : ∃ m, zeroize.each (zeroize.Zeroize.Blanket.zeroize I.zeroizeDefaultIsZeroesInst) l = ok m := by
  obtain ⟨z, hz, -⟩ := h.zero
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons x l ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨⟨z :: m.val, by simp [m.property]⟩, by simp only [zeroize.each, zeroize.Zeroize.Blanket.zeroize, hz, bind_tc_ok] at hm ⊢; rw [hm, bind_tc_ok]⟩
theorem WholeLaws.wipe_vec (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket I.zeroizeDefaultIsZeroesInst) v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := h.each v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
theorem WholeLaws.wipe_array {N : Usize} (v : Array T N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket I.zeroizeDefaultIsZeroesInst) v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := h.each v.val
  simp [Array.Insts.ZeroizeZeroize.zeroize, hm]
theorem WholeLaws.wipe_slice (v : Slice T) :
    Slice.Insts.ZeroizeZeroize.zeroize I.zeroizeDefaultIsZeroesInst v ⦃ r => r.val.length = v.val.length ⦄ := by
  obtain ⟨m, hm⟩ := h.each v.val
  simp [Slice.Insts.ZeroizeZeroize.zeroize, hm, m.property]
theorem WholeLaws.wipe (a : T) : zeroize.Zeroize.Blanket.zeroize I.zeroizeDefaultIsZeroesInst a ⦃ _ => True ⦄ := by
  obtain ⟨z, hz, -⟩ := h.zero
  simp [zeroize.Zeroize.Blanket.zeroize, hz]
end Laws

end Refine.SeedEngine.Batch.Check.Proof
