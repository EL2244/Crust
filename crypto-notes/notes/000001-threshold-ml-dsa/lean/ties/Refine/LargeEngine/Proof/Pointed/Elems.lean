import Refine.LargeEngine.Proof.Pointed.Units
/-! # Scalars, rows and elements -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Rust Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)
variable {ρ : Ring}

theorem scalar_eq (h : ρ ≠ .Huge) (a : U64) : scalar ρ a = a.val := by cases ρ <;> first | rfl | exact absurd rfl h
theorem scalar_small (ρ : Ring) {a : U64} (h : a.val < 2 ^ 63) : scalar ρ a = a.val := by cases ρ <;> simp only [scalar, if_pos h]
theorem scalar_self {a : U64} (h : Good ρ a) : IsScalar ρ a (scalar ρ a) := ⟨h, rfl⟩
theorem scalar_congr {a : U64} {x y : ℤ} (h : IsScalar ρ a x) (e : (x : ZMod (pub ρ)) = y) : IsScalar ρ a y := ⟨h.1, h.2.trans e⟩
theorem good_bit (ρ : Ring) {a : U64} (h : a.val ≤ 1) : Good ρ a := by
  cases ρ <;> simp only [Good, q] <;> omega
theorem scalar_bit (ρ : Ring) {a : U64} (h : a.val ≤ 1) : IsScalar ρ a a.val := ⟨good_bit ρ h, by rw [scalar_small ρ (by omega)]⟩
theorem scalar_zero (ρ : Ring) : IsScalar ρ 0#u64 0 := scalar_bit ρ (a := 0#u64) (by simp)
theorem scalar_one (ρ : Ring) : IsScalar ρ 1#u64 1 := scalar_bit ρ (a := 1#u64) (by simp)
theorem scalar_Q {a : U64} (h : a.val < q) : IsScalar .Q a a.val := ⟨h, rfl⟩
/-- A word that is zero stands for zero. -/
theorem zero_of_scalar {a : U64} {x : ℤ} (h : IsScalar ρ a x) (z : a.val = 0) : (x : ZMod (pub ρ)) = 0 := by
  rw [← h.2, scalar_small ρ (by omega), z]; simp

theorem row_iff {a : List U64} {f : ℕ → ℤ} : IsRow ρ a f ↔ ∀ c < a.length, IsScalar ρ a[c]! (f c) :=
  forall_congr' fun c => forall_congr' fun h => by rw [getElem!_pos a c h]
theorem row_eight {a : Element} {f : ℕ → ℤ} : IsRow ρ a.val f ↔ ∀ c < 8, IsScalar ρ a.val[c]! (f c) := by
  rw [row_iff, show a.val.length = 8 from a.property]
theorem row_congr {a : List U64} {f g : ℕ → ℤ} (h : IsRow ρ a f) (e : ∀ c < a.length, (f c : ZMod (pub ρ)) = g c) : IsRow ρ a g :=
  fun c hc => scalar_congr (h c hc) (e c hc)
theorem row_good {a : List U64} {f : ℕ → ℤ} (h : IsRow ρ a f) : ∀ c ∈ a, Good ρ c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact (h i hi).1
theorem row_self {a : List U64} (h : ∀ c ∈ a, Good ρ c) : IsRow ρ a fun c => scalar ρ a[c]! :=
  row_iff.2 fun c hc => scalar_self (h _ (by rw [getElem!_pos a c hc]; exact List.getElem_mem hc))
theorem elem_at {a : Element} {y : Pt ρ} (h : IsElem ρ a y) {c : ℕ} (hc : c < 8) : IsScalar ρ a.val[c]! (coord ρ y c) := row_eight.1 h c hc
/-- A row with zeros from `coords ρ` on is an element. -/
theorem elem_of_row {a : Element} {f : ℕ → ℤ} {y : Pt ρ} (h : IsRow ρ a.val f) (e : elem ρ f = y)
    (past : ∀ c, coords ρ ≤ c → c < 8 → (f c : ZMod (pub ρ)) = 0) : IsElem ρ a y := by
  refine row_congr h fun c hc => ?_
  by_cases lt : c < coords ρ
  · rw [← e, coord_elem_mod f lt]
  · rw [past c (by omega) (hc.trans_eq a.property), coord_past y (by omega), Int.cast_zero]
theorem elem_of_full (ne : ρ ≠ .Q) {a : Element} {f : ℕ → ℤ} (h : IsRow ρ a.val f) : IsElem ρ a (elem ρ f) :=
  elem_of_row h rfl fun c h1 h2 => by rw [coords_eq ne] at h1; omega
theorem elem_unique {a : Element} {x y : Pt ρ} (h : IsElem ρ a x) (h' : IsElem ρ a y) : x = y :=
  point_ext fun c hc => by
    have lt := hc.trans_le (coords_le ρ)
    rw [← (elem_at h lt).2, (elem_at h' lt).2]
theorem elems_length {a : List Element} {y : List (Pt ρ)} (h : AreElems ρ a y) : a.length = y.length := h.length_eq
theorem elems_at {a : List Element} {y : List (Pt ρ)} (h : AreElems ρ a y) {i : ℕ} (hi : i < y.length) : IsElem ρ a[i]! (y.getD i 0) := by
  have hi' := hi.trans_eq (elems_length h).symm
  rw [getElem!_pos a i hi', List.getD_eq_getElem _ _ hi]
  exact List.Forall₂.get h hi' hi
theorem elems_of {a : List Element} {y : List (Pt ρ)} (l : a.length = y.length) (h : ∀ i < y.length, IsElem ρ a[i]! (y.getD i 0)) :
    AreElems ρ a y := by
  refine List.forall₂_of_length_eq_of_get l fun i h1 h2 => ?_
  have := h i h2
  rwa [getElem!_pos a i h1, List.getD_eq_getElem _ _ h2] at this

/-! ## Weights -/
section
variable {R : Type} [CommRing R]
theorem inverse_product (s : Finset ℕ) (f : ℕ → R) : Ring.inverse (∏ k ∈ s, f k) = ∏ k ∈ s, Ring.inverse (f k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [prod_insert h, prod_insert h, Ring.mul_inverse_rev, ih, mul_comm]
/-- A weight from one inverse, the factors before node i and those after it. -/
theorem weightAt_eq (nodes : List R) (x : R) {i : ℕ} (h : i < nodes.length) : weightAt nodes x i =
    Ring.inverse (∏ k ∈ (range nodes.length).erase i, (nodes.getD i 0 - nodes.getD k 0)) *
      ((∏ k ∈ range i, (x - nodes.getD k 0)) * ∏ k ∈ Ico (i + 1) nodes.length, (x - nodes.getD k 0)) := by
  rw [weightAt, prod_mul_distrib, inverse_product, mul_comm, ← prod_union (by simp only [disjoint_left, mem_range, mem_Ico]; omega)]
  congr 2
  ext k
  simp only [mem_erase, mem_range, mem_union, mem_Ico]
  omega
theorem weightTable_length (nodes targets : List R) : (weightTable nodes targets).length = targets.length * nodes.length := by
  simp [weightTable, List.length_flatMap]
theorem weightTable_succ (nodes targets : List R) {k : ℕ} (h : k < targets.length) : weightTable nodes (targets.take (k + 1)) =
    weightTable nodes (targets.take k) ++ (List.range nodes.length).map (weightAt nodes (targets.getD k 0)) := by
  rw [weightTable, weightTable, List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  simp
theorem weightTable_at (nodes targets : List R) {r k : ℕ} (hr : r < targets.length) (hk : k < nodes.length) :
    (weightTable nodes targets).getD (r * nodes.length + k) 0 = weightAt nodes (targets.getD r 0) k := by
  induction targets generalizing r with
  | nil => simp at hr
  | cons x l ih =>
    rw [weightTable, List.flatMap_cons]
    cases r with
    | zero => rw [List.getD_append _ _ _ _ (by simpa using hk)]; simp [hk]
    | succ r =>
      rw [List.getD_append_right _ _ _ _ (by simp [Nat.succ_mul]; omega), List.getD_cons_succ, ← ih (by simpa using hr), weightTable]
      congr 1
      simp [Nat.succ_mul]; omega
end

/-! ## Matrices of points act on points -/
theorem sum_blocks {M : Type} [AddCommMonoid M] (n w : ℕ) (f : ℕ → M) : ∑ c ∈ range (n * w), f c = ∑ k ∈ range n, ∑ d ∈ range w, f (k * w + d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
theorem block_div {w d : ℕ} (k : ℕ) (h : d < w) : (k * w + d) / w = k := by
  rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
theorem block_mod {w d : ℕ} (k : ℕ) (h : d < w) : (k * w + d) % w = d := by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
theorem expand_val (y : List (Pt ρ)) (cols r k : ℕ) {c d : ℕ} (hc : c < coords ρ) (hd : d < coords ρ) :
    (expand ρ y cols).val (r * coords ρ + c) (k * coords ρ + d) = coord ρ (y.getD (r * cols + k) 0 * zed ρ ^ d) c := by
  simp only [expand, block_div _ hc, block_div _ hd, block_mod _ hc, block_mod _ hd]
theorem expand_times (y : List (Pt ρ)) (cols : ℕ) (g : Grid) (r i : ℕ) :
    ((expand ρ y cols).times g).point ρ r i = ∑ k ∈ range cols, y.getD (r * cols + k) 0 * g.point ρ k i := by
  rw [← elem_coord (∑ k ∈ range cols, _)]
  refine elem_congr fun c hc => ?_
  rw [coord_sum]
  simp only [Mat.times, Grid.point, coord_mul_elem]
  rw [show (expand ρ y cols).cols = cols * coords ρ from rfl, sum_blocks]
  push_cast
  exact sum_congr rfl fun k _ => sum_congr rfl fun d hd => by rw [expand_val y cols r k hc (mem_range.1 hd)]

end Refine.LargeEngine.Proof
