import Refine.SeedEngine.Proof.Check.Laws
import SeedEngine.Proof.CheckLevel
/-! # Levels on lists -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open _root_.SeedEngine
open Finset hiding fold
variable {R : Type} [CommRing R] {C : Checks R}

theorem upto_zero {b : ℕ} (h : 0 < b) : upto 0 b = 0 := by unfold upto; exact Nat.div_eq_of_lt (by omega)
theorem upto_one (n : ℕ) : upto n 1 = n := by simp [upto]
theorem upto_le (n : ℕ) {b : ℕ} (h : 0 < b) : upto n b ≤ n := by
  unfold upto
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Nat.div_eq_of_lt (by omega)).le
  · refine Nat.div_le_of_le_mul ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
    have : 1 + n + (1 + b) - 1 = 1 + n + b := by omega
    rw [this]; nlinarith [Nat.zero_le (n * b)]
theorem upto_pos {n b : ℕ} (hn : 0 < n) (h : 0 < b) : 0 < upto n b := Nat.div_pos (by omega) h
theorem le_mul_upto (n : ℕ) {b : ℕ} (h : 0 < b) : n ≤ b * upto n b := by
  have := Nat.div_add_mod (n + b - 1) b
  have := Nat.mod_lt (n + b - 1) h
  unfold upto; omega
theorem mul_upto_lt (n : ℕ) {b : ℕ} (h : 0 < b) : b * upto n b < n + b := by
  have := Nat.mul_div_le (n + b - 1) b
  unfold upto; omega
theorem upto_le_of {n b c : ℕ} (h : 0 < b) (hc : n ≤ b * c) : upto n b ≤ c := by
  have := mul_upto_lt n h
  by_contra k
  have : b * (c + 1) ≤ b * upto n b := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at this; omega

theorem getD_range_map (n : ℕ) (g : ℕ → R) (k : ℕ) : ((List.range n).map g).getD k 0 = if k < n then g k else 0 := by
  split <;> simp [List.getD_eq_getElem?_getD, *]
theorem ext_getD {a b : List R} (hl : a.length = b.length) (h : ∀ k < a.length, a.getD k 0 = b.getD k 0) : a = b :=
  List.ext_getElem hl fun k h1 h2 => by
    have := h k h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
theorem dot_getD (a b : List R) {n : ℕ} (h : min a.length b.length ≤ n) : dot a b = ∑ k ∈ range n, a.getD k 0 * b.getD k 0 := by
  induction a generalizing b n with
  | nil => simp [dot]
  | cons x a ih =>
    cases b with
    | nil => simp [dot]
    | cons y b =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
      have := ih b (n := n) (by simp at h ⊢; omega)
      rw [sum_range_succ', dot, List.zipWith_cons_cons, List.sum_cons, add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← this, dot]
theorem dot_append {a b c d : List R} (h : a.length = c.length) : dot (a ++ b) (c ++ d) = dot a c + dot b d := by
  simp [dot, List.zipWith_append h]
@[simp] theorem blend_length (w : List R) (B : ℕ) (v : List R) : (blend w B v).length = B := by simp [blend]
theorem blend_getD (w : List R) {B k : ℕ} (v : List R) (h : k < B) :
    (blend w B v).getD k 0 = ∑ m ∈ range w.length, w.getD m 0 * v.getD (m * B + k) 0 := by rw [blend, getD_range_map, if_pos h]
theorem blend_one {B : ℕ} {v : List R} (h : v.length = B) : blend [1] B v = v :=
  ext_getD (by simp [h]) fun k hk => by rw [blend_getD _ _ (by simpa using hk)]; simp

theorem lay_block {s s' k : ℕ} (a b : List R) (m : ℕ) (h : k < s + s') :
    lay s s' a b (m * (s + s') + k) = if k < s then a.getD (m * s + k) 0 else b.getD (m * s' + (k - s)) 0 := by
  have e1 : (m * (s + s') + k) % (s + s') = k := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  have e2 : (m * (s + s') + k) / (s + s') = m := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
  rw [lay, e1, e2]
theorem sum_lay (s s' : ℕ) (a b c d : List R) (m n : ℕ) :
    ∑ k ∈ range (s + s'), lay s s' a b (m * (s + s') + k) * lay s s' c d (n * (s + s') + k) = cross a c s m n + cross b d s' m n := by
  rw [sum_range_add, cross, cross]
  congr 1 <;> refine sum_congr rfl fun k hk => ?_ <;> have := mem_range.1 hk
  · rw [lay_block _ _ _ (by omega), lay_block _ _ _ (by omega), if_pos this, if_pos this]
  · rw [lay_block _ _ _ (by omega), lay_block _ _ _ (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
/-- The products of blocks m and n in both parts. -/
def both (C : Checks R) (p : Parts R) (b m n : ℕ) : R := cross p.xs p.ys (p.near C b) m n + cross p.xw p.yw (p.far b) m n
theorem part_node (h : Nodes C.nodes) (p : Parts R) {b m : ℕ} (hb : b ≤ 15) (hm : m < b) :
    (p.laid C b).part C.nodes b (p.size C b) (C.nodes m) () = both C p b m m := by
  simp only [Triple.part, SeedEngine.inner, SeedEngine.Proof.Check.fold_node h hb hm]
  exact sum_lay ..
theorem part_at (p : Parts R) (b : ℕ) (z : R) : (p.laid C b).part C.nodes b (p.size C b) z () =
    ∑ m ∈ range b, lag C.nodes b m z * ∑ n ∈ range b, lag C.nodes b n z * both C p b m n := by
  simp only [Triple.part, SeedEngine.inner, fold, sum_mul_sum]
  simp only [both, ← sum_lay, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun k _ => by simp only [Parts.laid, Parts.size]; ring
/-- A form reads two products of a pair only through their sum. -/
theorem sum_pairs (a : ℕ → R) (c : ℕ → ℕ → R) (b : ℕ) :
    ∑ m ∈ range b, a m * ∑ n ∈ range b, a n * (if m = n then c m m else if m < n then c m n + c n m else 0) =
      ∑ m ∈ range b, a m * ∑ n ∈ range b, a n * c m n := by
  have e : ∀ m n, a m * (a n * (if m = n then c m m else if m < n then c m n + c n m else 0)) =
      (if m ≤ n then a m * (a n * c m n) else 0) + if m < n then a n * (a m * c n m) else 0 := fun m n => by
    rcases lt_trichotomy m n with h | rfl | h
    · rw [if_neg h.ne, if_pos h, if_pos h.le, if_pos h]; ring
    · simp
    · rw [if_neg h.ne', if_neg h.not_gt, if_neg h.not_ge, if_neg h.not_gt]; ring
  simp only [mul_sum, e, sum_add_distrib]
  rw [sum_comm (f := fun m n => if m < n then a n * (a m * c n m) else 0), ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : m ≤ n
  · rw [if_pos h, if_neg h.not_gt, add_zero]
  · rw [if_neg h, if_pos (not_le.1 h), zero_add]

/-- The weights of the nodes at z. -/
def basisAt (C : Checks R) (b : ℕ) (z : R) : List R := (List.range b).map fun j => lag C.nodes b j z
theorem fold_near {s s' k : ℕ} (a c : List R) (b : ℕ) (z : R) (h : k < s) :
    fold C.nodes b (s + s') (lay s s' a c) z k = (blend (basisAt C b z) s a).getD k 0 := by
  rw [blend_getD _ _ h, fold, basisAt, List.length_map, List.length_range]
  exact sum_congr rfl fun m hm => by rw [lay_block _ _ _ (by omega), if_pos h, getD_range_map, if_pos (mem_range.1 hm)]
theorem fold_far {s s' k : ℕ} (a c : List R) (b : ℕ) (z : R) (h : k < s') :
    fold C.nodes b (s + s') (lay s s' a c) z (s + k) = (blend (basisAt C b z) s' c).getD k 0 := by
  rw [blend_getD _ _ h, fold, basisAt, List.length_map, List.length_range]
  exact sum_congr rfl fun m hm => by
    rw [lay_block _ _ _ (by omega), if_neg (by omega), getD_range_map, if_pos (mem_range.1 hm), Nat.add_sub_cancel_left]
theorem map_near (s s' : ℕ) (a c : List R) (b : ℕ) (z : R) :
    (List.range s).map (fold C.nodes b (s + s') (lay s s' a c) z) = blend (basisAt C b z) s a :=
  ext_getD (by simp) fun k hk => by
    have hk : k < s := by simpa using hk
    rw [getD_range_map, if_pos hk, fold_near _ _ _ _ hk]
theorem map_far (s s' : ℕ) (a c : List R) (b : ℕ) (z : R) :
    (List.range' s s').map (fold C.nodes b (s + s') (lay s s' a c) z) = blend (basisAt C b z) s' c :=
  ext_getD (by simp) fun k hk => by
    have hk : k < s' := by simpa using hk
    rw [List.range'_eq_map_range, List.map_map, getD_range_map, if_pos hk, Function.comp, fold_far _ _ _ _ hk]
theorem map_all (s s' : ℕ) (a c : List R) (b : ℕ) (z : R) : (List.range' 0 (s + s')).map (fold C.nodes b (s + s') (lay s s' a c) z) =
    blend (basisAt C b z) s a ++ blend (basisAt C b z) s' c := by
  rw [← List.range'_append_1, List.map_append, ← List.range_eq_range', Nat.zero_add, map_near, map_far]
/-- The new Z. -/
def nextZ (C : Checks R) (b : ℕ) (kept : List R) (z old : R) : R :=
  lag C.nodes (2 * b - 1) 0 z * (old - ∑ m ∈ Ico 1 b, kept.getD (m - 1) 0) + ∑ m ∈ Ico 1 (2 * b - 1), lag C.nodes (2 * b - 1) m z * kept.getD (m - 1) 0
theorem next_apart (p : Parts R) (b : ℕ) (kept : List R) (z : R) : p.next C b true kept z =
    ⟨blend (basisAt C b z) (p.near C b) p.xs, blend (basisAt C b z) (p.near C b) p.ys, blend (basisAt C b z) (p.far b) p.xw,
      blend (basisAt C b z) (p.far b) p.yw, nextZ C b kept z p.z⟩ := by
  simp only [Parts.next, Parts.laid, Parts.size, Triple.next, if_true, Nat.add_sub_cancel_left, map_near, map_far, nextZ]
  congr 1; ring
theorem next_joined (p : Parts R) (b : ℕ) (kept : List R) (z : R) : p.next C b false kept z =
    ⟨[], [], blend (basisAt C b z) (p.near C b) p.xs ++ blend (basisAt C b z) (p.far b) p.xw,
      blend (basisAt C b z) (p.near C b) p.ys ++ blend (basisAt C b z) (p.far b) p.yw, nextZ C b kept z p.z⟩ := by
  simp only [Parts.next, Parts.laid, Parts.size, Triple.next, Bool.false_eq_true, if_false, Nat.sub_zero, map_all, nextZ, if_true,
    List.range_zero, List.map_nil]
  congr 1; ring
theorem cross_zero (a b : List R) {s : ℕ} (h : min a.length b.length ≤ s) : cross a b s 0 0 = dot a b := by
  rw [dot_getD a b h, cross]; simp
theorem error_eq (p : Parts R) (h : C.pack ∣ p.xs.length) : p.error C = dot p.xs p.ys + dot p.xw p.yw - p.z := by
  have e1 : p.near C 1 = p.xs.length := by rw [Parts.near, upto_one, Nat.mul_div_cancel' h]
  have e2 : p.far 1 = p.xw.length := upto_one _
  have := sum_lay (p.near C 1) (p.far 1) p.xs p.xw p.ys p.yw 0 0
  simp only [Nat.zero_mul, Nat.zero_add] at this
  rw [cross_zero _ _ (by omega), cross_zero _ _ (by omega)] at this
  simp only [Parts.error, Triple.error, SeedEngine.inner, Parts.laid, Parts.size, univ_unique, sum_singleton, this]
/-- With no group left, the first entries are those of the other part. -/
theorem first_entry (p : Parts R) (h : p.xs = []) :
    (p.laid C 1).X () 0 = p.xw.getD 0 0 ∧ (p.laid C 1).Y () 0 = p.yw.getD 0 0 := by
  have e1 : p.near C 1 = 0 := by simp [Parts.near, h, upto_one]
  simp [Parts.laid, lay, e1]

end Refine.SeedEngine.Batch.Check.Proof
