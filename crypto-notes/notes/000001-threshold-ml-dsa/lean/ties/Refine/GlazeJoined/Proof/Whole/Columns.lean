import Refine.GlazeJoined.Proof.Whole.Poly
import Refine.GlazeJoined.Proof.Arg.Solve
/-! # The values of the columns at a point -/
noncomputable section
namespace Refine.GlazeJoined.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample)
open Polynomial (C X)
open scoped Polynomial

theorem getD_rng {α : Type} (f : ℕ → α) (d : α) {n i : ℕ} (h : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]
theorem lifted (y : F) (f : ℕ → F) (d n : ℕ) : ∑ r ∈ range (d + n), y ^ r * (if d ≤ r then f (r - d) else 0) = y ^ d * ∑ i ∈ range n, y ^ i * f i := by
  rw [sum_range_add, sum_eq_zero fun r m => by rw [if_neg (by have := mem_range.1 m; omega), mul_zero], zero_add, mul_sum]
  exact sum_congr rfl fun i _ => by rw [if_pos (Nat.le_add_right ..), Nat.add_sub_cancel_left, pow_add, mul_assoc]
theorem shorter (y : F) (f : ℕ → F) (p n : ℕ) (h : ∀ i, p ≤ i → f i = 0) : ∑ i ∈ range (p + n), y ^ i * f i = ∑ i ∈ range p, y ^ i * f i := by
  rw [sum_range_add, sum_eq_zero (s := range n) fun r _ => by rw [h _ (Nat.le_add_right ..), mul_zero], add_zero]
theorem cells_sum (p D : ℕ) (hp : 5 ≤ p ∧ p ≤ 6 ∧ D + p = 19) (a : List F) (ha : a.length = 49 + 2 * p) (cuts : List (List F))
    (hc : ∀ c i, p ≤ i → hid cuts c i = 0) (y : F) : let V (c : ℕ) := ∑ r ∈ range (17 + p), y ^ r * cell 4 D a cuts c r
    V 0 + ∑ j ∈ Ico 1 4, V j * y ^ (if j + 1 < 4 then 17 * j else 17 * j - D) = eval a y := by
  intro V
  let A (c n : ℕ) := ∑ r ∈ range n, y ^ r * a.getD (17 * c + r) 0
  let Z (c : ℕ) := ∑ i ∈ range p, y ^ i * hid cuts c i
  have low (c : ℕ) (h : c + 1 < 4) : V c = A c 17 + y ^ 17 * Z c - if 1 ≤ c then Z (c - 1) else 0 := by
    simp only [V, cell, if_pos h, zero_le, true_and, h, h.ne, or_false, Nat.sub_zero, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, and_true, if_true]
    rw [lifted y (hid cuts c) 17 p, sum_range_add, sum_eq_zero (s := range p) fun r _ => by rw [if_neg (by omega), mul_zero], add_zero,
      sum_congr rfl fun r m => by rw [if_pos (mem_range.1 m)]]
    split_ifs
    · rw [add_comm 17 p, shorter y _ p 17 (hc _)]
    · simp [A, Z]
  have top : V 3 = y ^ D * (A 3 (2 * p - 2) - Z 2) := by
    simp only [V, cell, lt_irrefl, if_false, false_and, or_true, and_true, add_zero, mul_sub, sum_sub_distrib, show 1 ≤ 3 by omega, true_and]
    rw [show 17 + p = D + (2 * p - 2) by omega, lifted y (hid cuts (3 - 1)) D, show 2 * p - 2 = p + (p - 2) by omega, shorter y _ p _ (hc _),
      ← lifted y (fun i => a.getD (17 * 3 + i) 0) D]
    congr 1
    exact sum_congr rfl fun r _ => by split_ifs <;> [rw [Nat.add_sub_assoc ‹_›]; rfl]
  have e : eval a y = A 0 17 + y ^ 17 * A 1 17 + y ^ 34 * A 2 17 + y ^ 51 * A 3 (2 * p - 2) := by
    rw [eval, ha, show 49 + 2 * p = 17 + 17 + 17 + (2 * p - 2) by omega, sum_range_add, sum_range_add, sum_range_add]
    simp only [A, mul_sum, pow_add, mul_zero, zero_add, mul_one]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;> exact sum_congr rfl fun _ _ => by ring
  have up : y ^ D * y ^ (17 * 3 - D) = y ^ 51 := by rw [← pow_add]; congr 1; omega
  rw [e, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), Ico_self, sum_empty, low 0 (by omega), low 1 (by omega),
    low 2 (by omega), top, if_neg (by omega : ¬ 3 + 1 < 4), mul_right_comm, up]
  simp only [show 1 + 1 < 4 by omega, show 2 + 1 < 4 by omega, if_true, show ¬ 1 ≤ 0 by omega, if_false, le_refl, show 1 ≤ 2 by omega]
  ring

variable {S : Sizes} (fs : S.Facts) {x : Sealed} (hx : x.Sized S) (y : F)
/-- The value at y of column g. -/
def at' (S : Sizes) (x : Sealed) (y : F) (g : ℕ) : F := ∑ r ∈ range S.layer, y ^ r * x.column S g r
theorem sized_get {v : List (List F)} {m n i : ℕ} (h : Glaze.Argument.Sized v m n) (hi : i < m) : (v.getD i []).length = n := by
  rw [List.getD_eq_getElem _ _ (h.1 ▸ hi)]; exact h.2 _ (List.getElem_mem _)
include fs hx
omit fs in
theorem at_row {g : ℕ} (h : g ≤ S.rows) : at' S x y g = eval (x.rows.getD g []) y := by
  rw [eval, sized_get hx.rows (by omega), at']
  exact sum_congr rfl fun r _ => by rw [Sealed.column, if_pos h, mul_comm]
theorem at_mask {k : ℕ} (h : k < S.mixes) : at' S x y (S.first k) + ∑ j ∈ Ico 1 S.wide, at' S x y (S.first k + j) *
    y ^ (if j + 1 < S.wide then 17 * j else 17 * j - S.down) = eval (x.masks.getD k []) y := by
  have col (c : ℕ) (hc : c < 4) : at' S x y (S.first k + c) = ∑ r ∈ range (17 + S.points), y ^ r * cell 4 S.down (x.masks.getD k []) (x.cuts.getD k []) c r := by
    have := fs.columns
    rw [at', fs.layer, column_eq S fs x hx.rows.1, first_eq fs]
    refine sum_congr rfl fun r _ => ?_
    rw [colOf, if_neg (by omega), if_neg (by omega), show (1 + S.rows + 4 * k + c - 1 - S.rows) / 4 = k by omega,
      show (1 + S.rows + 4 * k + c - 1 - S.rows) % 4 = c by omega, List.getD_append_right _ _ _ _ (by rw [hx.rows.1]; omega), hx.rows.1, Nat.add_sub_cancel_left]
  have := fs.points; have := fs.down; have := fs.degree
  rw [← cells_sum S.points S.down (by omega) _ (by rw [sized_get hx.masks h]; omega) (x.cuts.getD k []) ?_ y, fs.wide]
  · exact congrArg₂ (· + ·) (col 0 (by omega)) (sum_congr rfl fun j m => by rw [col j (mem_Ico.1 m).2])
  · intro c i hi
    have s := hx.cuts.2 _ (List.getElem_mem (hx.cuts.1 ▸ h : k < x.cuts.length))
    rw [hid, List.getD_eq_getElem x.cuts _ (hx.cuts.1 ▸ h)]
    by_cases q : c < S.wide - 1
    · exact List.getD_eq_default _ _ (by rw [sized_get s q]; exact hi)
    · rw [List.getD_eq_default (x.cuts[k]'_) _ (by rw [s.1]; omega)]; rfl
omit hx in
theorem row_eval (off : ℕ → F) (hx : x.Sized S) {r : ℕ} (h : r < S.rows) :
    (rowPoly S x off r).eval y = at' S x y (1 + r) + ∑ c ∈ range 17, off (17 * r + c) * lagrange S.layer c y := by
  have := fs.layer; have := fs.points
  rw [rowPoly, Polynomial.eval_add, eval_poly, at_row hx y (by omega), through_eval (by omega) _ 17 (by simp) (by omega)]
  exact congrArg₂ (· + ·) rfl (sum_congr rfl fun c m => by rw [getD_rng _ _ (mem_range.1 m)])

end Refine.GlazeJoined.Whole
