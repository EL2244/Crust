import Refine.Glaze.Statement.Parts.Nonce
import Refine.Glaze.Proof.Link.Ring
import Refine.Glaze.Proof.Fixed
/-! # Sizes of products in the ring -/
noncomputable section
namespace Refine.Glaze.Nonce
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec)

theorem get_fin (a : R) (i : Fin 256) : a[i] = a[i.val]! := by rw [getElem!_pos a i.val i.isLt]; rfl
theorem ofFn_get (f : Fin 256 → ℤ) (k : ℕ) (hk : k < 256) : (Vector.ofFn f)[k]! = f ⟨k, hk⟩ := by
  rw [getElem!_pos _ k hk, Vector.getElem_ofFn]
theorem sq_range (a : R) : Glaze.sq a.toList = ∑ e ∈ range 256, a[e]! ^ 2 := by
  rw [Glaze.sq, ← Fin.sum_univ_eq_sum_range (fun e => a[e]! ^ 2), ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by rw [List.length_map, Vector.length_toList, List.length_ofFn]) fun i h1 h2 => ?_
  have hi : i < 256 := by rwa [List.length_ofFn] at h2
  rw [List.getElem_map, List.getElem_ofFn, Vector.getElem_toList, getElem!_pos a i hi]
theorem sq_nonneg' (a : R) : 0 ≤ Glaze.sq a.toList := by rw [sq_range]; positivity
theorem shifted_fin (b : R) (e k : Fin 256) : shifted b e k = if e ≤ k then b[k - e] else -b[k - e] := by
  unfold shifted
  have he := e.isLt; have hk := k.isLt
  by_cases h : e.val ≤ k.val
  · have hd : (k - e : Fin 256) = ⟨k - e.val, by omega⟩ := Fin.ext (by rw [Fin.val_sub]; simp only; omega)
    rw [if_pos h, if_pos (show e ≤ k from h), get_fin, hd]
  · have hd : (k - e : Fin 256) = ⟨k + 256 - e.val, by omega⟩ := Fin.ext (by rw [Fin.val_sub]; simp only; omega)
    rw [if_neg h, if_neg (show ¬ e ≤ k from h), get_fin, hd]
theorem sq_shifted (b : R) (k : ℕ) (hk : k < 256) : ∑ e ∈ range 256, shifted b e k ^ 2 = Glaze.sq b.toList := by
  rw [sq_range, ← Fin.sum_univ_eq_sum_range (fun e => shifted b e k ^ 2), ← Fin.sum_univ_eq_sum_range (fun e => b[e]! ^ 2),
    ← (Equiv.subLeft (⟨k, hk⟩ : Fin 256)).sum_comp fun e => b[e.val]! ^ 2]
  refine sum_congr rfl fun e _ => ?_
  have := shifted_fin b e ⟨k, hk⟩
  simp only at this
  rw [this, Equiv.subLeft_apply, ← get_fin]
  split_ifs <;> ring

/-- The sum of the sizes of the terms of one coefficient of a product. -/
def mass (a b : R) (k : ℕ) : ℤ := ∑ e ∈ range 256, |shifted b e k * a[e]!|
theorem mass_nonneg (a b : R) (k : ℕ) : 0 ≤ mass a b k := sum_nonneg fun _ _ => abs_nonneg _
theorem mass_sq (a b : R) (k : ℕ) (hk : k < 256) : mass a b k ^ 2 ≤ Glaze.sq a.toList * Glaze.sq b.toList := by
  have := sum_mul_sq_le_sq_mul_sq (range 256) (fun e => |shifted b e k|) fun e => |a[e]!|
  simp only [sq_abs, ← abs_mul] at this
  rw [sq_shifted b k hk, ← sq_range, mul_comm] at this
  exact this
theorem mass_le {a b : R} {s C : ℤ} (k : ℕ) (hk : k < 256) (hC : 0 ≤ C)
    (h : s ^ 2 * (Glaze.sq a.toList * Glaze.sq b.toList) ≤ C ^ 2) : s * mass a b k ≤ C := by
  refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ hC)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (mass_sq a b k hk) (sq_nonneg s)).trans h
theorem sq_le_of {a : R} {s M : ℤ} (hs : 0 ≤ s) (h : ∀ i < 256, s * |a[i]!| ≤ M) : s ^ 2 * Glaze.sq a.toList ≤ (16 * M) ^ 2 := by
  rw [sq_range, mul_sum]
  calc _ ≤ ∑ _e ∈ range 256, M ^ 2 := sum_le_sum fun e he => by
        rw [← sq_abs a[e]!, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (h e (mem_range.1 he)) 2
    _ = _ := by simp; ring
theorem product_get (a b : R) (k : ℕ) (hk : k < 256) : (intProduct b a)[k]! = ∑ e ∈ range 256, shifted b e k * a[e]! := by
  rw [getElem!_pos _ k hk, intProduct_get _ _ k hk]; simp only [mul_comm]
theorem product_le (a b : R) (k : ℕ) (hk : k < 256) : |(intProduct b a)[k]!| ≤ mass a b k := by
  rw [product_get a b k hk]; exact abs_sum_le_sum_abs _ _
theorem wide_get (a b : R) (k : ℕ) (hk : k < 256) :
    (wide a b)[k]! = ∑ e ∈ range 256, rounded (shifted b e k * a[e]!) 96 := by
  rw [wide, ofFn_get _ k hk, ← Fin.sum_univ_eq_sum_range (fun e => rounded (shifted b e k * a[e]!) 96)]
  refine sum_congr rfl fun e _ => ?_
  have := shifted_fin b e ⟨k, hk⟩
  simp only at this
  rw [this, get_fin a]
/-- The same for the rounded terms. -/
def wideMass (a b : R) (k : ℕ) : ℤ := ∑ e ∈ range 256, |rounded (shifted b e k * a[e]!) 96|
theorem wideMass_le (a b : R) (k : ℕ) : 2 ^ 96 * wideMass a b k ≤ mass a b k + 2 ^ 103 := by
  rw [wideMass, mul_sum, mass, show (2 : ℤ) ^ 103 = ∑ _e ∈ range 256, 2 ^ 95 by simp, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have := rounded_near (shifted b e k * a[e]!) 96 (by norm_num)
  rw [show (2 : ℤ) ^ 96 * |rounded (shifted b e k * a[e]!) 96| = |2 ^ 96 * rounded (shifted b e k * a[e]!) 96| by
    rw [abs_mul]; norm_num]
  have := abs_sub_abs_le_abs_sub (2 ^ 96 * rounded (shifted b e k * a[e]!) 96) (shifted b e k * a[e]!)
  norm_num at *; linarith
theorem wide_le (a b : R) (k : ℕ) (hk : k < 256) : |(wide a b)[k]!| ≤ wideMass a b k := by
  rw [wide_get a b k hk]; exact abs_sum_le_sum_abs _ _
theorem wide_near (a b : R) (k : ℕ) (hk : k < 256) : |2 ^ 96 * (wide a b)[k]! - (intProduct b a)[k]!| ≤ 2 ^ 103 := by
  rw [wide_get a b k hk, product_get a b k hk, mul_sum, ← sum_sub_distrib,
    show (2 : ℤ) ^ 103 = ∑ _e ∈ range 256, 2 ^ 95 by simp]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => rounded_near _ 96 (by norm_num))
theorem rounded_neg (x : ℤ) (s : ℕ) : rounded (-x) s = -rounded x s := by simp [rounded]
theorem sq_adjoint (a : R) : Glaze.sq (adjoint a).toList = Glaze.sq a.toList := by
  rw [sq_range, sq_range, ← Fin.sum_univ_eq_sum_range (fun e => (adjoint a)[e]! ^ 2),
    ← Fin.sum_univ_eq_sum_range (fun e => a[e]! ^ 2), ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun e : Fin 256 => a[e.val]! ^ 2]
  refine sum_congr rfl fun e _ => ?_
  rw [adjoint, ofFn_get _ _ e.isLt, Equiv.neg_apply, ← get_fin]
  by_cases h : e = 0
  · subst h; simp
  · rw [if_neg h]; ring
theorem draw_plain {l k : ℕ} {t : Rest} (e : t.v₀ = t.v₂) : draw l k t = draw₂ l k t := by
  funext f i
  rw [draw]
  cases draw₂ l k t f i <;> simp [e]

end Refine.Glaze.Nonce
