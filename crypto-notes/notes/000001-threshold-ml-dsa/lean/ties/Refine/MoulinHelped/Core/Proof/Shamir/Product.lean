import Refine.MoulinHelped.Core.Proof.Shamir.Coef
import Refine.MoulinHelped.Core.Proof.Shamir.List
import Refine.MoulinHelped.Core.Proof.Shamir.Math
/-! # The weights that give coefficients -/
noncomputable section
namespace Refine.Helped
open Rust hiding slice_eq array_eq
open moulin_core
open Finset Polynomial
variable {K ι : Type} [Field K]

theorem stepL_length (all : List K) (b : K) : (stepL all b).length = all.length + 1 := by
  simp [stepL]

theorem stepL_getD (all : List K) (b : K) (c : ℕ) :
    (stepL all b).getD c 0 = (if c = 0 then 0 else all.getD (c - 1) 0) - b * all.getD c 0 := by
  by_cases h : c < all.length + 1
  · simp [stepL, List.getD_eq_getElem?_getD, h]
  · have h1 : all.getD c 0 = 0 := List.getD_eq_default _ _ (by omega)
    have h2 : all.getD (c - 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
    rw [h1, h2, List.getD_eq_default _ _ (by rw [stepL_length]; omega)]
    simp

theorem foldl_stepL_length (ps all : List K) : (ps.foldl stepL all).length = all.length + ps.length := by
  induction ps generalizing all with
  | nil => simp
  | cons b ps ih => simp only [List.foldl_cons, ih, stepL_length, List.length_cons]; omega

theorem foldl_stepL_getD (ps all : List K) (P : K[X]) (hP : ∀ c, all.getD c 0 = P.coeff c) (c : ℕ) :
    (ps.foldl stepL all).getD c 0 = (P * (ps.map fun b => X - C b).prod).coeff c := by
  induction ps generalizing all P with
  | nil => simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]; exact hP c
  | cons b ps ih =>
    rw [List.foldl_cons, ih (stepL all b) ((X - C b) * P) fun c => by rw [stepL_getD, coeff_X_sub_C_mul, hP (c - 1), hP c]]
    congr 1
    simp only [List.map_cons, List.prod_cons]
    ring

theorem productL_length (ps : List K) : (productL ps).length = ps.length + 1 := by
  rw [productL, foldl_stepL_length]; simp [add_comm]

theorem productL_getD (ps : List K) (c : ℕ) : (productL ps).getD c 0 = (ps.map fun b => X - C b).prod.coeff c := by
  rw [productL, foldl_stepL_getD ps [1] 1 (fun c => by cases c <;> simp [coeff_one]), one_mul]

theorem quotV_eq {all : List K} {P Q : K[X]} {a : K} {f : ℕ} (hP : ∀ c, all.getD c 0 = P.coeff c)
    (h : P = (X - C a) * Q) (hQ : Q.natDegree ≤ f) (n c : ℕ) (hc : c + n = f + 1) : quotV all a n c = Q.coeff c := by
  induction n generalizing c with
  | zero => rw [quotV, show c = f + 1 by omega, coeff_quotient_top hQ]
  | succ n ih => rw [quotV, ih (c + 1) (by omega), hP, coeff_quotient h c]

open Classical in
theorem quotV_productL (l : List ι) (hl : l.Nodup) (v : ι → K) {f : ℕ} (hf : l.length = f + 1) {a : ι}
    (ha : a ∈ l) {c : ℕ} (hc : c ≤ f) :
    quotV (productL (l.map v)) (v a) (f + 1 - c) c = (∏ b ∈ l.toFinset.erase a, (X - C (v b))).coeff c := by
  refine quotV_eq (f := f) (productL_getD _) ?_ ?_ (f + 1 - c) c (by omega)
  · rw [List.map_map, ← List.prod_toFinset _ hl]
    exact prod_sub_erase _ v (List.mem_toFinset.2 ha)
  · rw [natDegree_prod_erase _ v (List.mem_toFinset.2 ha), List.toFinset_card_of_nodup hl]; omega

variable [DecidableEq K]
open Classical in
theorem belowL_eq (l : List ι) (hl : l.Nodup) (v : ι → K) (hv : Set.InjOn v {j | j ∈ l}) {a : ι} (ha : a ∈ l) :
    belowL (l.map v) (v a) = ∏ b ∈ l.toFinset.erase a, (v a - v b) := by
  unfold belowL; exact prod_filter_map l hl v hv ha _

theorem coefL_length (base : List K) (f : ℕ) : (coefL base f).length = f + 1 := by
  simp [coefL]

theorem coefL_get_length (base : List K) (f c : ℕ) (hc : c ≤ f) : ((coefL base f).getD c []).length = base.length := by
  have hc' : c < f + 1 := by omega
  simp [coefL, List.getD_eq_getElem?_getD, hc']

open Classical in
theorem coefL_getD (l : List ι) (hl : l.Nodup) (v : ι → K) (hv : Set.InjOn v {j | j ∈ l}) {f : ℕ}
    (hf : l.length = f + 1) {c k : ℕ} (hc : c ≤ f) (hk : k < l.length) :
    ((coefL (l.map v) f).getD c []).getD k 0 = (Lagrange.basis l.toFinset v l[k]).coeff c := by
  have hc' : c < f + 1 := by omega
  have hm : l[k] ∈ l := List.getElem_mem hk
  simp only [coefL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc', Option.map_some,
    Option.getD_some, List.getElem?_eq_getElem hk]
  rw [quotV_productL l hl v hf hm hc, belowL_eq l hl v hv hm, basis_coeff]

end Refine.Helped
