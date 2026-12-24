import Glaze.Game.Proof.Argument.ColumnsSplit
import Glaze.Game.Proof.Argument.Points
/-! # The 224 columns in their parts: rows, the two masking polynomials and zeros -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image

theorem coeff_poly {n : ℕ} (a : Fin n → Score) (r : Fin n) : (poly a).coeff r = a r := by
  rw [poly, finset_sum_coeff, sum_eq_single r (fun b _ hb => coeff_monomial_of_ne _ (Fin.val_ne_of_ne hb.symm)) (by simp), coeff_monomial_same]
theorem coeffs_poly {n : ℕ} (a : Fin n → Score) : coeffs n (poly a) = a := funext (coeff_poly a)
theorem poly_inj {n : ℕ} {a a' : Fin n → Score} (h : poly a = poly a') : a = a' := by rw [← coeffs_poly a, h, coeffs_poly]
theorem poly_nil {n : ℕ} : poly (0 : Fin n → Score) = 0 := by simp [poly]

/-- Column `c` of the masking polynomials of repetition `j`. -/
abbrev atOne (j : Fin 5) (c : ℕ) : Fin 224 := Fin.ofNat _ (146 + 11 * j + c)
abbrev atTwo (j : Fin 5) (c : ℕ) : Fin 224 := Fin.ofNat _ (201 + 4 * j + c)
theorem atOne_val (j : Fin 5) {c : ℕ} (h : c < 11) : (atOne j c).val = 146 + 11 * j + c := Nat.mod_eq_of_lt (by omega)
theorem atTwo_val (j : Fin 5) {c : ℕ} (h : c < 4) : (atTwo j c).val = 201 + 4 * j + c := Nat.mod_eq_of_lt (by omega)
theorem atOne_last (j : Fin 5) : Fin.ofNat 224 (156 + 11 * j) = atOne j 10 := congrArg _ (by omega)
theorem atTwo_last (j : Fin 5) : Fin.ofNat 224 (204 + 4 * j) = atTwo j 3 := congrArg _ (by omega)
theorem column_cases (g : Fin 224) : (∃ r : Fin 146, g = r.castLE (by norm_num)) ∨ (∃ j, ∃ c < 11, g = atOne j c) ∨
    (∃ j, ∃ c < 4, g = atTwo j c) ∨ 221 ≤ g.val := by
  by_cases a : g.val < 146
  · exact .inl ⟨⟨g, a⟩, rfl⟩
  by_cases b : g.val < 201
  · exact .inr (.inl ⟨⟨(g - 146) / 11, by omega⟩, (g - 146) % 11, by omega, Fin.ext (by rw [atOne_val _ (by omega)]; simp only; omega)⟩)
  by_cases c : g.val < 221
  · exact .inr (.inr (.inl ⟨⟨(g - 201) / 4, by omega⟩, (g - 201) % 4, by omega, Fin.ext (by rw [atTwo_val _ (by omega)]; simp only; omega)⟩))
  exact .inr (.inr (.inr (by omega)))
theorem maskOne_eq {S : Type} [CommRing S] (e : S) (v : Fin 224 → S) (j) :
    maskOne e v j = ∑ c ∈ range 10, v (atOne j c) * e ^ (16 * c) + v (atOne j 10) * e ^ 152 := by
  rw [maskOne, sum_range_succ, if_neg (by norm_num)]
  exact congrArg (· + _) (sum_congr rfl fun c hc => by rw [if_pos (mem_range.1 hc)])
theorem maskTwo_eq {S : Type} [CommRing S] (e : S) (v : Fin 224 → S) (j) :
    maskTwo e v j = ∑ c ∈ range 3, v (atTwo j c) * e ^ (16 * c) + v (atTwo j 3) * e ^ 36 := by
  rw [maskTwo, sum_range_succ, if_neg (by norm_num)]
  exact congrArg (· + _) (sum_congr rfl fun c hc => by rw [if_pos (mem_range.1 hc)])
/-- Columns from their parts. -/
theorem assemble (p : Fin 146 → Score[X]) (A B : Fin 5 → ℕ → Score[X]) (hp : ∀ r, (p r).natDegree < 22) (hA : ∀ j c, (A j c).natDegree < 22)
    (hB : ∀ j c, (B j c).natDegree < 22) : ∃ col : Fin 224 → Fin 22 → Score, (∀ r : Fin 146, poly (col (r.castLE (by norm_num))) = p r) ∧
      (∀ j, ∀ c < 11, poly (col (atOne j c)) = A j c) ∧ (∀ j, ∀ c < 4, poly (col (atTwo j c)) = B j c) ∧ ∀ g, 221 ≤ g.val → col g = 0 := by
  refine ⟨fun g => if h : g.val < 146 then coeffs 22 (p ⟨g, h⟩) else if h : g.val < 201 then
    coeffs 22 (A ⟨(g - 146) / 11, by omega⟩ ((g - 146) % 11)) else if h : g.val < 221 then
    coeffs 22 (B ⟨(g - 201) / 4, by omega⟩ ((g - 201) % 4)) else 0, fun r => ?_, fun j c hc => ?_, fun j c hc => ?_, fun g hg => ?_⟩
  · simp only [Fin.val_castLE, dif_pos r.2]; exact poly_coeffs (hp r)
  · have v := atOne_val j hc
    simp only
    rw [dif_neg (by omega), dif_pos (by omega), poly_coeffs (hA ..)]
    exact congrArg₂ A (Fin.ext (by simp only; omega)) (by omega)
  · have v := atTwo_val j hc
    simp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega), poly_coeffs (hB ..)]
    exact congrArg₂ B (Fin.ext (by simp only; omega)) (by omega)
  · simp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

section Points
variable {e : Score} (far : 2 ^ 20 ≤ e.val)
include far
theorem far_ne {t : ℕ} (h : t < 2 ^ 20) : e ≠ (t : Score) := fun c => by
  rw [c, ZMod.val_natCast, Nat.mod_eq_of_lt (by simp only [prime]; omega)] at far
  omega
theorem far_zero : e ≠ 0 := by have := far_ne far (t := 0) (by norm_num); rwa [Nat.cast_zero] at this
theorem far_vanish : vanish.eval e ≠ 0 := by
  rw [vanish, eval_prod]
  refine prod_ne_zero_iff.2 fun t ht => ?_
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.2 (far_ne far (by have := mem_range.1 ht; omega))
end Points
theorem nodes_inj {e : Fin 6 → Score} (inj : Injective e) (far : ∀ i, 2 ^ 20 ≤ (e i).val) :
    Injective (Sum.elim (fun c : Fin 16 => ((c.val + 1 : ℕ) : Score)) e) :=
  (node_inj 16 (by norm_num)).sumElim inj fun c i => (far_ne (far i) (by omega)).symm

theorem leaf_not_key {c : Spot} (h : IsLeaf c) : ¬ IsKey c := by unfold IsLeaf Spot.number at h; unfold IsKey; omega
theorem later_not_key {c : Spot} (h : IsLater c) : ¬ IsKey c := by unfold IsLater Spot.number at h; unfold IsKey; omega
theorem later_not_leaf {c : Spot} (h : IsLater c) : ¬ IsLeaf c := by unfold IsLater at h; unfold IsLeaf; omega
theorem offset_leaf (x y) (c : {c // IsLeaf c}) : offset x y c = x c := dif_pos c.2
theorem offset_later (x y) (c : {c // IsLater c}) : offset x y c = y c := (dif_neg (later_not_leaf c.2)).trans (dif_pos c.2)
theorem offset_else (x y) {c} (h : ¬ IsLeaf c) (h' : ¬ IsLater c) : offset x y c = 0 := (dif_neg h).trans (dif_neg h')
theorem witness_leaf (x : Leaf) (y) (c : {c // IsLeaf c}) : x.witness y c = x.entries c := (if_neg (leaf_not_key c.2)).trans (offset_leaf ..)
theorem witness_else (x : Leaf) (y) {c} (h : ¬ IsLeaf c) (h' : ¬ IsLater c) : x.witness y c = if IsKey c then keyEntry x.1.κ c else 0 := by
  rw [Leaf.witness, offset_else _ _ h h']
/-- The committed and the public matrix add up to the witness. -/
theorem held_add_offset {x : Leaf} {col} (fair : Fair x.1.κ col) (y : Later) (c : Spot) :
    held col c + offset (fun c => x.entries c - held col c) (fun c => x.witness y c - held col c) c = x.witness y c := by
  by_cases a : IsLeaf c
  · rw [offset_leaf _ _ ⟨c, a⟩, witness_leaf x y ⟨c, a⟩, add_sub_cancel]
  by_cases b : IsLater c
  · rw [offset_later _ _ ⟨c, b⟩, add_sub_cancel]
  rw [offset_else _ _ a b, add_zero, witness_else x y a b, fair.1 c a b]
theorem fair_exists (κ : Fin 128 → ℤ) : ∃ col, Fair κ col := by
  obtain ⟨col, rows, one, two, last⟩ := assemble (fun r => through fun c : Fin 16 => if IsKey (r, c) then keyEntry κ (r, c) else 0) 0 0
    (fun r => (natDegree_through (n := 15) (by norm_num) _).trans_lt (by norm_num)) (by simp) (by simp)
  have a (j) : col (atOne j 10) = 0 := poly_inj ((one j 10 (by norm_num)).trans poly_nil.symm)
  have b (j) : col (atTwo j 3) = 0 := poly_inj ((two j 3 (by norm_num)).trans poly_nil.symm)
  refine ⟨col, fun c _ _ => ?_, fun j => ⟨fun r => ⟨fun _ => ?_, fun _ => ?_⟩, ?_⟩, last⟩
  · rw [held, rows, through_eval (by norm_num)]
  · rw [atOne_last, a, Pi.zero_apply]
  · rw [atTwo_last, b, Pi.zero_apply]
  · rw [maskTwo, sum_eq_zero fun c hc => ?_, overΩ_zero]
    rw [two j c (mem_range.1 hc)]; exact zero_mul _

end Glaze.Game.Argument
