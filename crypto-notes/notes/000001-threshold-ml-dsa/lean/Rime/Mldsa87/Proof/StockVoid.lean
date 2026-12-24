import Rime.Mldsa87.Model.Functions
import Rime.Proof.Figures.StockVoid
open Common
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Shared.Games
open scoped ENNReal
namespace Void
open Rime.Constants.Void (sum_prod_filter count_le_sum mass_le)
def byteWeight (x : Fin 256) : ℕ := 4 ^ (2 - ([x.val % 16, x.val / 16].filter (· < 15)).length)
def blockWeight (b : Block) : ℕ := ∏ j, byteWeight (b j)
def weight (m : ℕ) (X : Strings) : ℕ := ∏ b ∈ range 4, blockWeight (X (.ofNat _ (4 * m + b)))
theorem sum_byteWeight : ∑ x, byteWeight x = 361 := by decide +kernel
theorem sum_blockWeight : ∑ b, blockWeight b = 361 ^ 136 := by
  have h := Fintype.prod_sum (R := ℕ) fun (_ : Fin 136) (x : Fin 256) => byteWeight x
  rw [sum_byteWeight, prod_const, card_univ, Fintype.card_fin] at h
  exact h.symm
theorem bytes_weight (l : List (Fin 256)) : (l.map byteWeight).prod *
    4 ^ ((l.flatMap fun x => [x.val % 16, x.val / 16]).filter (· < 15)).length = 4 ^ (2 * l.length) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : ([x.val % 16, x.val / 16].filter (· < 15)).length ≤ 2 := List.length_filter_le _ _
    rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.filter_append, List.length_append, pow_add,
      mul_mul_mul_comm, ih, byteWeight, ← pow_add, ← pow_add, List.length_cons]
    congr 1
    omega
set_option exponentiation.threshold 1100 in
theorem weight_kept (m : ℕ) (X : Strings) : weight m X * 4 ^ (X.kept m).length = 4 ^ 1088 := by
  have h := bytes_weight ((List.range 4).flatMap fun b => List.ofFn (X (.ofNat _ (4 * m + b))))
  have e : (((List.range 4).flatMap fun b => List.ofFn (X (.ofNat _ (4 * m + b)))).map byteWeight).prod = weight m X := by
    simp only [weight, blockWeight, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.prod_append, List.map_ofFn,
      List.prod_ofFn, prod_range_succ, prod_range_zero, one_mul, Function.comp]
  have n : ((List.range 4).flatMap fun b => List.ofFn (X (.ofNat _ (4 * m + b)))).length = 544 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.length_ofFn]
  rw [e, n] at h
  exact h
set_option exponentiation.threshold 1100 in
theorem le_weight {m : ℕ} {X : Strings} (h : (X.kept m).length < 256) : 4 ^ 833 ≤ weight m X := by
  have e := weight_kept m X
  generalize (X.kept m).length = k at h e
  have : 4 ^ 833 * 4 ^ k ≤ weight m X * 4 ^ k := by
    rw [e, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_mul_le_mul_right this (Nat.pow_pos (by decide))
theorem places : ∀ m < 15, (univ.filter fun i : Fin 448 => i.val / 4 = m) = (range 4).image (fun b => Fin.ofNat 448 (4 * m + b)) ∧
    #{i : Fin 448 | i.val / 4 = m} = 4 ∧ #{i : Fin 448 | ¬ i.val / 4 = m} = 444 := by decide +kernel
theorem sum_weight {m : ℕ} (hm : m < 15) : ∑ X, weight m X = (∑ b, blockWeight b) ^ 4 * Fintype.card Block ^ 444 := by
  obtain ⟨p, c, c'⟩ := places m hm
  have h := sum_prod_filter (fun i : Fin 448 => i.val / 4 = m) blockWeight
  rw [c, c'] at h
  refine Eq.trans (sum_congr rfl fun X _ => ?_) h
  rw [p, prod_image, weight]
  intro a ha b hb e
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat] at this
  simp only [coe_range, Set.mem_Iio] at ha hb
  omega
theorem runs_out {X : Strings} (hX : none = stockPiece X) : ∃ m < 15, (X.kept m).length < 256 := by
  have : ¬ ∀ m < 15, 256 ≤ (X.kept m).length := fun h => by rw [stockPiece, if_pos h] at hX; cases hX
  obtain ⟨m, hm⟩ := not_forall.1 this
  obtain ⟨hm, hk⟩ := Classical.not_imp.1 hm
  exact ⟨m, hm, not_le.1 hk⟩
theorem count_void : #{X : Strings | none = stockPiece X} * 4 ^ 833 ≤
    15 * ((∑ b, blockWeight b) ^ 4 * Fintype.card Block ^ 444) := by
  refine count_le_sum _ 15 _ _ weight (fun X hX => ?_) fun m hm => sum_weight hm
  obtain ⟨m, hm, hk⟩ := runs_out hX
  exact ⟨m, hm, le_weight hk⟩
theorem cancel {A S N P Q : ℕ} (hP : 0 < P) (h : A * P ≤ 15 * (S ^ 4 * N ^ 444)) (k : 15 * S ^ 4 * Q ≤ P * N ^ 4) :
    A * Q ≤ N ^ 448 := by
  refine Nat.le_of_mul_le_mul_right ?_ hP
  calc A * Q * P = A * P * Q := mul_right_comm _ _ _
    _ ≤ 15 * (S ^ 4 * N ^ 444) * Q := Nat.mul_le_mul_right _ h
    _ = 15 * S ^ 4 * Q * N ^ 444 := by rw [← mul_assoc, mul_right_comm]
    _ ≤ P * N ^ 4 * N ^ 444 := Nat.mul_le_mul_right _ k
    _ = N ^ 448 * P := by rw [mul_assoc, ← pow_add, mul_comm]
theorem figures : 15 * (361 ^ 136) ^ 4 * 2 ^ 1300 ≤ 4 ^ 833 * (256 ^ 136) ^ 4 := by decide +kernel
theorem count_le : #{X : Strings | none = stockPiece X} * 2 ^ 1300 ≤ Fintype.card Strings := by
  have c : Fintype.card Strings = Fintype.card Block ^ 448 := by rw [Fintype.card_fun, Fintype.card_fin]
  have b : Fintype.card Block = 256 ^ 136 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have v := count_void
  have k : 15 * (∑ b, blockWeight b) ^ 4 * 2 ^ 1300 ≤ 4 ^ 833 * Fintype.card Block ^ 4 := by
    rw [sum_blockWeight, b]
    exact figures
  have z : 0 < 4 ^ 833 := pow_pos (by decide) _
  rw [c]
  generalize ∑ b, blockWeight b = S, Fintype.card Block = N, 4 ^ 833 = P, 2 ^ 1300 = Q,
    #{X : Strings | none = stockPiece X} = A at v k z ⊢
  exact cancel z v k
theorem mass_le_of {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (y : β) (K : ℕ) [DecidablePred fun x => y = f x]
    {s : Finset α} (h : #s * K ≤ Fintype.card α) (e : s = univ.filter fun x => y = f x) : (unif α).map f y ≤ (K : ℝ≥0∞)⁻¹ :=
  mass_le f y K (e ▸ h)
end Void
theorem stock_void' : ((unif Strings).map stockPiece) none ≤ .ofReal (2 ^ (-1300 : ℤ)) := by
  refine (Void.mass_le_of stockPiece none _ Void.count_le rfl).trans_eq ?_
  rw [zpow_neg, ENNReal.ofReal_inv_of_pos (zpow_pos two_pos _), show (1300 : ℤ) = (1300 : ℕ) from rfl, zpow_natCast,
    ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
end Rime.Mldsa87.Constants
