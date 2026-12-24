import Rime.Model.Functions
open Common
noncomputable section
namespace Rime.Constants
open Classical Finset
open scoped ENNReal
namespace Void
def byteWeight (x : Fin 256) : ℕ := 4 ^ (2 - ([x.val % 16, x.val / 16].filter (· < 9)).length)
def blockWeight (b : Block) : ℕ := ∏ j, byteWeight (b j)
def weight (m : ℕ) (X : Strings) : ℕ := ∏ b ∈ range 4, blockWeight (X (.ofNat _ (4 * m + b)))
theorem sum_byteWeight : ∑ x, byteWeight x = 1369 := by decide +kernel
theorem sum_blockWeight : ∑ b, blockWeight b = 1369 ^ 136 := by
  have h := Fintype.prod_sum (R := ℕ) fun (_ : Fin 136) (x : Fin 256) => byteWeight x
  rw [sum_byteWeight, prod_const, card_univ, Fintype.card_fin] at h
  exact h.symm
theorem bytes_weight (l : List (Fin 256)) : (l.map byteWeight).prod *
    4 ^ ((l.flatMap fun x => [x.val % 16, x.val / 16]).filter (· < 9)).length = 4 ^ (2 * l.length) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : ([x.val % 16, x.val / 16].filter (· < 9)).length ≤ 2 := List.length_filter_le _ _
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
theorem places : ∀ m < 11, (univ.filter fun i : Fin 320 => i.val / 4 = m) = (range 4).image (fun b => Fin.ofNat 320 (4 * m + b)) ∧
    #{i : Fin 320 | i.val / 4 = m} = 4 ∧ #{i : Fin 320 | ¬ i.val / 4 = m} = 316 := by decide +kernel
theorem sum_prod_filter {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] (p : ι → Prop) [DecidablePred p] (w : β → ℕ) :
    ∑ X : ι → β, ∏ i ∈ univ.filter p, w (X i) = (∑ b, w b) ^ #{i | p i} * Fintype.card β ^ #{i | ¬ p i} := by
  have h := Fintype.prod_sum (R := ℕ) fun (i : ι) (b : β) => if p i then w b else 1
  simp only [prod_filter]
  rw [← h, ← prod_const, ← prod_const, ← prod_ite]
  refine prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · rw [sum_const, card_univ, smul_eq_mul, mul_one]
theorem sum_weight {m : ℕ} (hm : m < 11) : ∑ X, weight m X = (∑ b, blockWeight b) ^ 4 * Fintype.card Block ^ 316 := by
  obtain ⟨p, c, c'⟩ := places m hm
  have h := sum_prod_filter (fun i : Fin 320 => i.val / 4 = m) blockWeight
  rw [c, c'] at h
  refine Eq.trans (sum_congr rfl fun X _ => ?_) h
  rw [p, prod_image, weight]
  intro a ha b hb e
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat] at this
  simp only [coe_range, Set.mem_Iio] at ha hb
  omega
theorem count_le_sum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (n P T : ℕ) (w : ℕ → α → ℕ)
    (h : ∀ x, p x → ∃ m < n, P ≤ w m x) (s : ∀ m < n, ∑ x, w m x = T) : #(univ.filter p) * P ≤ n * T := by
  calc #(univ.filter p) * P = ∑ _x ∈ univ.filter p, P := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ univ.filter p, ∑ m ∈ range n, w m x := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨m, hm, hk⟩ := h x (mem_filter.1 hx).2
        exact hk.trans (single_le_sum (f := fun m => w m x) (fun _ _ => Nat.zero_le _) (mem_range.2 hm))
    _ ≤ ∑ x, ∑ m ∈ range n, w m x := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [sum_comm, sum_congr rfl fun m hm => s m (mem_range.1 hm), sum_const, card_range, smul_eq_mul]
theorem runs_out {X : Strings} (hX : none = stockPiece X) : ∃ m < 11, (X.kept m).length < 256 := by
  have : ¬ ∀ m < 11, 256 ≤ (X.kept m).length := fun h => by rw [stockPiece, if_pos h] at hX; cases hX
  obtain ⟨m, hm⟩ := not_forall.1 this
  obtain ⟨hm, hk⟩ := Classical.not_imp.1 hm
  exact ⟨m, hm, not_le.1 hk⟩
theorem count_void : #{X : Strings | none = stockPiece X} * 4 ^ 833 ≤
    11 * ((∑ b, blockWeight b) ^ 4 * Fintype.card Block ^ 316) := by
  refine count_le_sum _ 11 _ _ weight (fun X hX => ?_) fun m hm => sum_weight hm
  obtain ⟨m, hm, hk⟩ := runs_out hX
  exact ⟨m, hm, le_weight hk⟩
theorem cancel {A S N P Q : ℕ} (hP : 0 < P) (h : A * P ≤ 11 * (S ^ 4 * N ^ 316)) (k : 11 * S ^ 4 * Q ≤ P * N ^ 4) :
    A * Q ≤ N ^ 320 := by
  refine Nat.le_of_mul_le_mul_right ?_ hP
  calc A * Q * P = A * P * Q := mul_right_comm _ _ _
    _ ≤ 11 * (S ^ 4 * N ^ 316) * Q := Nat.mul_le_mul_right _ h
    _ = 11 * S ^ 4 * Q * N ^ 316 := by rw [← mul_assoc, mul_right_comm]
    _ ≤ P * N ^ 4 * N ^ 316 := Nat.mul_le_mul_right _ k
    _ = N ^ 320 * P := by rw [mul_assoc, ← pow_add, mul_comm]
theorem figures : 11 * (1369 ^ 136) ^ 4 * 2 ^ 340 ≤ 4 ^ 833 * (256 ^ 136) ^ 4 := by decide +kernel
theorem count_le : #{X : Strings | none = stockPiece X} * 2 ^ 340 ≤ Fintype.card Strings := by
  have c : Fintype.card Strings = Fintype.card Block ^ 320 := by rw [Fintype.card_fun, Fintype.card_fin]
  have b : Fintype.card Block = 256 ^ 136 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have v := count_void
  have k : 11 * (∑ b, blockWeight b) ^ 4 * 2 ^ 340 ≤ 4 ^ 833 * Fintype.card Block ^ 4 := by
    rw [sum_blockWeight, b]
    exact figures
  have z : 0 < 4 ^ 833 := pow_pos (by decide) _
  rw [c]
  generalize ∑ b, blockWeight b = S, Fintype.card Block = N, 4 ^ 833 = P, 2 ^ 340 = Q,
    #{X : Strings | none = stockPiece X} = A at v k z ⊢
  exact cancel z v k
theorem mass_le {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (y : β) (K : ℕ) [DecidablePred fun x => y = f x]
    (h : #{x | y = f x} * K ≤ Fintype.card α) : (unif α).map f y ≤ (K : ℝ≥0∞)⁻¹ := by
  have e : (unif α).map f y = #{x | y = f x} * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [PMF.uniformOfFintype_apply]
    congr
  rw [e, ENNReal.le_inv_iff_mul_le, mul_right_comm, ← Nat.cast_mul]
  exact (mul_le_mul_left (Nat.cast_le.2 h) _).trans (ENNReal.mul_inv_le_one _)
theorem law_le {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (y : β) (K : ℕ) [DecidablePred fun x => y = f x]
    {A N : ℕ} (h : A * K ≤ N) (a : #{x | y = f x} = A) (n : Fintype.card α = N) {μ : PMF β} (e : (unif α).map f = μ) :
    μ y ≤ (K : ℝ≥0∞)⁻¹ := by
  subst a n e
  exact mass_le f y K h
end Void
theorem stock_void' : ((unif Strings).map stockPiece) none ≤ .ofReal (2 ^ (-340 : ℤ)) := by
  refine (Void.law_le stockPiece none _ Void.count_le rfl rfl rfl).trans_eq ?_
  rw [zpow_neg, ENNReal.ofReal_inv_of_pos (zpow_pos two_pos _), show (340 : ℤ) = (340 : ℕ) from rfl, zpow_natCast,
    ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
end Rime.Constants
