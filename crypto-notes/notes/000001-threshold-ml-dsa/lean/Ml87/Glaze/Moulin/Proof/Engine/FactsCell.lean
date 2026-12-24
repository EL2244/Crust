import Ml87.Glaze.Moulin.Proof.Engine.FactsCong
import Ml87.Glaze.Moulin.Proof.Engine.FactsEmbRoots
-- A copy of `Moulin.Proof.Engine.FactsCell`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {ι : Type} {x y : O}

namespace Facts
variable {K : Type*} [Field K] {ω : K} {n : ℕ}
theorem sum_values (hω : IsPrimitiveRoot (ω ^ 2) n) (f : ℕ → K) {e : ℕ} (he : e < n) :
    ∑ c : Fin n, (∑ i ∈ range n, f i * ω ^ ((2 * c.val + 1) * i)) * ω⁻¹ ^ ((2 * c.val + 1) * e) = n * f e := by
  rw [Fin.sum_univ_eq_sum_range fun c => (∑ i ∈ range n, f i * ω ^ ((2 * c + 1) * i)) * ω⁻¹ ^ ((2 * c + 1) * e)]
  simp_rw [sum_mul, mul_assoc, pow_mul, inv_pow ω]
  rw [sum_comm, sum_congr rfl fun i hi => by rw [← mul_sum, orth hω (mem_range.1 hi) he]]
  simp [he, mul_comm]
theorem sum_coefficients (hω : IsPrimitiveRoot (ω ^ 2) n) (v : Fin n → K) (a : Fin n) :
    ∑ e ∈ range n, (∑ c : Fin n, v c * ω⁻¹ ^ ((2 * c.val + 1) * e)) * ω ^ ((2 * a.val + 1) * e) = n * v a := by
  simp_rw [sum_mul, mul_assoc, pow_mul, inv_pow ω, mul_comm ((_ : K)⁻¹ ^ _)]
  rw [sum_comm, sum_congr rfl fun c _ => by rw [← mul_sum, orth' hω a.2 c.2]]
  simp [Fin.val_inj, mul_comm]

theorem cellRoot_pow : (15719429494184 : Fq) ^ 16384 = -1 := (by reduce_mod_char : (15719429494184 : ZMod 16476570255361) ^ 16384 = -1)
theorem cellRoot_prim : IsPrimitiveRoot ((15719429494184 : Fq) ^ 2) 16384 := by
  have h1 : ¬ ((15719429494184 : Fq) ^ 2) ^ 2 ^ 13 = 1 := by
    rw [← pow_mul, show 2 * 2 ^ 13 = 16384 from rfl, cellRoot_pow]
    exact (by decide : ¬ (-1 : ZMod 16476570255361) = 1)
  have h2 : ((15719429494184 : Fq) ^ 2) ^ 2 ^ (13 + 1) = 1 := by
    rw [← pow_mul, show 2 * 2 ^ (13 + 1) = 16384 * 2 from rfl, pow_mul, cellRoot_pow, neg_one_sq]
  exact IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow h1 h2)
theorem ne_zero_4096 : (16384 : Fq) ≠ 0 := (by decide : (16384 : ZMod 16476570255361) ≠ 0)
theorem cellRoot_odd_pow (k : ℕ) : ((15719429494184 : Fq) ^ (2 * k + 1)) ^ 16384 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, cellRoot_pow, Odd.neg_one_pow ⟨k, rfl⟩]
theorem cell_eq (x : O) (k : Cell) : cell x k = evalAt _ (cellRoot_odd_pow k) x := by
  rw [evalAt_apply, cell]
  exact sum_congr rfl fun e _ => by rw [pow_mul, co_eq]
theorem sum_cells (x : O) {e : ℕ} (he : e < 16384) :
    ∑ k : Fin 16384, cell x k * (15719429494184 : Fq)⁻¹ ^ ((2 * k.val + 1) * e) = 16384 * (co x e : Fq) :=
  (sum_values cellRoot_prim (fun i => (co x i : Fq)) he).trans (by rw [Nat.cast_ofNat])
end Facts

theorem cell_add (x y : O) (c : Cell) : cell (x + y) c = cell x c + cell y c := by
  rw [cell, cell, cell, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by rw [co_add, Int.cast_add, add_mul]
theorem cell_smul (a : ℤ) (x : O) (c : Cell) : cell (a • x) c = a * cell x c := by
  rw [cell, cell, mul_sum]
  exact sum_congr rfl fun e _ => by rw [co_smul, Int.cast_mul, mul_assoc]
theorem cell_neg (x : O) (c : Cell) : cell (-x) c = -cell x c := by
  rw [← neg_one_smul ℤ x, cell_smul, Int.cast_neg, Int.cast_one, neg_one_mul]
theorem cell_sub (x y : O) (c : Cell) : cell (x - y) c = cell x c - cell y c := by
  rw [sub_eq_add_neg, cell_add, cell_neg, sub_eq_add_neg]
theorem cell_zero (c : Cell) : cell 0 c = 0 := by
  rw [← zero_smul ℤ (0 : O), cell_smul, Int.cast_zero, zero_mul]
theorem cell_sum (s : Finset ι) (f : ι → O) (c : Cell) : cell (∑ i ∈ s, f i) c = ∑ i ∈ s, cell (f i) c := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, cell_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, cell_add, ih]
theorem cell_mul (x y : O) (c : Cell) : cell (x * y) c = cell x c * cell y c := by
  rw [Facts.cell_eq, Facts.cell_eq, Facts.cell_eq]; exact map_mul _ x y
theorem cell_dot (x y : O) (c : Cell) : cell (dot x y) c = cell x c * cell y c := cell_mul x y c
theorem co_uncell (v : Cell → Fq) {i : ℕ} (hi : i < 16384) : co (uncell v) i =
    (16384⁻¹ * ∑ c : Cell, v c * 15719429494184⁻¹ ^ ((2 * c.val + 1) * i)).valMinAbs := by
  rw [uncell, co_poly, if_pos ⟨one_dvd _, by omega⟩, Nat.div_one]
theorem cell_uncell (v : Cell → Fq) (c : Cell) : cell (uncell v) c = v c := by
  rw [cell, sum_congr rfl fun e he => by rw [co_uncell v (mem_range.1 he), ZMod.coe_valMinAbs, mul_assoc], ← mul_sum]
  refine (congrArg _ (Facts.sum_coefficients Facts.cellRoot_prim v c)).trans ?_
  rw [Nat.cast_ofNat, inv_mul_cancel_left₀ Facts.ne_zero_4096]
theorem cell_congr (h : Cong q x y) (c : Cell) : cell x c = cell y c :=
  sum_congr rfl fun e _ => by rw [(ZMod.intCast_eq_intCast_iff _ _ q).2 ((cong_iff q x y).1 h _)]
theorem cell_inj : (∀ c, cell x c = cell y c) ↔ Cong q x y := by
  refine ⟨fun h => (cong_iff q x y).2 fun i => ?_, cell_congr⟩
  by_cases hi : i < 16384
  · have hx := Facts.sum_cells x hi
    have hy := Facts.sum_cells y hi
    rw [sum_congr rfl fun k _ => by rw [h], hy] at hx
    have := mul_left_cancel₀ Facts.ne_zero_4096 hx
    exact (ZMod.intCast_eq_intCast_iff _ _ q).1 this.symm
  · rw [co_eq_zero x (by omega), co_eq_zero y (by omega)]
theorem cong_uncell_cell (x : O) : Cong q (uncell (cell x)) x := cell_inj.1 (cell_uncell _)
theorem equiv_of_inverse {A B C : Type} [Add A] [Add B] (f : A → B) (g : B → A) (h1 : ∀ a, g (f a) = a)
    (h2 : ∀ b, f (g b) = b) (h3 : ∀ a a', f (a + a') = f a + f a') (s : C → A) (t : C → B) (h : ∀ x, f (s x) = t x) :
    ∃ e : A ≃+ B, ∀ x, e (s x) = t x := ⟨⟨⟨f, g, h1, h2⟩, fun {a a'} => h3 a a'⟩, h⟩
theorem exists_cellEquiv : ∃ e : (Fin 16384 → Fq) ≃+ (Cell → Fq), ∀ x, e (fun i => (co x i : Fq)) = cell x := by
  let g (v : Fin 16384 → Fq) : O := poly 1 fun i => (nth v i).valMinAbs
  have hg (v : Fin 16384 → Fq) (i : Fin 16384) : (co (g v) i : Fq) = v i := by
    rw [co_poly, if_pos ⟨one_dvd _, by have := i.2; omega⟩, Nat.div_one, ZMod.coe_valMinAbs, nth, dif_pos i.2]
  have hc {x y : O} (h : ∀ i : Fin 16384, (co x i : Fq) = co y i) : Cong q x y := (cong_iff q x y).2 fun i => by
    by_cases hi : i < 16384
    · exact (ZMod.intCast_eq_intCast_iff _ _ q).1 (h ⟨i, hi⟩)
    · rw [co_eq_zero x (by omega), co_eq_zero y (by omega)]
  have he (x : O) : cell (g fun i => (co x i : Fq)) = cell x := funext (cell_congr (hc (hg _)))
  clear_value g
  refine equiv_of_inverse (fun v => cell (g v)) (fun w i => (co (uncell w) i : Fq)) (fun v => funext fun i => ?_)
    (fun w => ?_) (fun v w => funext fun c => ?_) _ _ he
  · exact ((ZMod.intCast_eq_intCast_iff _ _ q).2 ((cong_iff q _ _).1 (cong_uncell_cell (g v)) i)).trans (hg v i)
  · exact (he _).trans (funext (cell_uncell w))
  · exact (cell_congr (hc fun i => by rw [co_add, Int.cast_add, hg, hg, hg, Pi.add_apply]) c).trans (cell_add _ _ c)
theorem size_uncell (v : Cell → Fq) : 2 * size (uncell v) < q := by
  have h : size (uncell v) ≤ q / 2 := size_le_iff.2 fun i => by
    by_cases hi : i < 16384
    · rw [co_uncell v hi]; exact ZMod.natAbs_valMinAbs_le _
    · rw [co_eq_zero _ (by omega)]; exact Nat.zero_le _
  unfold q P at h ⊢
  omega
theorem const_cells (x y : O) : (co (fold (dot x y)) 0 : Fq) = 16384⁻¹ * ∑ c, cell x c * cell y c := by
  have h := Facts.sum_cells (dot x y) (e := 0) (by norm_num)
  rw [sum_congr rfl fun k _ => by rw [mul_zero, pow_zero, mul_one, cell_dot]] at h
  rw [h, inv_mul_cancel_left₀ Facts.ne_zero_4096, co_fold_zero]
theorem const_uncell (w : Cell → Fq) (x : O) :
    (co (fold (dot (uncell fun c => 16384 * w c) x)) 0 : Fq) = ∑ c, w c * cell x c := by
  rw [const_cells, mul_sum]
  exact sum_congr rfl fun c _ => by rw [cell_uncell, mul_assoc, inv_mul_cancel_left₀ Facts.ne_zero_4096]

theorem digit55_le (d : ℕ) (c : ℤ) : |digit55 d c| ≤ 22 := by
  rw [digit55, abs_le]
  omega
theorem sum_digit55 {c : ℤ} (h : |c| ≤ 8407562695312) : ∑ d ∈ range 8, 45 ^ d * digit55 d c = c := by
  rw [abs_le] at h
  simp only [sum_range_succ, sum_range_zero, digit55]
  norm_num
  omega
theorem size_digit55 (d : ℕ) (x : O) : size (onCo (digit55 d) x) ≤ 22 := size_le_iff.2 fun i => by
  have := abs_le.1 (digit55_le d (co x i))
  rw [co_onCo]
  split_ifs
  · omega
  · exact Nat.zero_le _
theorem sum_onCo_digit55 (h : size x ≤ 8407562695312) : ∑ d ∈ range 8, ((45 : ℤ) ^ d) • onCo (digit55 d) x = x :=
  ext_co fun i hi => by
    have := natAbs_le_size x i
    rw [co_sum, sum_congr rfl fun d _ => by rw [co_smul, co_onCo, if_pos hi], sum_digit55 (abs_le.2 (by omega))]
end Moulin.Engine
