import Common.LowBits.Proof.Ball
/-! # The mean energy of a product with a challenge, and the chance of a zero challenge -/
noncomputable section
namespace Common.LowBits
open Classical Finset Function Regularity
open scoped BigOperators

theorem sum_sq_ball (o : Out) : ∑ k, sampleInBall o k ^ 2 ≤ 49 := by
  refine le_trans (sum_le_sum fun k _ => ?_) (sum_abs_sampleInBall o)
  have := abs_sampleInBall_le o k
  have := abs_nonneg (sampleInBall o k)
  rw [← sq_abs]
  nlinarith

/-- With uncorrelated coefficients, the mean square of a coefficient of the product has no cross terms. -/
theorem sum_sq_product {Ω : Type} [Fintype Ω] {n : ℕ} [NeZero n] (c : Ω → Fin n → ℤ)
    (cross : ∀ a b, a ≠ b → ∑ o, c o a * c o b = 0) (t : Fin n → ℤ) (k : Fin n) :
    ∑ o, (∑ e, (if e ≤ k then c o (k - e) else -c o (k - e)) * t e) ^ 2 = ∑ e, t e ^ 2 * ∑ o, c o (k - e) ^ 2 := by
  have sign (o : Ω) (e : Fin n) : (if e ≤ k then c o (k - e) else -c o (k - e)) =
      (if e ≤ k then 1 else -1) * c o (k - e) := by split_ifs <;> simp
  simp only [sign, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm, sum_eq_single e (fun e' _ ne => ?_) (by simp), mul_sum]
  · refine sum_congr rfl fun o _ => ?_
    split_ifs <;> ring
  · have := cross (k - e) (k - e') fun x => ne (sub_right_injective x).symm
    rw [sum_congr rfl (g := fun o => ((if e ≤ k then 1 else -1) * t e * ((if e' ≤ k then 1 else -1) * t e')) *
      (c o (k - e) * c o (k - e'))) fun o _ => by ring, ← mul_sum, this, mul_zero]

theorem sum_energy {Ω : Type} [Fintype Ω] {n : ℕ} [NeZero n] (c : Ω → Fin n → ℤ)
    (cross : ∀ a b, a ≠ b → ∑ o, c o a * c o b = 0) (bound : ∀ o, ∑ k, c o k ^ 2 ≤ 49) (t : Fin n → ℤ) :
    ∑ o, ∑ k, (∑ e, (if e ≤ k then c o (k - e) else -c o (k - e)) * t e) ^ 2 ≤ Fintype.card Ω * (49 * ∑ e, t e ^ 2) := by
  rw [sum_comm]
  simp only [sum_sq_product c cross]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sum, sum_comm, ← mul_assoc, mul_comm _ (t e ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (sum_le_card_nsmul _ _ 49 fun o _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
  exact ((Equiv.subRight e).sum_comp fun k => c o k ^ 2).trans_le (bound o)

theorem energy_eq (v : Vec 6 ℤ) : energy v = ∑ i : Fin 6, ∑ k : Fin 256, v (finProdFinEquiv (i, k)) ^ 2 := by
  rw [energy, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem ballMoment : BallMoment := by
  intro t0
  have key : ∑ o : Out, energy (scale (sampleInBall o) t0) ≤ Fintype.card Out * (49 * energy t0) := by
    simp only [energy_eq]
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => le_trans (le_of_eq ?_)
      (sum_energy sampleInBall (fun _ _ => cross) sum_sq_ball fun e => t0 (finProdFinEquiv (i, e)))
    refine sum_congr rfl fun o _ => sum_congr rfl fun k _ => ?_
    have h1 : (finProdFinEquiv (i, k)).divNat = i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, k))
    have h2 : (finProdFinEquiv (i, k)).modNat = k := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, k))
    simp only [scale, ringMul, h1, h2, Int.cast_id]
  rw [expect_eq_sum_div_card, card_univ, div_le_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm]
  exact_mod_cast key

/-- Once a step has placed a sign, the challenge is not zero. -/
theorem placed (o : Out) (l : List (Fin 256)) (s : (ℕ → ℤ) × ℕ) (h : ∃ k < 256, s.1 k ≠ 0) :
    ∃ k < 256, (l.foldl (ballStep o) s).1 k ≠ 0 := by
  refine foldl_inv (fun s => ∃ k < 256, s.1 k ≠ 0) (ballStep o) (fun s j hs => ?_) l s h
  obtain ⟨c, i⟩ := s
  simp only [ballStep]
  split_ifs with h1 h2
  · exact ⟨j, j.2, by simp⟩
  · exact ⟨j, j.2, by simp⟩
  · exact hs
theorem all_large (o : Out) (l : List (Fin 256)) (c : ℕ → ℤ)
    (h : ∀ k < 256, (l.foldl (ballStep o) (c, 207)).1 k = 0) : ∀ j ∈ l, 207 < j.val := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons] at h
    by_cases c1 : j.val ≤ 207
    · obtain ⟨k, hk, ne⟩ := placed o l (ballStep o (c, 207) j) ⟨j, j.2, by
        simp only [ballStep, if_pos (And.intro (show 207 < 256 by norm_num) c1), update_self]
        split_ifs <;> simp⟩
      exact absurd (h k hk) ne
    · rw [show ballStep o (c, 207) j = (c, 207) from if_neg fun x => c1 x.2] at h
      exact List.forall_mem_cons.2 ⟨by omega, ih h⟩

theorem tail_large (o : Out) (h : sampleInBall o = 0) : ∀ j ∈ (List.ofFn o).drop 8, 207 < j.val := by
  have zero (k : ℕ) (hk : k < 256) : (ball o).1 k = 0 := by
    have := sampleInBall_eq o ⟨k, hk⟩
    rw [h] at this
    generalize ball o = s at this ⊢
    exact this.symm
  unfold ball at zero
  generalize (List.ofFn o).drop 8 = l at zero ⊢
  exact all_large o l _ zero
theorem mem_drop_ofFn {α : Type} {n m : ℕ} (f : Fin n → α) (k : Fin n) (h : m ≤ k.val) : f k ∈ (List.ofFn f).drop m := by
  refine List.mem_iff_getElem.2 ⟨k.val - m, ?_, ?_⟩
  · rw [List.length_drop, List.length_ofFn]; omega
  · rw [List.getElem_drop, List.getElem_ofFn]
    exact congrArg f (Fin.ext (by simp only; omega))
theorem card_self (n : ℕ) : Fintype.card (Fin n → Fin n) = n ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
theorem share_le {Ω : Type} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop} {T : Finset Ω} (h : ∀ o, E o → o ∈ T) :
    chance (unif Ω) E ≤ #T / Fintype.card Ω := by
  rw [chance_unif, expect_eq_sum_div_card, card_univ, sum_boole]
  gcongr
  exact fun o ho => h o (mem_filter.1 ho).2
/-- The strings whose bytes from the ninth on all exceed 207. -/
def large (n : ℕ) : Finset (Fin n → Fin n) :=
  Fintype.piFinset fun k => if k.val < 8 then univ else univ.filter fun b : Fin n => 207 < b.val
theorem mem_large {n : ℕ} {o : Fin n → Fin n} (h : ∀ j ∈ (List.ofFn o).drop 8, 207 < j.val) : o ∈ large n := by
  refine Fintype.mem_piFinset.2 fun k => ?_
  split_ifs with c
  · exact mem_univ _
  · exact mem_filter.2 ⟨mem_univ _, h _ (mem_drop_ofFn o k (by omega))⟩
theorem card_large (n : ℕ) : #(large n) = n ^ #(univ.filter fun k : Fin n => k.val < 8) *
    #(univ.filter fun b : Fin n => 207 < b.val) ^ #(univ.filter fun k : Fin n => ¬ k.val < 8) := by
  rw [large, Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, Fintype.card_fin]
  rw [prod_ite, prod_const, prod_const]

attribute [local irreducible] large in
set_option exponentiation.threshold 2100 in
theorem ballZero : BallZero := by
  have a : #(univ.filter fun b : Fin 256 => 207 < b.val) = 48 := by decide +kernel
  have b : #(univ.filter fun k : Fin 256 => k.val < 8) = 8 := by decide +kernel
  have c : #(univ.filter fun k : Fin 256 => ¬ k.val < 8) = 248 := by decide +kernel
  have size := card_large 256
  rw [a, b, c] at size
  have sub (o : Out) (h : sampleInBall o = 0) : o ∈ large 256 := mem_large (n := 256) (tail_large o h)
  have key := share_le (Ω := Out) (E := fun o => sampleInBall o = 0) sub
  rw [size, card_self 256] at key
  refine key.trans ?_
  norm_num
end Common.LowBits
