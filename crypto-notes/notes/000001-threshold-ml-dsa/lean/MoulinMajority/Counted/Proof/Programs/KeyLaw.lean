import Moulin.Model.Reduction
noncomputable section
namespace MoulinMajority.Counted.Programs.Key
open Classical Finset Shared.Games Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Window
open Shared.Gauss.Numbers (coin)

theorem coin_true {p : ℝ} (h : p ≤ 1) : coin p true = .ofReal p := min_eq_left (ENNReal.ofReal_le_one.2 h)
theorem coin_false {p : ℝ} (h0 : 0 ≤ p) (h : p ≤ 1) : coin p false = .ofReal (1 - p) := by
  change 1 - min (ENNReal.ofReal p) 1 = _
  rw [min_eq_left (ENNReal.ofReal_le_one.2 h), ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
theorem bool_ext {l l' : PMF Bool} (h : l true = l' true) : l = l' := by
  have e := l.tsum_coe; have e' := l'.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at e e'
  ext b; cases b
  · exact (ENNReal.add_right_inj (l'.apply_ne_top true)).1 (by rw [e', ← h, e])
  · exact h
def fall (x : ℝ) : ℝ := Real.exp (-x / constants.nat)
theorem nat_eq : constants.nat = 2834602974720 := by unfold Cst.nat constants; norm_num
theorem fall_pos (x : ℝ) : 0 < fall x := Real.exp_pos _
theorem fall_add (x y : ℝ) : fall (x + y) = fall x * fall y := by unfold fall; rw [← Real.exp_add]; congr 1; ring
theorem fall_mul (n : ℕ) (x : ℝ) : fall (n * x) = fall x ^ n := by unfold fall; rw [← Real.exp_nat_mul]; congr 1; ring
theorem fall_lt {x : ℝ} (h : 0 < x) : fall x < 1 := by
  unfold fall; rw [Real.exp_lt_one_iff, nat_eq]; exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
theorem fall_le {x : ℝ} (h : 0 ≤ x) : fall x ≤ 1 / (1 + x / constants.nat) := by
  have := Real.add_one_le_exp (x / constants.nat)
  have p : 0 ≤ x / constants.nat := by rw [nat_eq]; positivity
  unfold fall; rw [neg_div, Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith)
theorem fall_prod (a : ℝ) : ∀ n : ℕ, (1 - fall a) * ∏ i : Fin n, (1 + fall (a * 2 ^ i.val)) = 1 - fall (a * 2 ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [fall_prod a n, show a * 2 ^ (n + 1) = a * 2 ^ n + a * 2 ^ n by ring, fall_add]; ring
def chance (i : ℕ) : ℝ := fall (2 ^ i) / (1 + fall (2 ^ i))
def total : ℝ := ∏ i : Fin 44, (1 + fall (2 ^ i.val))
def factor (r : Row) : ℝ := Cid constants * fall r.wlo * total
theorem chance_nonneg (i : ℕ) : 0 ≤ chance i := by have := fall_pos (2 ^ i); unfold chance; positivity
theorem chance_le (i : ℕ) : chance i ≤ 1 := by
  have := fall_pos (2 ^ i); unfold chance; rw [div_le_one (by positivity)]; linarith
theorem total_pos : 0 < total := prod_pos fun i _ => by have := fall_pos (2 ^ i.val); positivity
theorem cdig_eq : Cdig constants * (1 - fall (3 * 2 ^ 42)) = 1 - fall (2 ^ 31) := by
  have x : xI constants = fall (2 ^ 42) := by unfold xI fall Cst.lam; congr 1; ring
  have p : ∀ i : Fin 11, (1 - pI constants i) * (1 + fall (2 ^ 31 * 2 ^ i.val)) = 1 := fun i => by
    have e : Real.exp (constants.lam * 2 ^ (31 + i.val)) * fall (2 ^ 31 * 2 ^ i.val) = 1 := by
      unfold fall Cst.lam; rw [← Real.exp_add, Real.exp_eq_one_iff]; ring
    have := Real.exp_pos (constants.lam * 2 ^ (31 + i.val))
    unfold pI; field_simp; linarith
  have q : (∏ i, (1 - pI constants i)) * ∏ i : Fin 11, (1 + fall (2 ^ 31 * 2 ^ i.val)) = 1 := by
    rw [← prod_mul_distrib]; simp only [p, prod_const_one]
  have s := fall_prod (2 ^ 31) 11
  have t : fall (3 * 2 ^ 42) = fall (2 ^ 42) ^ 3 := by rw [← fall_mul]; norm_num
  have u := fall_pos (2 ^ 42)
  rw [show (2 : ℝ) ^ 31 * 2 ^ 11 = 2 ^ 42 by norm_num] at s
  unfold Cdig tI; rw [x, t]
  generalize fall (2 ^ 42) = z at *
  simp only [Fin.val_zero, pow_zero]
  rw [show 1 - z ^ 3 = (1 - z) * (1 + z + z ^ 2) by ring, ← s]
  field_simp
  linear_combination (1 - fall (2 ^ 31)) * q
theorem fh0_le : 0 ≤ fh0 constants ∧ fh0 constants * fall (2 ^ 33) ≤ 1 := by
  have l : 0 ≤ constants.lam := by unfold Cst.lam; rw [nat_eq]; positivity
  have h0 : 0 ≤ (∑ u : Fin (2 ^ 31), Real.exp (constants.lam * u.val)) / hU := by unfold hU; positivity
  have h : (∑ u : Fin (2 ^ 31), Real.exp (constants.lam * u.val)) / hU ≤ Real.exp (constants.lam * 2 ^ 31) := by
    rw [div_le_iff₀ (by unfold hU; positivity)]
    refine (sum_le_card_nsmul _ _ (Real.exp (constants.lam * 2 ^ 31)) fun u _ => Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by exact_mod_cast u.isLt.le) l)).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]; unfold hU; norm_num
  refine ⟨pow_nonneg h0 4, (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 4) (fall_pos _).le).trans_eq ?_⟩
  unfold fall Cst.lam; rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]; push_cast; ring
theorem cid_nonneg : 0 ≤ Cid constants := by
  have a := cdig_eq; have b := fall_lt (x := 3 * 2 ^ 42) (by norm_num); have c := fall_lt (x := 2 ^ 31) (by norm_num)
  have : 0 ≤ Cdig constants := by by_contra h; nlinarith
  have := fh0_le.1
  unfold Cid hU; positivity
theorem factor_le {r : Row} (h : 2 ^ 33 + 10 ^ 12 ≤ r.wlo) : factor r ≤ 1 := by
  have a := cdig_eq; have b := fall_lt (x := 3 * 2 ^ 42) (by norm_num); have c := fall_lt (x := 2 ^ 31) (by norm_num)
  have c1 := fall_lt (x := 1) one_pos
  have hC : 0 ≤ Cdig constants := by by_contra h; nlinarith
  have z : (1 - fall 1) * total ≤ 1 := by
    have := fall_prod 1 44; simp only [one_mul] at this
    have := fall_pos (2 ^ 44); unfold total; linarith
  have ber : 1 - fall (2 ^ 31) ≤ 2 ^ 31 * (1 - fall 1) := by
    have key : ∀ n : ℕ, 1 - fall n ≤ n * (1 - fall 1) := fun n => by
      have := one_add_mul_le_pow (a := fall 1 - 1) (by have := fall_pos 1; linarith) n
      rw [add_sub_cancel, ← fall_mul, mul_one] at this; linarith
    exact_mod_cast key (2 ^ 31)
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le h
  have w : fall r.wlo = fall (2 ^ 33) * (fall (10 ^ 12) * fall d) := by rw [e, ← fall_add, ← fall_add]; push_cast; congr 1; ring
  have d1 : fall d ≤ 1 := (fall_le d.cast_nonneg).trans (by
    rw [nat_eq]; exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity))
  have s : fall (10 ^ 12) ≤ 1 - fall (3 * 2 ^ 42) := by
    have u := fall_le (x := 10 ^ 12) (by norm_num); have v := fall_le (x := 3 * 2 ^ 42) (by norm_num)
    rw [nat_eq] at u v; norm_num at u v ⊢; linarith
  have p1 := fall_pos (10 ^ 12); have p2 := fall_pos d; have p3 := total_pos; have p4 := fall_pos (2 ^ 33)
  have k1 : Cdig constants * (fall (10 ^ 12) * fall d) ≤ 2 ^ 31 * (1 - fall 1) := by
    refine le_trans ?_ ber; rw [← a]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right p1.le d1).trans s) hC
  calc factor r = (fh0 constants * fall (2 ^ 33)) * (Cdig constants * (fall (10 ^ 12) * fall d) * total / 2 ^ 31) := by
        unfold factor Cid hU; rw [w]; ring
    _ ≤ 1 * 1 := mul_le_mul fh0_le.2 (by rw [div_le_one (by norm_num)]; nlinarith) (by positivity) one_pos.le
    _ = 1 := one_mul 1
theorem factor_nonneg (r : Row) : 0 ≤ factor r := mul_nonneg (mul_nonneg cid_nonneg (fall_pos _).le) total_pos.le
end MoulinMajority.Counted.Programs.Key
