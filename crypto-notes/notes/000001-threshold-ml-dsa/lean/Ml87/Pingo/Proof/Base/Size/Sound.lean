import Ml87.Pingo.Proof.Base.Scores.Cheaters
import Ml87.Pingo.Proof.Base.Size.Poly
-- A copy of `Pingo.Bound.Proof.Size.Sound`, cut to what is used here.
/-! # Lemmas toward a bound on the mean mass of the lack -/
set_option exponentiation.threshold 400
noncomputable section
namespace Pingo.Bound.Size
open Real Polynomial Common Pingo.Coin Pingo.Scores Pingo.Relation
open scoped ENNReal

lemma indep_sum (p : PMF ℤ) (n : ℕ) : (indep fun _ : Fin n => p).map (fun m => ∑ j, m j) = sumOf p n := by
  have (k : ℕ) (e : Fin n ≃ Fin k) (h : k = n) : ((each k fun _ => p).map (· ∘ e)).map (fun m => ∑ j, m j) = sumOf p n := by
    subst h
    rw [PMF.map_comp, sumOf]
    exact congrArg (PMF.map · _) (funext fun v => e.sum_comp v)
  exact this _ (Fintype.equivFin _) (Fintype.card_fin n)

lemma rho_zpow (z : ℤ) : rho ^ z = exp (-(delta * z)) := by
  rw [Coin.Proof.rho_eq_exp, ← rpow_intCast, ← exp_mul, neg_mul]

lemma plus_eq (r : Row) (p : PMF ℤ) (m : ℤ) : r.deltaPlus p m = mean p fun n => gate r.v0 (m + n) :=
  congrArg _ (_root_.funext fun n => by rw [gate, rho_zpow]; congr 3; push_cast; ring)

lemma half_pow (n : ℕ) : (2⁻¹ : ℝ) ^ n = exp (-(delta * (256 * n))) := by
  rw [← Coin.Proof.rho_pow, ← pow_mul, ← zpow_natCast, rho_zpow]; push_cast; rfl

lemma minus_gate (r : Row) (p : PMF ℤ) (m : ℤ) :
    r.deltaMinus p m ≤ 2⁻¹ ^ r.nE * mean p fun n => gate (256 * r.nE - r.v1) (-m + -n) := by
  rw [← mean_mul]
  refine mean_mono _ fun n _ => ?_
  rw [gate, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set y := delta * (-m + -n - (256 * r.nE - r.v1) : ℤ) with hy
  have e : rho ^ (r.v1 - m - n : ℤ) = 2⁻¹ ^ r.nE * exp (-y) := by
    rw [rho_zpow, half_pow, ← exp_add, hy]; congr 1; push_cast; ring
  rw [e]
  nlinarith [add_one_le_exp y, add_one_le_exp (-y), show (0 : ℝ) < 2⁻¹ ^ r.nE by positivity]

/-- One side, for `h` honest scores and `k` scores of cheaters. -/
lemma side_le {p q : PMF ℤ} {P P' Q Q' : ℕ[X]} {lo m x₀ : ℤ} {n k : ℕ} (n1 : 1 ≤ n) (n2 : n ≤ 17) (hk : k ≤ n)
    (hp : Covers p P lo (2 ^ 128) (3 * 2 ^ 128) (2⁻¹ ^ 136)) (hq : Covers q Q m (2 ^ 128) (3 * 2 ^ 128) 0)
    (tp : Tilts 0 P P') (tq : Tilts 0 Q Q') (s : P.eval 1 < 2 ^ 129 ∧ P'.eval 1 < 2 ^ 129 ∧ Q.eval 1 < 2 ^ 129 ∧ Q'.eval 1 < 2 ^ 129)
    (x0 : 0 ≤ x₀) (i0 : 0 ≤ x₀ - (n - k : ℕ) * lo - k * m) :
    2 ^ (128 * n) * mean (sumOf q k) (fun a => mean (sumOf p (n - k)) fun b => gate x₀ (a + b)) ≤
      beyond (129 * n + 1) (P.eval (2 ^ (129 * n + 1))) (P'.eval (2 ^ (129 * n + 1))) (Q.eval (2 ^ (129 * n + 1)))
        (Q'.eval (2 ^ (129 * n + 1))) (n - k) k (x₀ - (n - k : ℕ) * lo - k * m).toNat + (2 ^ (128 * n - 100) : ℕ) := by
  obtain ⟨e, e1, -, e3⟩ := (hq.pow k).conv (r := (sumOf q k).bind fun a => (sumOf p (n - k)).map (a + ·)) (hp.pow (n - k))
    fun g => by simp only [mean_bind, mean_map]
  have a := e3 _ 1 (gate_mono x₀) (gate_le x0)
  have sum {A B : ℕ[X]} (h : A.eval 1 < 2 ^ 129) (h' : B.eval 1 < 2 ^ 129) : (A ^ (n - k) * B ^ k).eval 1 < 2 ^ (129 * n + 1) - 1 := by
    have : (A ^ (n - k) * B ^ k).eval 1 ≤ 2 ^ (129 * n) := by
      rw [eval_mul, eval_pow, eval_pow, pow_mul]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left h.le _) (Nat.pow_le_pow_left h'.le _)).trans_eq
        (by rw [← pow_add, Nat.sub_add_cancel hk])
    have := Nat.one_lt_two_pow (show 129 * n ≠ 0 by omega)
    rw [pow_succ]; omega
  have b := act_gate_le ((tp.pow (n - k)).mul (tq.pow k)) (sum s.1 s.2.2.1) (sum s.2.1 s.2.2.2) (k * m + (n - k : ℕ) * lo)
    (x₀ - (n - k : ℕ) * lo - k * m).toNat
  rw [Int.toNat_of_nonneg i0, show k * m + (n - k : ℕ) * lo + (x₀ - (n - k : ℕ) * lo - k * m) = x₀ by ring, mul_comm (P ^ _)] at b
  simp only [mean_bind, mean_map, one_mul] at a
  rw [← pow_add, Nat.add_sub_cancel' hk] at a e1
  rw [← pow_mul] at a
  refine a.trans (add_le_add (b.trans (le_of_eq ?_)) (e1.trans ?_))
  · simp only [beyond, eval_mul, eval_pow, mul_comm (Q.eval _ ^ k)]
  have c : ((n - k : ℕ) * 3 ^ n : ℝ≥0∞) ≤ 2 ^ 36 := by
    have : (n - k) * 3 ^ n ≤ 2 ^ 36 :=
      (Nat.mul_le_mul (show n - k ≤ 17 by omega) (Nat.pow_le_pow_right (by norm_num) n2)).trans (by norm_num)
    exact_mod_cast this
  have d : (2 : ℝ≥0∞) ^ (128 * n) = 2 ^ 100 * 2 ^ (128 * n - 100) := by rw [← pow_add]; congr 1; omega
  calc _ = ((n - k : ℕ) * 3 ^ n : ℝ≥0∞) * 2 ^ 100 * 2⁻¹ ^ 136 * 2 ^ (128 * n - 100) := by rw [mul_pow, ← pow_mul, d]; ring
    _ ≤ 2 ^ 36 * 2 ^ 100 * 2⁻¹ ^ 136 * 2 ^ (128 * n - 100) := by gcongr
    _ = _ := by rw [← pow_add, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp)]; simp

lemma combine {x y : ℝ≥0∞} {p m n j z : ℕ} (n1 : 1 ≤ n) (a : 2 ^ (128 * n) * x ≤ p + (2 ^ (128 * n - 100) : ℕ))
    (b : 2 ^ (128 * n) * y ≤ m + (2 ^ (128 * n - 100) : ℕ))
    (t : (p + m / 2 ^ j + 1 + 2 ^ (128 * n) / 2 ^ 99) * 2 ^ 72 * 10 ^ 5 ≤ z * 2 ^ (128 * n)) :
    (x + 2⁻¹ ^ j * y) * (2 ^ 72 * 10 ^ 5) ≤ z := by
  have d : (2⁻¹ : ℝ≥0∞) ^ j * m ≤ (m / 2 ^ j + 1 : ℕ) := by
    have := (Nat.cast_le (α := ℝ≥0∞)).2 (Nat.lt_mul_div_succ m (Nat.two_pow_pos j)).le
    refine (mul_le_mul_right this _).trans_eq ?_
    rw [Nat.cast_mul, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, one_mul]
  have e : 2 ^ (128 * n) / 2 ^ 99 = 2 ^ (128 * n - 100) + 2 ^ (128 * n - 100) := by
    rw [Nat.pow_div (by omega) two_pos, ← two_mul, ← pow_succ']; congr 1; omega
  have one : (2⁻¹ : ℝ≥0∞) ^ j ≤ 1 := pow_le_one₀ zero_le (by simp)
  have s : 2 ^ (128 * n) * (x + 2⁻¹ ^ j * y) ≤ (p + m / 2 ^ j + 1 + 2 ^ (128 * n) / 2 ^ 99 : ℕ) := by
    rw [mul_add, mul_left_comm, e, add_assoc p, Nat.cast_add, Nat.cast_add p, Nat.cast_add (2 ^ _)]
    refine (add_le_add a ((mul_le_mul_right b _).trans ((mul_add _ _ _).trans_le
      (add_le_add d (mul_le_of_le_one_left' one))))).trans_eq (by ring)
  refine (ENNReal.mul_le_mul_iff_right (a := 2 ^ (128 * n)) (by simp) (by finiteness)).1 ?_
  rw [← mul_assoc, mul_comm _ (z : ℝ≥0∞)]
  refine (mul_le_mul_left s _).trans ?_
  rw [mul_assoc] at t
  generalize p + m / 2 ^ j + 1 + 2 ^ (128 * n) / 2 ^ 99 = u at t
  exact_mod_cast t

lemma lackMean_le (r : Row) (h k : ℕ) : lackMean (Fin k) r (honestTotal (Fin h) (dev r)) ≤
    (mean (sumOf (topLaw r) k) fun a => mean (sumOf (pi1 (dev r)) h) fun b => gate r.v0 (a + b)) + 2⁻¹ ^ r.nE *
      mean (sumOf ((bottomLaw r).map Neg.neg) k) fun a => mean (sumOf ((pi1 (dev r)).map Neg.neg) h) fun b =>
        gate (256 * r.nE - r.v1) (a + b) := by
  rw [lackMean, tops, bottoms, honestTotal, indep_sum, indep_sum, indep_sum, ← mean_sumOf_neg, ← mean_mul,
    _root_.funext (plus_eq r _)]
  exact add_le_add_right (mean_mono _ fun a _ => (minus_gate r _ a).trans_eq (by rw [← mean_sumOf_neg])) _

end Pingo.Bound.Size
