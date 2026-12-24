import Pingo.Coin.Proof.Ripple

/-! # Lemma 9 (d): the lack

The geometric masses sum to `ρ₀^x - ρ₀^y` over `x ≤ e < y`. For each value of the honest total, each part of the lack is such a
finite sum of masses of `E_∞`. -/
noncomputable section
namespace Pingo.Coin.Proof
open Common Finset Classical
open scoped ENNReal

lemma sum_geometric {x y : ℤ} (h : x ≤ y) : ∑ e ∈ Ico x y, geometric e = rho ^ x - rho ^ y := by
  induction y, h using Int.le_induction with
  | base => simp
  | succ y hy ih =>
    have e : Ico x (y + 1) = insert y (Ico x y) := by
      ext z
      simp only [mem_Ico, mem_insert]
      omega
    rw [e, sum_insert (by simp), ih, geometric, zpow_add_one₀ rho_pos.ne']
    ring

lemma rho_anti {x y : ℤ} (h : x ≤ y) : rho ^ y ≤ rho ^ x := zpow_le_zpow_right_of_le_one₀ rho_pos rho_lt_one.le h

lemma ofReal_sum_geometric (c : ℝ) (hc : 0 ≤ c) (x y : ℤ) :
    ∑ e ∈ Ico x y, ENNReal.ofReal (c * geometric e) = ENNReal.ofReal c * ENNReal.ofReal (rho ^ x - rho ^ y) := by
  rcases le_total x y with h | h
  · rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg hc (geometric_pos e).le, ← mul_sum, sum_geometric h,
      ENNReal.ofReal_mul hc]
  · rw [Ico_eq_empty_of_le h, sum_empty, ENNReal.ofReal_of_nonpos (sub_nonpos.2 (rho_anti h)), mul_zero]

lemma sum_coinInf (x y : ℤ) :
    ENNReal.ofReal (1 - eps) * ENNReal.ofReal (rho ^ x - rho ^ y) ≤ ∑ e ∈ Ico x y, coinInf e ∧
      ∑ e ∈ Ico x y, coinInf e ≤ ENNReal.ofReal (1 + eps) * ENNReal.ofReal (rho ^ x - rho ^ y) := by
  rw [← ofReal_sum_geometric _ (by linarith [eps_lt_one]), ← ofReal_sum_geometric _ (by linarith [eps_pos])]
  exact ⟨sum_le_sum fun e _ => (within_coinInf e).1, sum_le_sum fun e _ => (within_coinInf e).2⟩

lemma upsilon_apply (r : Row) (p : PMF ℤ) (v : ℤ) : r.upsilon p v = mean p fun n => r.coinLaw (v - n) := by
  rw [← mean_ind_eq, Row.upsilon, conv]
  simp only [mean_bind', mean_pure']
  rw [mean_comm]
  exact mean_congr _ fun n _ => by simp only [add_comm _ n, mean_shift]

/-- The mass of a part of `Υ_∞` on a set of values, as a mean over the honest total of finite sums. -/
lemma tsum_part (I : Set ℤ) (p : PMF ℤ) (P : ℤ → Prop) (s : ℤ → Finset ℤ)
    (h : ∀ n e, e ∈ s n ↔ P (e + n) ∧ e / 256 ∈ I) :
    ∑' v, (if P v then upsilonPart I p v else 0) = mean p fun n => ∑ e ∈ s n, coinInf e := by
  have a : ∀ v, (if P v then upsilonPart I p v else 0) = ∑' n, p n * if P v then coinPart I (v - n) else 0 := fun v => by
    split_ifs
    · rfl
    · simp
  simp only [a]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  rw [ENNReal.tsum_mul_left, ← (Equiv.addRight n).tsum_eq, tsum_eq_sum (s := s n)]
  · congr 1
    refine sum_congr rfl fun e he => ?_
    obtain ⟨h1, h2⟩ := (h n e).1 he
    simp only [Equiv.coe_addRight, add_sub_cancel_right, h1, if_true, coinPart_eq, h2]
  · intro e he
    rw [h, not_and_or] at he
    rcases he with he | he <;> simp [he, coinPart_eq]

lemma tsum_lack (r : Row) (p : PMF ℤ) (top bottom : ℤ) : ∑' v, r.lack p top bottom v =
    mean p (fun n => ∑ e ∈ Ico (r.v0 - top - n) 0, coinInf e) +
      mean p fun n => ∑ e ∈ Ico (256 * r.nE : ℤ) (r.v1 - bottom - n), coinInf e := by
  unfold Row.lack
  rw [ENNReal.tsum_add, ← tsum_part (Set.Iio 0) p (fun v => r.v0 - top ≤ v),
    ← tsum_part (Set.Ici (r.nE : ℤ)) p fun v => v < r.v1 - bottom]
  · congr!
  · intro n e
    simp only [mem_Ico, Set.mem_Ici]
    omega
  · intro n e
    simp only [mem_Ico, Set.mem_Iio]
    omega

lemma rho_chain (n : ℕ) : rho ^ (256 * n : ℤ) = 2⁻¹ ^ n := by
  rw [zpow_mul, show rho ^ (256 : ℤ) = rho ^ 256 from zpow_natCast rho 256, rho_pow, zpow_natCast]

/-- Each mass of `E_∞` lies in the coin or in one of the two outer parts. -/
lemma coinInf_le (r : Row) (e : ℤ) :
    coinInf e ≤ r.coinLaw e + (coinPart (Set.Iio 0) e + coinPart (Set.Ici (r.nE : ℤ)) e) := by
  rw [Row.coinLaw, coinLaw_apply, coinPart_eq, coinPart_eq]
  simp only [Set.mem_Iio, Set.mem_Ici]
  by_cases h : 0 ≤ e ∧ e < 256 * r.nE
  · rw [if_pos h, add_assoc]
    exact le_self_add
  · rcases lt_or_ge e 0 with h0 | h0
    · rw [if_pos (show e / 256 < 0 by omega)]
      exact le_add_left le_self_add
    · rw [if_pos (show (r.nE : ℤ) ≤ e / 256 by omega)]
      exact le_add_left le_add_self

theorem lack : Lack := by
  intro r p
  refine ⟨fun top bottom => ⟨fun v h0 h1 => ?_, ?_, ?_⟩, fun m m' h => ?_, fun m m' h => ?_⟩
  · rw [Row.lack, if_pos h0, if_pos h1, upsilon_apply, upsilonPart, upsilonPart, ← mean_add, ← mean_add]
    exact mean_mono p fun n _ => coinInf_le r _
  · rw [tsum_lack, mul_add, Row.deltaPlus, Row.deltaMinus, ← mean_mul, ← mean_mul]
    refine add_le_add (mean_mono p fun n _ => ?_) (mean_mono p fun n _ => ?_)
    · simpa only [zpow_zero] using (sum_coinInf (r.v0 - top - n) 0).2
    · simpa only [rho_chain] using (sum_coinInf (256 * r.nE) (r.v1 - bottom - n)).2
  · rw [tsum_lack, mul_add, Row.deltaPlus, Row.deltaMinus, ← mean_mul, ← mean_mul]
    refine add_le_add (mean_mono p fun n _ => ?_) (mean_mono p fun n _ => ?_)
    · simpa only [zpow_zero] using (sum_coinInf (r.v0 - top - n) 0).1
    · simpa only [rho_chain] using (sum_coinInf (256 * r.nE) (r.v1 - bottom - n)).1
  · exact mean_mono p fun n _ => ENNReal.ofReal_le_ofReal (sub_le_sub_right (rho_anti (by omega)) _)
  · exact mean_mono p fun n _ => ENNReal.ofReal_le_ofReal (sub_le_sub_left (rho_anti (by omega)) _)

theorem lackFinite : LackFinite := by
  intro r p m
  refine ⟨?_, mean_le p fun n _ => ?_⟩
  · rw [← mean_mul]
    refine mean_mono p fun n _ => ?_
    have e : Real.exp (delta * n) = rho ^ (-n) := by
      rw [rho_eq_exp, ← Real.rpow_intCast, ← Real.exp_mul]
      congr 1
      push_cast
      ring
    rw [← ENNReal.ofReal_mul (zpow_pos rho_pos _).le, e, ← zpow_add₀ rho_pos.ne', ← sub_eq_add_neg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (ENNReal.ofReal_le_ofReal (sub_le_self _ (zpow_pos rho_pos _).le)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Pingo.Coin.Proof
