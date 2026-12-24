import LowerBounds.Reject.Many.Gauss.Statement
import LowerBounds.Reject.Many.Gauss.Proof.Chain
import LowerBounds.Reject.Gauss.Proof.Numbers
import LowerBounds.Reject.Checked.Main
/-! # Many challenges on the reals: free and checked inputs, and the counts -/
noncomputable section
namespace LowerBounds.Reject.Many.Gauss
open Real Common Function
open LowerBounds.Reject.Gauss (State Strategy honest Weights level rarity gain discount Mldsa65 Model level_pos weight65)
open scoped ENNReal

variable {T R n K : ℕ} {D : Type} {M : MModel T R n K D}

/-- Bounds for one party at each challenge multiply along the chain, at `K` times the error. -/
theorem pass_le_prod (ht : ∀ k, (M.one k).TestOk) {ρ : Fin T → ℝ} {lam ε : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hlam : 0 ≤ lam)
    (hε : 0 ≤ ε) (hlt : lam * (K * ε) < 1) (hk : M.KeyFree ε)
    (hstep : ∀ k j B G, (∀ i, (M.one k).Allowed i (B i)) → B j = honest → (∀ d, Measurable (G d)) →
      (M.one k).pass B ≤ ENNReal.ofReal (ρ j) * mean (M.one k).data ((M.one k).best B j) +
        ENNReal.ofReal lam * (M.one k).simError j B G) :
    M.passHonest ≤ K * ENNReal.ofReal (∏ j, ρ j / (1 - lam * (K * ε))) := by
  refine chain_many M.Allowed honest (fun j k => (M.one k).allowed_honest j) (fun k B => (M.one k).pass B)
    (fun k B hB => Model.pass_le_one (ht k) fun i => hB i k) hρ hlam hε hlt fun j B hB hj k S hS => ?_
  obtain ⟨G, hG, herr⟩ := hk j B hB hj
  refine (hstep k j B (G k) (fun i => hB i k) hj (hG k)).trans (add_le_add (mul_le_mul_right ?_ _)
    (mul_le_mul_right ((Finset.single_le_sum (f := fun k => (M.one k).simError j B (G k)) (fun _ _ => zero_le)
      (Finset.mem_univ k)).trans herr) _))
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨y, hy, h⟩ := Model.reach_best j (ht k) (fun i => hB i k) (δ := δ) (by exact_mod_cast hδ.ne')
  exact h.trans (add_le_add_left (hS y fun _ => hy) _)

theorem passHonest_le (ht : ∀ k, (M.one k).TestOk) {a : ℝ≥0∞} (ha : 1 ≤ a) : M.passHonest ≤ K * a :=
  sum_le_mul (fun k => (M.one k).passHonest) fun k => (Model.pass_le_one (ht k) (M.one k).allowed_honest).trans ha

theorem lowerBound_holds : LowerBound := by
  intro T R n K D M τ ε b₀ cut κ w hM hτ hw hε hk hK hx hκ0 hκ2 hκb
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · simp [MModel.passHonest, MModel.pass]
  have ht := fun k => (hM k).1
  have hKε : 0 < K * ε := by positivity
  set x := gain (K * ε) cut with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hKε) (by positivity)
  have hx1 : 0 < 1 - x := sub_pos.2 hx
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine passHonest_le ht (ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_))
    rw [neg_zero, exp_zero, one_le_div (by positivity)]; nlinarith
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  have hL := level_pos hK
  have hη : 0 < x / (1 - x) := by positivity
  set M₀ := M.one ⟨0, hK0⟩
  have hkept : ∀ j, 0 ≤ M₀.kept j τ cut κ w := fun j => by
    have := M₀.inverse_nonneg j hτ hw
    unfold Model.kept; positivity
  have hl : (1 + 1 / (x / (1 - x))) * (1 + √(rarity cut)) ^ 2 * (K * ε) = x := by
    have : (1 + √(rarity cut)) ^ 2 * (K * ε) = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hKε.le]; ring
    rw [mul_assoc, this]; field_simp; ring
  have main := pass_le_prod ht (ρ := fun j => (1 + x / (1 - x)) * M₀.kept j τ cut κ w)
    (fun j => mul_nonneg (by positivity) (hkept j)) (by positivity) hε.le (hl.trans_lt hx) hk
    fun k j B G hB hj hG => Model.step j (ht k) (hM k).2.1 hτ (hM k).2.2.1 hw (Model.spread_ne hb (hM k).2.2.2 j)
      hK hκ hκ2 hη hB hj hG
  refine main.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  have e : ∀ j, (1 + x / (1 - x)) * M₀.kept j τ cut κ w / (1 - x) = M₀.kept j τ cut κ w / (1 - x) ^ 2 := fun j => by
    field_simp; ring
  simp_rw [hl, e]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
  exact div_le_div_of_nonneg_right (Model.prod_kept_le (hM _).2.1 hτ hw (hM _).2.2.2 hK hκ hκb) (by positivity)

theorem oneChallengeChecked_holds : OneChallengeChecked := by
  intro T R n K D M ε hK hk
  obtain ⟨k, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => (M.one k).passHonest)
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have h : M.passHonest ≤ K * (M.one k).passHonest :=
    sum_le_mul (fun k => (M.one k).passHonest) fun i => hmax i (Finset.mem_univ i)
  refine ⟨k, h, fun j => ?_⟩
  obtain ⟨G, hG, herr⟩ := hk j
  refine ⟨G k, hG k, ((Finset.single_le_sum (f := fun k => (M.one k).simError j (fun _ => honest) (G k))
    (fun _ _ => zero_le) (Finset.mem_univ k)).trans herr).trans ?_⟩
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast, mul_comm (K : ℝ≥0∞), mul_assoc]
  exact mul_le_mul_right h _

theorem checkedBound_holds : CheckedBound := by
  intro T R n K D M τ ε b₀ cut κ w m hM hτ hm hw hε hk hK hx hκ0 hκ2 hκb
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · simp [MModel.passHonest, MModel.pass]
  obtain ⟨k, h1, h2⟩ := oneChallengeChecked_holds T R n K D M ε hK0 hk
  exact h1.trans (mul_le_mul_right (Checked.lowerBound T R n D (M.one k) τ (K * ε) b₀ cut κ w m (hM k).1 (hM k).2.1 hτ
    (hM k).2.2.1 hm hw (hM k).2.2.2 (by positivity) h2 hK hx hκ0 hκ2 hκb) _)

/-! ## The counts at 256 challenges -/

theorem gain_many : gain ((256 : ℕ) * (1 / 2 ^ 64)) 7.3 ≤ 0.009826 := by
  have h0 : √(2 * π) ≤ 2.50663 := sqrt_le_iff.2 ⟨by norm_num, by have := pi_lt_d6; norm_num at this ⊢; linarith⟩
  have h1 := Reject.Gauss.exp_nat_le 26
  have h2 : exp (0.645 : ℝ) ≤ 1.9063 := by
    have := Real.exp_bound' (x := 0.645) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    refine this.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have h3 : exp ((7.3 : ℝ) ^ 2 / 2) ≤ 2.7182818286 ^ 26 * 1.9063 := by
    rw [show (7.3 : ℝ) ^ 2 / 2 = (26 : ℕ) + 0.645 by norm_num, exp_add]
    gcongr
  have h4 : rarity 7.3 ≤ 2637500 ^ 2 := by
    refine le_trans (b := (7.3 + 1 / 7.3) * 2.50663 * (2.7182818286 ^ 26 * 1.9063)) ?_ (by norm_num)
    unfold rarity; gcongr
  have h5 : √(((256 : ℕ) : ℝ) * (1 / 2 ^ 64)) = 1 / 2 ^ 28 := by
    rw [show ((256 : ℕ) : ℝ) * (1 / 2 ^ 64) = (1 / 2 ^ 28) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h6 := sqrt_le_iff.2 ⟨(by norm_num : (0 : ℝ) ≤ 2637500), h4⟩
  rw [gain, h5]
  linarith

theorem attempts_many {M : MModel T 11 256 256 D} (h : ∀ k, Mldsa65 (M.one k)) (hk : M.KeyFree (1 / 2 ^ 64))
    {s κ : ℝ} {N : ℕ} (hs2 : s ^ 2 ≤ 0.96465 * T) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (hκ : κ ≤ level 7.3 * s * 0.020277)
    (hN : 0 < N) (hc : N ≤ ((∑ i ∈ Finset.range 8, κ ^ i / i.factorial) * (1 - 0.009826) ^ 2) ^ T) :
    M.passHonest / 256 ≤ 1 / (N : ℝ≥0∞) := by
  have hx := gain_many
  have hL := level_pos (K := 7.3) (by norm_num)
  have hs' : s ≤ √(discount (256 : ℕ) 49 weight65 * T) :=
    le_sqrt_of_sq_le (hs2.trans (by gcongr; exact Reject.Gauss.discount65))
  have main := lowerBound_holds T 11 256 256 D M 49 (1 / 2 ^ 64) 0.020277 7.3 κ weight65
    (fun k => ⟨(h k).1, (h k).2.1, Reject.Gauss.challengesOk65 (h k), Reject.Gauss.wide65 (h k)⟩) (by norm_num)
    Reject.Gauss.weights65 (by norm_num) hk (by norm_num) (by linarith) hκ0 hκ2 (hκ.trans (by gcongr))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm]
  refine main.trans (mul_le_mul (by norm_num) ?_ zero_le zero_le)
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hN']
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 0 < 1 - gain ((256 : ℕ) * (1 / 2 ^ 64)) 7.3 := by linarith
  rw [exp_neg, ← one_div, div_div, div_pow, one_pow]
  refine one_div_le_one_div_of_le hN' (hc.trans (pow_le_pow_left₀ (by positivity) ?_ T))
  gcongr
  exact Real.sum_le_exp_of_nonneg hκ0 8

theorem attemptsMldsa65_holds : AttemptsMldsa65 := by
  refine fun D => ⟨fun M h hk => ?_, fun M h hk => ?_, fun M h hk => ?_⟩
  · refine (attempts_many h hk (s := 2.9464) (κ := 0.4439) (N := 45) (by norm_num) (by norm_num)
      (by norm_num) (by unfold level; norm_num) (by norm_num) ?_).trans (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  · refine (attempts_many h hk (s := 3.5412) (κ := 0.5336) (N := 790) (by norm_num) (by norm_num)
      (by norm_num) (by unfold level; norm_num) (by norm_num) ?_).trans (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  · refine (attempts_many h hk (s := 4.0495) (κ := 0.6102) (N := 22000) (by norm_num) (by norm_num)
      (by norm_num) (by unfold level; norm_num) (by norm_num) ?_).trans (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

end LowerBounds.Reject.Many.Gauss
