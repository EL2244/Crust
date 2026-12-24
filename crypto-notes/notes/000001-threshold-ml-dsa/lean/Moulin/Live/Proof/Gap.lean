import Moulin.Live.Gap
import Moulin.Live.Proof.Tail
import Moulin.Proof.Live.FilterShare
import Common.Tools.ChallengeLaw
import Common.Tools.Ring
import Common.Tools.Norm
/-! # The gap's tail, the pick and the join: proofs -/
noncomputable section
set_option linter.constructorNameAsVariable false
namespace Moulin.Live
open Common Finset Real Common.Challenge
open scoped ENNReal
attribute [local irreducible] Common.Challenge.ball Common.Ball Common.sampleInBall

theorem mean_chal (u : Vec 6 ℤ) {M : ℝ} (hu : ∀ k, |(u k : ℝ)| ≤ M) (k : Fin (6 * 256)) (l : ℝ) :
    mean (unif Chal49) (fun c => .ofReal (exp (l * (scale c.1 u k : ℤ)))) ≤ .ofReal (exp (49 * M ^ 2 * l ^ 2 / 2)) := by
  have h := challenge_proxy (fun m => (convCoef u k m : ℝ)) (convCoef_le u hu k) l
  refine le_trans (le_of_eq ?_) h
  congr 1; funext c; congr 3; rw [scale_eq_sum]; push_cast; rfl

/-- The generating function of one signed coefficient of the gap. -/
theorem mean_gap {D : PMF (Vec 6 ℤ)} {S : ℝ} (hD : ProxiedSecond D S) (c : Fin 11264) (k : Fin (6 * 256)) (u : Vec 6 ℤ) {M : ℝ}
    (hu : ∀ k, |(u k : ℝ)| ≤ M) (a b l : ℝ) :
    mean (gapDrawn D (unif Chal49)) (fun z => .ofReal (exp (l * (a * z.1.mixed c + b * z.2.1 k + (scale z.2.2.1 u k : ℤ))))) ≤
      .ofReal (sourceBound (l * a) ^ 11264 * exp (S ^ 2 * (l * b) ^ 2 / 2) * exp (49 * M ^ 2 * l ^ 2 / 2)) := by
  unfold gapDrawn
  simp only [mean_bind', mean_pure']
  have e : ∀ (β : Block) (d : Vec 6 ℤ) (ch : Chal49), ENNReal.ofReal (exp (l * (a * β.mixed c + b * d k + (scale ch.1 u k : ℤ)))) =
      .ofReal (exp ((l * a) * β.mixed c)) * (.ofReal (exp ((l * b) * d k)) * .ofReal (exp (l * (scale ch.1 u k : ℤ)))) :=
    fun β d ch => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]; congr 2; ring
  simp only [e, mean_mul, mean_mul_const]
  calc _ ≤ ENNReal.ofReal (sourceBound (l * a) ^ 11264) *
        (.ofReal (exp (S ^ 2 * (l * b) ^ 2 / 2)) * .ofReal (exp (49 * M ^ 2 * l ^ 2 / 2))) :=
        mul_le_mul' (mean_block c _) (mul_le_mul' (hD k _) (mean_chal u hu k l))
    _ = _ := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (pow_nonneg (sourceBound_nonneg _) _)]
        exact congrArg ENNReal.ofReal (mul_assoc _ _ _).symm

theorem sourceBound_pos (l : ℝ) : 0 < sourceBound l := by
  unfold sourceBound
  refine div_pos (lt_of_lt_of_le (by simp; positivity : (0 : ℝ) < (Nat.choose 7 0 : ℝ) * exp (l ^ 2 * spreadAt 0 / 2))
    (single_le_sum (f := fun n => (Nat.choose 7 n : ℝ) * exp (l ^ 2 * spreadAt n / 2)) (fun n _ => by positivity)
      (mem_range.2 (by norm_num : 0 < 8)))) (by norm_num)
theorem sourceBound_mono {l l' : ℝ} (h : l ^ 2 ≤ l' ^ 2) : sourceBound l ≤ sourceBound l' := by
  unfold sourceBound
  refine div_le_div_of_nonneg_right (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _)) (by norm_num)
  have : 0 ≤ spreadAt n := sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h this) (by norm_num)
theorem abs_eq_sign (r : ℝ) : ∃ b, |r| = sign b * r := by
  rcases abs_cases r with h | h
  · exact ⟨true, by simp [sign, h.1]⟩
  · exact ⟨false, by simp [sign, h.1]⟩

theorem ind_exists_le_sum {ι : Type} [Fintype ι] (E : ι → Prop) : ind (∃ i, E i) ≤ ∑ i, ind (E i) :=
  (ind_mono fun ⟨i, hi⟩ => ⟨i, mem_univ i, hi⟩).trans (ind_exists_mem_le univ E)
theorem signed_le {σ ρ τ x d L g p T slack : ℝ} (hg : 0 < g) (hp : 0 < p) (s : σ ^ 2 = 1)
    (h : T ≤ σ * (x / (2 * g) + L) + ρ * x / (2 * g * p) + τ * d / p + slack) :
    T - slack ≤ σ * ((1 + σ * ρ / p) / (2 * g) * x + σ * τ / p * d + L) := by
  have : σ * ((1 + σ * ρ / p) / (2 * g) * x + σ * τ / p * d + L) =
      σ * (x / (2 * g) + L) + σ ^ 2 * (ρ * x / (2 * g * p) + τ * d / p) := by field_simp; ring
  rw [this, s]; linarith

theorem gapTail : GapTail := fun g D S slack T μ M u j hg hμ hD hu => by
  have hP : (0 : ℝ) < P := by unfold P; positivity
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨B, hBe⟩ : ∃ B, B = sourceBound (μ * ((1 + 1 / P) / (2 * g))) ^ 11264 * exp (S ^ 2 * (μ / P) ^ 2 / 2) *
    exp (49 * M ^ 2 * μ ^ 2 / 2) := ⟨_, rfl⟩
  have hB : 0 < B := by have := sourceBound_pos (μ * ((1 + 1 / P) / (2 * g))); rw [hBe]; positivity
  let f (k : Fin (6 * 256)) (e : Bool × Bool × Bool) (z : Block × Vec 6 ℤ × Chal49) : ℝ :=
    sign e.1 * ((1 + sign e.1 * sign e.2.1 / P) / (2 * g) * z.1.mixed ⟨2816 * j + 1280 + k, by omega⟩ +
      sign e.1 * sign e.2.2 / P * z.2.1 k + (scale z.2.2.1 u k : ℤ))
  have one (k e) : mean (gapDrawn D (unif Chal49)) (fun z => ind (T - slack ≤ f k e z)) ≤
      .ofReal (exp (Real.log B - μ * (T - slack))) := by
    refine Gauss.chernoff _ (f k e) hμ ?_
    have h := mean_gap hD ⟨2816 * j + 1280 + k, by omega⟩ k u hu ((1 + sign e.1 * sign e.2.1 / P) / (2 * g))
      (sign e.1 * sign e.2.2 / P) (μ * sign e.1)
    simp only [mul_assoc μ] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have s1 := sign_sq e.1; have s2 := sign_sq e.2.1; have s3 := sign_sq e.2.2
    have e1 : (μ * (sign e.1 * ((1 + sign e.1 * sign e.2.1 / P) / (2 * g)))) ^ 2 ≤ (μ * ((1 + 1 / P) / (2 * g))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow μ, s1, one_mul, div_pow, div_pow]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
      have hi : 0 < 1 / (P : ℝ) := by positivity
      obtain ⟨b1, b2, b3⟩ := e
      cases b1 <;> cases b2 <;> simp only [sign] <;> norm_num <;> rw [← one_div] <;> nlinarith
    have e2 : (μ * (sign e.1 * (sign e.1 * sign e.2.2 / P))) ^ 2 = (μ / P) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, mul_pow, s1, s3, div_pow]; ring
    have e3 : (μ * (sign e.1 : ℝ)) ^ 2 = μ ^ 2 := by rw [mul_pow, s1, mul_one]
    rw [Real.exp_log hB, hBe, e2, e3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sourceBound_nonneg _) (sourceBound_mono e1) _) (exp_pos _).le) (exp_pos _).le
  have cover (z : Block × Vec 6 ℤ × Chal49) (h : Wide g slack T u j z.1 z.2.1 z.2.2.1) :
      ∃ y : Fin (6 * 256) × Bool × Bool × Bool, T - slack ≤ f y.1 y.2 z := by
    obtain ⟨k, hk⟩ := h
    unfold gapReach at hk
    obtain ⟨σ, h1⟩ := abs_eq_sign (((z.1.nonce j).2 k : ℝ) / (2 * g) + (scale z.2.2.1 u k : ℤ))
    obtain ⟨ρ, h2⟩ := abs_eq_sign ((z.1.nonce j).2 k : ℝ)
    obtain ⟨τ, h3⟩ := abs_eq_sign (z.2.1 k : ℝ)
    rw [h1, h2, h3] at hk
    refine ⟨(k, σ, ρ, τ), ?_⟩
    have hx : (z.1.nonce j).2 k = z.1.mixed ⟨2816 * j + 1280 + k, by omega⟩ := rfl
    have s1 := sign_sq σ
    rw [hx] at hk
    exact signed_le hg' hP s1 hk
  unfold gapChance
  calc _ ≤ mean (gapDrawn D (unif Chal49)) (fun z => ∑ y : Fin (6 * 256) × Bool × Bool × Bool, ind (T - slack ≤ f y.1 y.2 z)) :=
        mean_mono _ fun z _ => (ind_mono (cover z)).trans
          (ind_exists_le_sum fun y : Fin (6 * 256) × Bool × Bool × Bool => T - slack ≤ f y.1 y.2 z)
    _ = ∑ y : Fin (6 * 256) × Bool × Bool × Bool, mean (gapDrawn D (unif Chal49)) (fun z => ind (T - slack ≤ f y.1 y.2 z)) :=
        mean_sum _ _ _
    _ ≤ ∑ _y : Fin (6 * 256) × Bool × Bool × Bool, ENNReal.ofReal (exp (Real.log B - μ * (T - slack))) :=
        sum_le_sum fun y _ => one y.1 y.2
    _ = .ofReal (gapBound g S slack T μ M) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        have hc : Fintype.card (Fin (6 * 256) × Bool × Bool × Bool) = 12288 := by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        unfold gapBound
        rw [← hBe, sub_eq_add_neg, exp_add, Real.exp_log hB]
        exact congrArg ENNReal.ofReal (by push_cast; ring)

/-! ## From SampleInBall to a uniform challenge -/
theorem mean_uniform_finset {α : Type} {s t : Finset α} (e : s = t) (h : s.Nonempty) [Nonempty t] (φ : α → ℝ≥0∞) :
    mean (PMF.uniformOfFinset s h) φ = mean (unif t) fun c => φ c.1 := by
  subst e
  rw [mean_unif, Fintype.card_coe, sum_coe_sort s φ]
  unfold mean
  rw [tsum_eq_sum (s := s) fun c hc => by rw [PMF.uniformOfFinset_apply_of_notMem _ hc, zero_mul], div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun c hc => by rw [PMF.uniformOfFinset_apply_of_mem _ hc, mul_comm]
theorem mean_sampled_le {φ : Poly → ℝ≥0∞} (h : ∀ c, φ c ≤ 1) :
    mean (unif Out) (fun o => φ (Common.sampleInBall o)) ≤ mean (unif Chal49) (fun c => φ c.1) + 1 / 2 ^ 400 := by
  have e : mean (unif Out) (fun o => φ (Common.sampleInBall o)) = mean ballLaw φ := by rw [ballLaw, mean_map']
  rw [e, ← mean_uniform_finset ball_eq Ball_nonempty φ]
  exact (mean_le_add_excess _ _ h).trans (add_le_add le_rfl ((excess_comm _ _).trans_le excess_ballLaw))

theorem gapPicked : GapPicked := fun g D slack T u j => by
  unfold gapChancePicked gapChance gapDrawn
  simp only [mean_bind', mean_pure']
  have inner (β : Block) (d : Vec 6 ℤ) : mean answers (fun o => ind (∃ i, Wide g slack T u j β d (Common.sampleInBall (o i)))) ≤
      16 * (mean (unif Chal49) (fun c => ind (Wide g slack T u j β d c.1)) + 1 / 2 ^ 400) := by
    calc _ ≤ mean answers (fun o => ∑ i, ind (Wide g slack T u j β d (Common.sampleInBall (o i)))) :=
          mean_mono _ fun o _ => ind_exists_le_sum _
      _ = ∑ i, mean answers (fun o => ind (Wide g slack T u j β d (Common.sampleInBall (o i)))) := mean_sum _ _ _
      _ ≤ ∑ _i : Fin 16, (mean (unif Chal49) (fun c => ind (Wide g slack T u j β d c.1)) + 1 / 2 ^ 400) :=
          sum_le_sum fun i _ => by
            rw [answers, Gauss.mean_each_coord (fun _ => unif Out) i fun o => ind (Wide g slack T u j β d (Common.sampleInBall o))]
            exact mean_sampled_le (φ := fun c => ind (Wide g slack T u j β d c)) fun _ => ind_le_one _
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine (mean_mono _ fun β _ => mean_mono _ fun d _ => inner β d).trans_eq ?_
  simp only [mean_mul, mean_add, mean_const]

theorem mean_ind_coe {α : Type} (s : Finset α) [Nonempty s] (p : α → Prop) [DecidablePred p] {r : ℝ} (hr : 0 ≤ r)
    (h : (#{x ∈ s | p x} : ℝ) ≤ #s * r) : mean (unif s) (fun c => ind (p c.1)) ≤ .ofReal r := by
  have hs : s.Nonempty := let ⟨x⟩ := ‹Nonempty s›; ⟨x.1, x.2⟩
  have e : ∑ x ∈ s, ind (p x) = (#{x ∈ s | p x} : ℝ≥0∞) := by
    rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun x _ => by unfold ind; split_ifs <;> simp
  rw [mean_unif, Fintype.card_coe, sum_coe_sort s fun x => ind (p x), e,
    ENNReal.div_le_iff (by exact_mod_cast hs.card_pos.ne') (by simp), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hr]
  exact ENNReal.ofReal_le_ofReal (h.trans_eq (mul_comm _ _))
theorem fail_arith {F G N : ℝ} (hs : F + G = N) (m : N * (20301 / 319005) ≤ F) : G ≤ N * (298704 / 319005) := by linarith
open scoped Classical in
theorem fails_filter : mean (unif Chal49) (fun c => ind ¬ Filter c.1) ≤ .ofReal (298704 / 319005) :=
  mean_ind_coe (ball 49) (fun c => ¬ Moulin.Filter c) (by norm_num) (fail_arith (card_split (ball 49) Moulin.Filter) filter_share)
theorem noPick : NoPick := by
  have e (o : Fin 16 → Out) : ind (∀ i, ¬ Filter (Common.sampleInBall (o i))) = ∏ i, ind ¬ Filter (Common.sampleInBall (o i)) := by
    by_cases h : ∀ i, ¬ Filter (Common.sampleInBall (o i))
    · rw [ind_pos h, prod_eq_one fun i _ => ind_pos (h i)]
    · obtain ⟨i, hi⟩ := not_forall.1 h
      rw [ind_neg h, prod_eq_zero (mem_univ i) (ind_neg hi)]
  have one : mean (unif Out) (fun o => ind ¬ Filter (Common.sampleInBall o)) ≤ .ofReal (9364 / 10000) := by
    refine (mean_sampled_le (φ := fun c => ind ¬ Filter c) fun _ => ind_le_one _).trans ((add_le_add fails_filter le_rfl).trans ?_)
    have : (1 / 2 ^ 400 : ℝ≥0∞) ≤ .ofReal (1 / 2 ^ 20) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) _
    refine (add_le_add le_rfl this).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  unfold NoPick answers
  simp only [e]
  rw [Gauss.mean_each_prod (fun _ => unif Out) fun _ o => ind ¬ Filter (Common.sampleInBall o)]
  refine (prod_le_prod' fun _ _ => one).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem gapJoin : GapJoin := fun g T slack x y d s₂ t₀ c near hr => by
  rw [add_sub_assoc, ← scale_sub, ← modq_sub, ← modq_scale, ← modq_add]
  refine (size_centred_modq _).trans (Finset.sup_le fun k _ => ?_)
  have hk := hr k
  unfold gapReach at hk
  have hw : |((y + scale c (s₂ - t₀)) k : ℝ)| < T := by
    simp only [Pi.add_apply, Int.cast_add]
    have := abs_add_le ((y k : ℝ) - x k / (2 * g)) ((x k : ℝ) / (2 * g) + (scale c (s₂ - t₀) k : ℤ))
    rw [← add_assoc, sub_add_cancel] at this
    linarith [near k]
  have : (((y + scale c (s₂ - t₀)) k).natAbs : ℝ) < T := by rwa [Nat.cast_natAbs, Int.cast_abs]
  exact le_of_lt (by exact_mod_cast this)
end Moulin.Live
