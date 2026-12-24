import Moulin.Live.Proof.Source
import Common.Tools.GaussTail
import Common.Tools.Subgaussian
/-! # The tail of a coefficient of the response -/
noncomputable section
namespace Moulin.Live
open Common Finset Real
open scoped ENNReal

theorem sourceBound_nonneg (l : ℝ) : 0 ≤ sourceBound l := by unfold sourceBound; positivity
theorem sourceBound_neg (l : ℝ) : sourceBound (-l) = sourceBound l := sourceBound_sq (by ring)
/-- The mean over a uniform block of `exp(l x)` for one coordinate. -/
theorem mean_block (c : Fin 11264) (l : ℝ) :
    mean (unif Block) (fun β => .ofReal (exp (l * β.mixed c))) ≤ .ofReal (sourceBound l ^ 11264) := by
  have h := mixedMgf_le c l
  unfold mixedMgf at h
  have hc : (0 : ℝ) < Fintype.card Block := by exact_mod_cast Fintype.card_pos
  unfold mean
  simp only [PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun β _ => ?_
  rw [mul_comm, ENNReal.ofReal_natCast]
/-- The signed form of one coefficient. -/
theorem mean_signed (s : ℝ) (hs : 0 < s) (c : Fin 11264) (k : Fin (5 * 256)) (a b μ : ℝ) :
    mean (drawn s) (fun z => .ofReal (exp (μ * (a * z.1.mixed c + b * z.2 k)))) ≤
      .ofReal (sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2)) := by
  unfold drawn
  simp only [mean_bind', mean_pure']
  have e : ∀ (β : Block) (d : Vec 5 ℤ), ENNReal.ofReal (exp (μ * (a * β.mixed c + b * d k))) =
      .ofReal (exp ((μ * a) * β.mixed c)) * .ofReal (exp ((μ * b) * d k)) := fun β d => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
  simp only [e, mean_mul]
  calc mean (unif Block) (fun β => .ofReal (exp ((μ * a) * β.mixed c)) *
        mean (each (5 * 256) fun _ => gauss s) fun d => .ofReal (exp ((μ * b) * d k)))
      ≤ mean (unif Block) (fun β => .ofReal (exp ((μ * a) * β.mixed c)) * .ofReal (exp (s ^ 2 * (μ * b) ^ 2 / 2))) := by
        refine mean_mono _ fun β _ => ?_
        gcongr
        rw [Gauss.mean_each_coord (fun _ => gauss s) k (fun z => .ofReal (exp ((μ * b) * z)))]
        exact Subgaussian.proxy_gauss hs (μ * b)
    _ = mean (unif Block) (fun β => .ofReal (exp ((μ * a) * β.mixed c))) * .ofReal (exp (s ^ 2 * (μ * b) ^ 2 / 2)) := by
        rw [mean_mul_const]
    _ ≤ .ofReal (sourceBound (μ * a) ^ 11264) * .ofReal (exp (s ^ 2 * (μ * b) ^ 2 / 2)) := by gcongr; exact mean_block c _
    _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg (sourceBound_nonneg _) _)]
theorem longTail : LongTail := fun g s slack T μ j hg hs hμ => by
  set a : ℝ := (1 + 1 / P) / (2 * g)
  set b : ℝ := 1 / P
  have hP : (0 : ℝ) < P := by unfold P; positivity
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  set K : ℝ := Real.log (sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2))
  have hK0 : 0 < sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2) := by
    have : 0 < sourceBound (μ * a) := by
      unfold sourceBound
      refine div_pos (lt_of_lt_of_le (by simp; positivity : (0 : ℝ) < (Nat.choose 7 0 : ℝ) * exp ((μ * a) ^ 2 * spreadAt 0 / 2))
        (single_le_sum (f := fun n => (Nat.choose 7 n : ℝ) * exp ((μ * a) ^ 2 * spreadAt n / 2)) (fun n _ => by positivity)
          (mem_range.2 (by norm_num : 0 < 8)))) (by norm_num)
    positivity
  have one (c : Fin 11264) (k : Fin (5 * 256)) (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
      mean (drawn s) (fun z => ind (T - slack ≤ σ * a * z.1.mixed c + τ * b * z.2 k)) ≤ .ofReal (exp (K - μ * (T - slack))) := by
    refine Gauss.chernoff _ (fun z : Block × Vec 5 ℤ => σ * a * z.1.mixed c + τ * b * z.2 k) hμ ?_
    refine (mean_signed s hs c k (σ * a) (τ * b) μ).trans_eq ?_
    rw [Real.exp_log hK0]
    congr 3
    · exact sourceBound_sq (by rw [mul_pow, mul_pow, mul_pow, hσ, one_mul])
    · rw [mul_pow, mul_pow, hτ, one_mul]; ring
  have four (k : Fin (5 * 256)) :
      mean (drawn s) (fun z => ind (T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k))) ≤ 4 * .ofReal (exp (K - μ * (T - slack))) := by
    set c : Fin 11264 := ⟨2816 * j + k, by omega⟩
    have hx : ∀ z : Block × Vec 5 ℤ, (z.1.nonce j).1 k = z.1.mixed c := fun z => rfl
    have cover : ∀ z : Block × Vec 5 ℤ, ind (T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k)) ≤
        ind (T - slack ≤ 1 * a * z.1.mixed c + 1 * b * z.2 k) + ind (T - slack ≤ 1 * a * z.1.mixed c + (-1) * b * z.2 k) +
        ind (T - slack ≤ (-1) * a * z.1.mixed c + 1 * b * z.2 k) + ind (T - slack ≤ (-1) * a * z.1.mixed c + (-1) * b * z.2 k) := by
      intro z
      by_cases h : T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k)
      · rw [ind_pos h]
        rw [hx] at h
        unfold reach at h
        have e1 : |(z.1.mixed c : ℝ)| * (1 + 1 / P) / (2 * g) = a * |(z.1.mixed c : ℝ)| := by simp only [a]; ring
        have e2 : |((z.2 k : ℤ) : ℝ)| / P = b * |((z.2 k : ℤ) : ℝ)| := by simp only [b]; ring
        rw [e1, e2] at h
        rcases abs_cases (z.1.mixed c : ℝ) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases ((z.2 k : ℤ) : ℝ) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
          rw [h1, h2] at h
        · have : T - slack ≤ 1 * a * z.1.mixed c + 1 * b * z.2 k := by linarith
          calc (1 : ℝ≥0∞) = ind (T - slack ≤ 1 * a * z.1.mixed c + 1 * b * z.2 k) := (ind_pos this).symm
            _ ≤ _ := by simp only [add_assoc]; exact le_self_add
        · have : T - slack ≤ 1 * a * z.1.mixed c + (-1) * b * z.2 k := by linarith
          calc (1 : ℝ≥0∞) = ind (T - slack ≤ 1 * a * z.1.mixed c + (-1) * b * z.2 k) := (ind_pos this).symm
            _ ≤ _ := le_trans le_add_self (le_trans le_self_add le_self_add)
        · have : T - slack ≤ (-1) * a * z.1.mixed c + 1 * b * z.2 k := by linarith
          calc (1 : ℝ≥0∞) = ind (T - slack ≤ (-1) * a * z.1.mixed c + 1 * b * z.2 k) := (ind_pos this).symm
            _ ≤ _ := le_trans le_add_self le_self_add
        · have : T - slack ≤ (-1) * a * z.1.mixed c + (-1) * b * z.2 k := by linarith
          calc (1 : ℝ≥0∞) = ind (T - slack ≤ (-1) * a * z.1.mixed c + (-1) * b * z.2 k) := (ind_pos this).symm
            _ ≤ _ := le_add_self
      · rw [ind_neg h]; exact bot_le
    calc _ ≤ mean (drawn s) (fun z => ind (T - slack ≤ 1 * a * z.1.mixed c + 1 * b * z.2 k) +
          ind (T - slack ≤ 1 * a * z.1.mixed c + (-1) * b * z.2 k) + ind (T - slack ≤ (-1) * a * z.1.mixed c + 1 * b * z.2 k) +
          ind (T - slack ≤ (-1) * a * z.1.mixed c + (-1) * b * z.2 k)) := mean_mono _ fun z _ => cover z
      _ ≤ _ := by
        rw [mean_add, mean_add, mean_add]
        have := one c k 1 1 (by norm_num) (by norm_num); have := one c k 1 (-1) (by norm_num) (by norm_num)
        have := one c k (-1) 1 (by norm_num) (by norm_num); have := one c k (-1) (-1) (by norm_num) (by norm_num)
        calc _ ≤ ENNReal.ofReal (exp (K - μ * (T - slack))) + .ofReal (exp (K - μ * (T - slack))) +
              .ofReal (exp (K - μ * (T - slack))) + .ofReal (exp (K - μ * (T - slack))) := by gcongr
          _ = _ := by ring
  unfold longChance
  calc _ ≤ mean (drawn s) (fun z => ∑ k : Fin (5 * 256), ind (T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k))) :=
        mean_mono _ fun z _ => by
          have := ind_exists_mem_le univ fun k : Fin (5 * 256) => T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k)
          simpa using this
    _ = ∑ k : Fin (5 * 256), mean (drawn s) (fun z => ind (T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k))) := mean_sum _ _ _
    _ ≤ ∑ _k : Fin (5 * 256), 4 * ENNReal.ofReal (exp (K - μ * (T - slack))) := sum_le_sum fun k _ => four k
    _ = .ofReal (tailBound g s slack T μ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold tailBound
        rw [exp_sub, Real.exp_log hK0]
        rw [show ((5 * 256 : ℕ) : ℝ≥0∞) * (4 * ENNReal.ofReal (sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2) /
          exp (μ * (T - slack)))) = ENNReal.ofReal (5120 * (sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2) /
          exp (μ * (T - slack)))) by
            rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]; norm_num]
        congr 1
        simp only [a, b, exp_neg]
        field_simp
/-- The signed form of one coefficient. -/
theorem mean_signedWith (D : PMF (Vec 5 ℤ)) (s : ℝ) (hD : Proxied D s) (c : Fin 11264) (k : Fin (5 * 256)) (a b μ : ℝ) :
    mean (drawnWith D) (fun z => .ofReal (exp (μ * (a * z.1.mixed c + b * z.2 k)))) ≤
      .ofReal (sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2)) := by
  unfold drawnWith
  simp only [mean_bind', mean_pure']
  have e : ∀ (β : Block) (d : Vec 5 ℤ), ENNReal.ofReal (exp (μ * (a * β.mixed c + b * d k))) =
      .ofReal (exp ((μ * a) * β.mixed c)) * .ofReal (exp ((μ * b) * d k)) := fun β d => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
  simp only [e, mean_mul]
  calc mean (unif Block) (fun β => .ofReal (exp ((μ * a) * β.mixed c)) *
        mean D fun d => .ofReal (exp ((μ * b) * d k)))
      ≤ mean (unif Block) (fun β => .ofReal (exp ((μ * a) * β.mixed c)) * .ofReal (exp (s ^ 2 * (μ * b) ^ 2 / 2))) := by
        refine mean_mono _ fun β _ => ?_
        gcongr
        exact hD k (μ * b)
    _ = mean (unif Block) (fun β => .ofReal (exp ((μ * a) * β.mixed c))) * .ofReal (exp (s ^ 2 * (μ * b) ^ 2 / 2)) := by
        rw [mean_mul_const]
    _ ≤ .ofReal (sourceBound (μ * a) ^ 11264) * .ofReal (exp (s ^ 2 * (μ * b) ^ 2 / 2)) := by gcongr; exact mean_block c _
    _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg (sourceBound_nonneg _) _)]
theorem longTailWith : LongTailWith := fun g D s slack T μ j hg hμ hD => by
  set a : ℝ := (1 + 1 / P) / (2 * g)
  set b : ℝ := 1 / P
  have hP : (0 : ℝ) < P := by unfold P; positivity
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  set K : ℝ := Real.log (sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2))
  have hK0 : 0 < sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2) := by
    have : 0 < sourceBound (μ * a) := by
      unfold sourceBound
      refine div_pos (lt_of_lt_of_le (by simp; positivity : (0 : ℝ) < (Nat.choose 7 0 : ℝ) * exp ((μ * a) ^ 2 * spreadAt 0 / 2))
        (single_le_sum (f := fun n => (Nat.choose 7 n : ℝ) * exp ((μ * a) ^ 2 * spreadAt n / 2)) (fun n _ => by positivity)
          (mem_range.2 (by norm_num : 0 < 8)))) (by norm_num)
    positivity
  have one (c : Fin 11264) (k : Fin (5 * 256)) (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
      mean (drawnWith D) (fun z => ind (T - slack ≤ σ * a * z.1.mixed c + τ * b * z.2 k)) ≤ .ofReal (exp (K - μ * (T - slack))) := by
    refine Gauss.chernoff _ (fun z : Block × Vec 5 ℤ => σ * a * z.1.mixed c + τ * b * z.2 k) hμ ?_
    refine (mean_signedWith D s hD c k (σ * a) (τ * b) μ).trans_eq ?_
    rw [Real.exp_log hK0]
    congr 3
    · exact sourceBound_sq (by rw [mul_pow, mul_pow, mul_pow, hσ, one_mul])
    · rw [mul_pow, mul_pow, hτ, one_mul]; ring
  have four (k : Fin (5 * 256)) :
      mean (drawnWith D) (fun z => ind (T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k))) ≤ 4 * .ofReal (exp (K - μ * (T - slack))) := by
    set c : Fin 11264 := ⟨2816 * j + k, by omega⟩
    have hx : ∀ z : Block × Vec 5 ℤ, (z.1.nonce j).1 k = z.1.mixed c := fun z => rfl
    have cover : ∀ z : Block × Vec 5 ℤ, ind (T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k)) ≤
        ind (T - slack ≤ 1 * a * z.1.mixed c + 1 * b * z.2 k) + ind (T - slack ≤ 1 * a * z.1.mixed c + (-1) * b * z.2 k) +
        ind (T - slack ≤ (-1) * a * z.1.mixed c + 1 * b * z.2 k) + ind (T - slack ≤ (-1) * a * z.1.mixed c + (-1) * b * z.2 k) := by
      intro z
      by_cases h : T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k)
      · rw [ind_pos h]
        rw [hx] at h
        unfold reach at h
        have e1 : |(z.1.mixed c : ℝ)| * (1 + 1 / P) / (2 * g) = a * |(z.1.mixed c : ℝ)| := by simp only [a]; ring
        have e2 : |((z.2 k : ℤ) : ℝ)| / P = b * |((z.2 k : ℤ) : ℝ)| := by simp only [b]; ring
        rw [e1, e2] at h
        rcases abs_cases (z.1.mixed c : ℝ) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases ((z.2 k : ℤ) : ℝ) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
          rw [h1, h2] at h
        · have : T - slack ≤ 1 * a * z.1.mixed c + 1 * b * z.2 k := by linarith
          calc (1 : ℝ≥0∞) = ind (T - slack ≤ 1 * a * z.1.mixed c + 1 * b * z.2 k) := (ind_pos this).symm
            _ ≤ _ := by simp only [add_assoc]; exact le_self_add
        · have : T - slack ≤ 1 * a * z.1.mixed c + (-1) * b * z.2 k := by linarith
          calc (1 : ℝ≥0∞) = ind (T - slack ≤ 1 * a * z.1.mixed c + (-1) * b * z.2 k) := (ind_pos this).symm
            _ ≤ _ := le_trans le_add_self (le_trans le_self_add le_self_add)
        · have : T - slack ≤ (-1) * a * z.1.mixed c + 1 * b * z.2 k := by linarith
          calc (1 : ℝ≥0∞) = ind (T - slack ≤ (-1) * a * z.1.mixed c + 1 * b * z.2 k) := (ind_pos this).symm
            _ ≤ _ := le_trans le_add_self le_self_add
        · have : T - slack ≤ (-1) * a * z.1.mixed c + (-1) * b * z.2 k := by linarith
          calc (1 : ℝ≥0∞) = ind (T - slack ≤ (-1) * a * z.1.mixed c + (-1) * b * z.2 k) := (ind_pos this).symm
            _ ≤ _ := le_add_self
      · rw [ind_neg h]; exact bot_le
    calc _ ≤ mean (drawnWith D) (fun z => ind (T - slack ≤ 1 * a * z.1.mixed c + 1 * b * z.2 k) +
          ind (T - slack ≤ 1 * a * z.1.mixed c + (-1) * b * z.2 k) + ind (T - slack ≤ (-1) * a * z.1.mixed c + 1 * b * z.2 k) +
          ind (T - slack ≤ (-1) * a * z.1.mixed c + (-1) * b * z.2 k)) := mean_mono _ fun z _ => cover z
      _ ≤ _ := by
        rw [mean_add, mean_add, mean_add]
        have := one c k 1 1 (by norm_num) (by norm_num); have := one c k 1 (-1) (by norm_num) (by norm_num)
        have := one c k (-1) 1 (by norm_num) (by norm_num); have := one c k (-1) (-1) (by norm_num) (by norm_num)
        calc _ ≤ ENNReal.ofReal (exp (K - μ * (T - slack))) + .ofReal (exp (K - μ * (T - slack))) +
              .ofReal (exp (K - μ * (T - slack))) + .ofReal (exp (K - μ * (T - slack))) := by gcongr
          _ = _ := by ring
  unfold longChanceWith
  calc _ ≤ mean (drawnWith D) (fun z => ∑ k : Fin (5 * 256), ind (T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k))) :=
        mean_mono _ fun z _ => by
          have := ind_exists_mem_le univ fun k : Fin (5 * 256) => T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k)
          simpa using this
    _ = ∑ k : Fin (5 * 256), mean (drawnWith D) (fun z => ind (T ≤ reach g slack ((z.1.nonce j).1 k) (z.2 k))) := mean_sum _ _ _
    _ ≤ ∑ _k : Fin (5 * 256), 4 * ENNReal.ofReal (exp (K - μ * (T - slack))) := sum_le_sum fun k _ => four k
    _ = .ofReal (tailBound g s slack T μ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold tailBound
        rw [exp_sub, Real.exp_log hK0]
        rw [show ((5 * 256 : ℕ) : ℝ≥0∞) * (4 * ENNReal.ofReal (sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2) /
          exp (μ * (T - slack)))) = ENNReal.ofReal (5120 * (sourceBound (μ * a) ^ 11264 * exp (s ^ 2 * (μ * b) ^ 2 / 2) /
          exp (μ * (T - slack)))) by
            rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]; norm_num]
        congr 1
        simp only [a, b, exp_neg]
        field_simp
/-- The box's dither has the proxy `s²` in each coefficient. -/
theorem proxied_gauss {s : ℝ} (hs : 0 < s) : Proxied (each (5 * 256) fun _ => gauss s) s := fun k l => by
  rw [Gauss.mean_each_coord (fun _ => gauss s) k (fun z => .ofReal (exp (l * z)))]
  exact Subgaussian.proxy_gauss hs l
theorem drawn_eq (s : ℝ) : drawn s = drawnWith (each (5 * 256) fun _ => gauss s) := rfl
end Moulin.Live
