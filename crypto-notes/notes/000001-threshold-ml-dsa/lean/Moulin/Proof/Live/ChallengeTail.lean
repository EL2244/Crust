import Common.Tools.ChallengeMomentBase
import Common.MLDSA
import Common.Tools.Subgaussian
import Common.Tools.GaussTail
import Common.Tools.Mean
/-! # A linear form in a uniform challenge is sub-Gaussian -/
noncomputable section
set_option linter.constructorNameAsVariable false
namespace Moulin.Live
open Finset Common Common.Challenge
open scoped ENNReal

theorem ball_mgf (w : ℕ) (a : Fin 256 → ℝ) {M : ℝ} (ha : ∀ k, |a k| ≤ M) (l : ℝ) :
    ∑ c ∈ ball w, Real.exp (l * ∑ k, (c k : ℝ) * a k) ≤ (ball w).card * Real.exp (w * (l * M) ^ 2 / 2) := by
  have e : ∀ c : Fin 256 → ℤ, l * ∑ k, (c k : ℝ) * a k = ∑ k, (c k : ℝ) * (l * a k) := fun c => by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [sum_ball_exp, card_ball]
  have hsum : ∑ k ∈ (univ : Finset (Fin 256)), Real.cosh (l * a k) ≤ #(univ : Finset (Fin 256)) * Real.exp ((l * M) ^ 2 / 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun k _ => (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
    have : (l * a k) ^ 2 ≤ (l * M) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_le.1 (ha k)]) (abs_le.1 (ha k)).2) (sq_nonneg _)
    linarith
  have h := esymm_le (fun k => Real.cosh (l * a k)) univ (fun k _ => (Real.cosh_pos _).le) w
    (Real.exp ((l * M) ^ 2 / 2)) (Real.exp_pos _).le hsum
  rw [card_univ, Fintype.card_fin] at h
  calc (2 : ℝ) ^ w * ∑ S ∈ powersetCard w univ, ∏ k ∈ S, Real.cosh (l * a k)
      ≤ 2 ^ w * ((Nat.choose 256 w : ℕ) * Real.exp ((l * M) ^ 2 / 2) ^ w) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((Nat.choose 256 w * 2 ^ w : ℕ) : ℝ) * Real.exp (w * (l * M) ^ 2 / 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- The share of challenges of weight w on which a linear form with coefficients at most M reaches T. -/
theorem ball_tail (w : ℕ) (hw : 0 < w) (a : Fin 256 → ℝ) {M : ℝ} (hM : 0 < M) (ha : ∀ k, |a k| ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    (#{c ∈ ball w | T ≤ ∑ k, (c k : ℝ) * a k} : ℝ) ≤ (ball w).card * Real.exp (-(T ^ 2 / (2 * w * M ^ 2))) := by
  set l := T / (w * M ^ 2)
  have hl : 0 ≤ l := by positivity
  have key : (#{c ∈ ball w | T ≤ ∑ k, (c k : ℝ) * a k} : ℝ) * Real.exp (l * T) ≤
      ∑ c ∈ ball w, Real.exp (l * ∑ k, (c k : ℝ) * a k) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun c hc => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 hc).2 hl)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have b := key.trans (ball_mgf w a ha l)
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have e : Real.exp (w * (l * M) ^ 2 / 2) = Real.exp (-(T ^ 2 / (2 * w * M ^ 2))) * Real.exp (l * T) := by
    rw [← Real.exp_add]; congr 1; simp only [l]; field_simp; ring
  rw [e, ← mul_assoc] at b
  exact le_of_mul_le_mul_right b (Real.exp_pos _)

/-! ## Variance proxies -/
section
variable {X Y : Type}
open Common.Subgaussian Real

/-- The law of a uniform challenge of weight 49. -/
abbrev Chal49 := {c : Fin 256 → ℤ // c ∈ ball 49}
instance : Nonempty Chal49 := (ball_nonempty (w := 49) (by norm_num)).to_subtype

theorem challenge_proxy (a : Fin 256 → ℝ) {M : ℝ} (ha : ∀ k, |a k| ≤ M) :
    Proxy1 (unif Chal49) (fun c => ∑ k, (c.1 k : ℝ) * a k) (49 * M ^ 2) := by
  intro l
  rw [mean_unif]
  have hc : (Fintype.card Chal49 : ℝ≥0∞) = ((ball 49).card : ℝ≥0∞) := by
    rw [Fintype.card_coe]
  have hpos : (0 : ℝ) < (ball 49).card := by exact_mod_cast card_pos.2 (ball_nonempty (by norm_num))
  rw [hc, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hpos]
  have := ball_mgf 49 a ha l
  rw [Finset.sum_coe_sort (ball 49) (fun c => exp (l * ∑ k, (c k : ℝ) * a k))]
  calc _ ≤ (ball 49).card * exp ((49 : ℕ) * (l * M) ^ 2 / 2) := this
    _ = _ := by rw [mul_comm]; congr 2; push_cast; ring

theorem proxy_add {p : PMF X} {q : PMF Y} {f : X → ℝ} {g : Y → ℝ} {V W : ℝ} (hf : Proxy1 p f V) (hg : Proxy1 q g W) :
    Proxy1 (p.bind fun x => q.map fun y => (x, y)) (fun z => f z.1 + g z.2) (V + W) := by
  intro l
  rw [mean_bind]
  calc mean p (fun x => mean (q.map fun y => (x, y)) fun z => .ofReal (exp (l * (f z.1 + g z.2))))
      = mean p (fun x => .ofReal (exp (l * f x)) * mean q fun y => .ofReal (exp (l * g y))) := by
        congr 1; funext x; rw [mean_map, ← mean_mul]; congr 1; funext y
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, mul_add]
    _ ≤ mean p (fun x => .ofReal (exp (l * f x)) * .ofReal (exp (W * l ^ 2 / 2))) :=
        mean_mono p fun x _ => by gcongr; exact hg l
    _ = mean p (fun x => .ofReal (exp (l * f x))) * .ofReal (exp (W * l ^ 2 / 2)) := by
        simp_rw [mul_comm _ (ENNReal.ofReal (exp (W * l ^ 2 / 2)))]; rw [mean_mul, mul_comm]
    _ ≤ .ofReal (exp (V * l ^ 2 / 2)) * .ofReal (exp (W * l ^ 2 / 2)) := by gcongr; exact hf l
    _ = _ := by rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring

theorem proxy_tail {p : PMF X} {f : X → ℝ} {V T : ℝ} (h : Proxy1 p f V) (hV : 0 < V) (hT : 0 ≤ T) :
    mean p (fun x => ind (T ≤ |f x|)) ≤ .ofReal (2 * exp (-T ^ 2 / (2 * V))) := by
  have one (e : ℝ) (he : e = 1 ∨ e = -1) : mean p (fun x => ind (T ≤ e * f x)) ≤ .ofReal (exp (-T ^ 2 / (2 * V))) := by
    refine (Common.Gauss.chernoff p (fun x => e * f x) (l := T / V) (K := V * (T / V) ^ 2 / 2) (by positivity) ?_).trans_eq ?_
    · have e2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
      refine (le_of_eq ?_).trans ((h (e * (T / V))).trans_eq ?_)
      · congr 1; funext x; congr 2; ring
      · congr 2; rw [mul_pow, e2, one_mul]
    · congr 2; field_simp; ring
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_) ((mean_ind_or_le _ _ _).trans (add_le_add (one 1 (.inl rfl)) (one (-1) (.inr rfl))))
  rcases le_abs.1 hx with h | h
  · exact .inl (by simpa using h)
  · exact .inr (by simpa using h)
end

/-! ## The product with a challenge as a linear form -/
section
open Real

/-- Coefficient m of the linear form that gives coefficient i of c v. -/
def convCoef {n : ℕ} (v : Vec n ℤ) (i : Fin (n * 256)) (m : Fin 256) : ℤ :=
  if i.modNat - m ≤ i.modNat then v (finProdFinEquiv (i.divNat, i.modNat - m)) else -v (finProdFinEquiv (i.divNat, i.modNat - m))

theorem scale_eq_sum {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n ℤ) (i : Fin (n * 256)) :
    scale c v i = ∑ m, c m * convCoef v i m := by
  unfold scale ringMul convCoef
  refine (Fintype.sum_equiv (Equiv.subLeft i.modNat) _ _ fun e => ?_).trans rfl
  simp only [Equiv.subLeft_apply, sub_sub_cancel, Int.cast_id]
  split_ifs <;> ring

theorem convCoef_le {n : ℕ} (v : Vec n ℤ) {M : ℝ} (hv : ∀ j, |(v j : ℝ)| ≤ M) (i : Fin (n * 256)) (m : Fin 256) :
    |(convCoef v i m : ℝ)| ≤ M := by
  unfold convCoef; split_ifs
  · exact hv _
  · rw [Int.cast_neg, abs_neg]; exact hv _

open Common.Subgaussian in
/-- **The gap.** Let each coordinate of Y have the variance proxy V under p, and let u have coefficients at most M. For an
independent uniform challenge of weight 49, some coefficient of Y + c u reaches T with chance at most
1536 · 2 exp(-T²/(2 (V + 49 M²))). -/
theorem gap_tail {X : Type} (p : PMF X) (Y : X → Fin (6 * 256) → ℝ) {V M T : ℝ} (hY : ∀ i, Proxy1 p (Y · i) V)
    (u : Vec 6 ℤ) (hu : ∀ j, |(u j : ℝ)| ≤ M) (hV : 0 < V + 49 * M ^ 2) (hT : 0 ≤ T) :
    mean (p.bind fun x => (unif Chal49).map fun c => (x, c)) (fun z => ind (∃ i, T ≤ |Y z.1 i + ((scale z.2.1 u i : ℤ) : ℝ)|)) ≤
      .ofReal (1536 * (2 * exp (-T ^ 2 / (2 * (V + 49 * M ^ 2))))) := by
  set law := p.bind fun x => (unif Chal49).map fun c => (x, c)
  have each (i : Fin (6 * 256)) : mean law (fun z => ind (T ≤ |Y z.1 i + ((scale z.2.1 u i : ℤ) : ℝ)|)) ≤
      .ofReal (2 * exp (-T ^ 2 / (2 * (V + 49 * M ^ 2)))) := by
    have h := proxy_add (hY i) (challenge_proxy (fun m => (convCoef u i m : ℝ)) (convCoef_le u hu i))
    refine le_trans (le_of_eq ?_) (proxy_tail h hV hT)
    congr 1; funext z; congr 3; rw [scale_eq_sum]; push_cast; rfl
  calc _ ≤ mean law (fun z => ∑ i : Fin (6 * 256), ind (T ≤ |Y z.1 i + ((scale z.2.1 u i : ℤ) : ℝ)|)) :=
        mean_mono law fun z _ => by
          by_cases h : ∃ i, T ≤ |Y z.1 i + ((scale z.2.1 u i : ℤ) : ℝ)|
          · obtain ⟨i, hi⟩ := h
            rw [ind_pos ⟨i, hi⟩]
            exact (le_of_eq (ind_pos hi).symm).trans (Finset.single_le_sum (f := fun i => ind (T ≤ |Y z.1 i + ((scale z.2.1 u i : ℤ) : ℝ)|)) (fun _ _ => zero_le) (Finset.mem_univ i))
          · rw [ind_neg h]; exact zero_le
    _ = ∑ i : Fin (6 * 256), mean law (fun z => ind (T ≤ |Y z.1 i + ((scale z.2.1 u i : ℤ) : ℝ)|)) := mean_sum _ _ _
    _ ≤ ∑ _i : Fin (6 * 256), ENNReal.ofReal (2 * exp (-T ^ 2 / (2 * (V + 49 * M ^ 2)))) := Finset.sum_le_sum fun i _ => each i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
end
end Moulin.Live
