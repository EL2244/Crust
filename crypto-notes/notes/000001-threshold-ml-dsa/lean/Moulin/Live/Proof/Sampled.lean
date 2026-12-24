import Moulin.Live.Proof.Tail
import Moulin.Proof.Games.Eng.All
import Moulin.Proof.Games.Eng.Draw
import Common.Tools.GaussVec
/-! # The parties' own sampler has a variance proxy

A draw from the table is symmetric and at most a factor F times the discrete Gaussian at each point. So its generating function is at
most 1 + F (exp u - 1), where exp u bounds the Gaussian's, and that is at most exp (F u). -/
noncomputable section
namespace Moulin.Live
open Common Finset Real Shared.Games.Engine
open scoped ENNReal

theorem draw_neg (s : ℝ) (K n : ℕ) (z : ℤ) : Sampler.draw s K (n + 1) (-z) = Sampler.draw s K (n + 1) z := by
  rw [draw_apply, draw_apply]
  congr 3
  obtain ⟨N, hN⟩ : ∃ N, 256 ^ (n + 1) = 2 * N := ⟨128 * 256 ^ n, by ring⟩
  let φ (x : ℕ) : ℕ := if x % 2 = 1 then x - 1 else x + 1
  have half (x : ℕ) : φ x / 2 = x / 2 := by simp only [φ]; split_ifs <;> omega
  have odd (x : ℕ) : φ x % 2 = 1 ↔ ¬ x % 2 = 1 := by simp only [φ]; split_ifs <;> omega
  have sg (x : ℕ) : signed s K (n + 1) (φ x) = -signed s K (n + 1) x := by
    unfold signed; rw [half]; by_cases h : x % 2 = 1
    · rw [if_neg (fun h' => (odd x).1 h' h), if_pos h, neg_neg]
    · rw [if_pos ((odd x).2 h), if_neg h]
  have lt (x : ℕ) (h : x < 256 ^ (n + 1)) : φ x < 256 ^ (n + 1) := by rw [hN] at h ⊢; simp only [φ]; split_ifs <;> omega
  have inv (x : ℕ) : φ (φ x) = x := by simp only [φ]; split_ifs <;> omega
  refine card_bij' (fun x _ => φ x) (fun x _ => φ x) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => inv x) fun x _ => inv x
  · obtain ⟨a, b⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_range.2 (lt x (mem_range.1 a)), by rw [sg, b, neg_neg]⟩
  · obtain ⟨a, b⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_range.2 (lt x (mem_range.1 a)), by rw [sg, b]⟩

theorem mean_neg {p : PMF ℤ} (h : ∀ z, p (-z) = p z) (g : ℤ → ℝ≥0∞) : mean p (fun z => g (-z)) = mean p g := by
  unfold mean
  rw [← (Equiv.neg ℤ).tsum_eq fun z => p z * g z]
  simp only [Equiv.neg_apply, h]

/-- Twice the mean of cosh, split into its two exponentials. -/
theorem two_cosh (p : PMF ℤ) (l : ℝ) : 2 * (1 + mean p fun z => .ofReal (cosh (l * z) - 1)) =
    mean p (fun z => .ofReal (exp (l * z))) + mean p fun z => .ofReal (exp (-l * z)) := by
  rw [← mean_add, add_comm (1 : ℝ≥0∞), ← mean_add_const, ← mean_mul]
  refine mean_congr _ fun z _ => ?_
  have c := one_le_cosh (l * z)
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), cosh_eq, neg_mul]
  congr 1; ring

theorem proxy_of_near {p : PMF ℤ} {s F : ℝ} (hs : 0 < s) (hF : 1 ≤ F) (sym : ∀ z, p (-z) = p z) (near : Near p s F) (l : ℝ) :
    mean p (fun z => .ofReal (exp (l * z))) ≤ .ofReal (exp (F * s ^ 2 * l ^ 2 / 2)) := by
  set u := s ^ 2 * l ^ 2 / 2
  have hu : 0 ≤ u := by positivity
  have e1 : 1 ≤ exp u := one_le_exp hu
  have g : mean (gauss s 0) (fun z => .ofReal (cosh (l * z) - 1)) ≤ .ofReal (exp u - 1) := by
    have a := Subgaussian.proxy_gauss hs l
    have b := Subgaussian.proxy_gauss hs (-l)
    rw [neg_sq] at b
    have c := (two_cosh (gauss s 0) l).trans_le (add_le_add a b)
    rw [← two_mul, ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)] at c
    rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
    exact ENNReal.le_sub_of_add_le_left (by norm_num) c
  have t := two_cosh p l
  have m : mean p (fun z => .ofReal (exp (-l * z))) = mean p fun z => .ofReal (exp (l * z)) := by
    rw [← mean_neg sym fun z => .ofReal (exp (l * z))]; simp only [Int.cast_neg, mul_neg, neg_mul]
  rw [m, ← two_mul, ENNReal.mul_right_inj (by norm_num) (by norm_num)] at t
  rw [← t]
  calc 1 + mean p (fun z => .ofReal (cosh (l * z) - 1)) ≤ 1 + .ofReal F * .ofReal (exp u - 1) :=
        add_le_add le_rfl ((mean_law_le near _).trans (by gcongr))
    _ = .ofReal (1 + F * (exp u - 1)) := by
        rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (by linarith) (by linarith)), ENNReal.ofReal_one, ENNReal.ofReal_mul (by linarith)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := one_add_mul_self_le_rpow_one_add (s := exp u - 1) (by linarith) hF
        rw [add_sub_cancel, ← exp_mul] at this
        refine this.trans_eq ?_
        congr 1; simp only [u]; ring

/-- A weighted sum of independent draws has the proxy times the sum of the squares of the weights. -/
theorem proxy_value {p : PMF ℤ} {v : ℝ} (h : ∀ l : ℝ, mean p (fun z => .ofReal (exp (l * z))) ≤ .ofReal (exp (v * l ^ 2 / 2))) (l : ℝ) :
    ∀ (ws : List ℕ) (acc : PMF ℤ) (a : ℝ), mean acc (fun z => .ofReal (exp (l * z))) ≤ .ofReal (exp a) →
      mean (ws.foldl (fun acc (k : ℕ) => do let y ← acc; let x ← p; pure (y + k * x)) acc) (fun z => .ofReal (exp (l * z))) ≤
        .ofReal (exp (a + v * (ws.map fun k : ℕ => (k : ℝ) ^ 2).sum * l ^ 2 / 2))
  | [], acc, a, ha => by simpa using ha
  | k :: ws, acc, a, ha => by
    rw [List.foldl_cons]
    refine (proxy_value h l ws _ (a + v * (l * k) ^ 2 / 2) ?_).trans_eq (by congr 2; simp only [List.map_cons, List.sum_cons]; ring)
    simp only [mean_bind', mean_pure', Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, exp_add, ← mul_assoc]
    simp only [ENNReal.ofReal_mul (exp_pos _).le, mean_mul, mean_mul_const]
    exact mul_le_mul' ha (h _)

theorem proxy_wide (d : ℕ × ℕ) (l : ℝ) : mean (Sampler.wide d) (fun z => .ofReal (exp (l * z))) ≤
    .ofReal (exp ((1 + 2 ^ (-104.04 : ℝ)) * Dither.deviation d ^ 2 * l ^ 2 / 2)) := by
  have one : (1 : ℝ) ≤ 1 + 2 ^ (-104.04 : ℝ) := le_add_of_nonneg_right (by positivity)
  have h := proxy_of_near (by norm_num : (0 : ℝ) < 13.2) one (draw_neg 13.2 155 15) ((draw_near _ _ _ (by norm_num)).mono constants.1)
  refine (proxy_value h l (Sampler.weights d.1 d.2) (pure 0) 0 (by simp)).trans_eq ?_
  unfold Dither.deviation Sampler.spread
  rw [mul_pow, Real.sq_sqrt (List.sum_nonneg fun x hx => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; positivity)]
  congr 2; ring

theorem sampledProxy : SampledProxy := fun n d k l => by
  unfold summed
  rw [mean_map', mul_pow, Real.sq_sqrt (by positivity)]
  have e (v : Fin n → Vec 5 ℤ) : ENNReal.ofReal (exp (l * ((∑ i, v i) k : ℤ))) = ∏ i, .ofReal (exp (l * v i k)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, Finset.sum_apply, Int.cast_sum, mul_sum]
  simp only [e]
  rw [Gauss.mean_each_prod _ fun (_ : Fin n) (x : Vec 5 ℤ) => .ofReal (exp (l * x k))]
  refine (Finset.prod_le_prod' fun i _ => (Gauss.mean_each_coord (fun _ => Sampler.wide d) k
    (fun z => .ofReal (exp (l * z)))).trans_le (proxy_wide d l)).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  congr 2; ring
end Moulin.Live
