import Rime.Mldsa87.Masked.Proof.NumSpec
import Rime.Mldsa87.Statement.Closed
noncomputable section
set_option exponentiation.threshold 2700
namespace Rime.Mldsa87.MaskedForm.Model.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
structure Lin (v : Gains) (f : ℕ → ℕ → ℕ) : Prop where
  hideX : ∀ k n μ, v.hideX k n μ = 0
  hideE : ∀ k n μ, v.hideE k n μ = f k n * μ
  search : ∀ k n μ, v.search k n μ = f k n * μ
  collide : ∀ k n μ, v.collide k n μ = f k n * (f k n - 1) / 2 * μ
  freshX : ∀ k n m μ, v.freshX k n m μ = 0
  freshE : ∀ k n m μ, v.freshE k n m μ = f k n * m * μ
  factor : ∀ k n M, v.factor k n M = f k n * (f k n - 1) / 2 / M
theorem lin_counted (q : ℕ) : Lin (Gains.counted q) fun k n => k * q + n := by
  constructor <;> intros <;> simp [Gains.counted]
theorem Lin.under {v f} (h : Lin v f) (c : ℕ → ℕ) (n₀ : ℕ) : Lin (v.under c n₀) fun k n => f (c k) (n + k * n₀) :=
  ⟨fun _ _ _ => h.hideX .., fun _ _ _ => h.hideE .., fun _ _ _ => h.search .., fun _ _ _ => h.collide ..,
    fun _ _ _ _ => h.freshX .., fun _ _ _ _ => h.freshE .., fun _ _ _ => h.factor ..⟩
theorem flat {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) : (√x + 0) ^ 2 ≤ y := by
  rw [add_zero]; exact (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt h) 2).trans (le_of_eq (sq_sqrt h0))

theorem pw {c a θ : ℝ} (hc : 1 ≤ c) (ha : 0 ≤ a) (_ : 0 ≤ θ) (h1 : θ ≤ 1) : (c * a) ^ θ ≤ c * a ^ θ := by
  rw [mul_rpow (by linarith) ha]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le hc h1).trans (le_of_eq (rpow_one _))) (rpow_nonneg ha _)
theorem sub {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : (a + b) ^ θ ≤ a ^ θ + b ^ θ :=
  Real.rpow_add_le_add_rpow ha hb h0 h1
theorem Lin.congr {v f g} (h : Lin v f) (e : ∀ k n, f k n = g k n) : Lin v g := (funext₂ e : f = g) ▸ h
theorem rpow_two_le {x θ : ℝ} (a b : ℕ) (h0 : 0 ≤ x) (h : x ≤ 1 / 2 ^ a) (θ0 : 0 ≤ θ) (hθ : (b : ℝ) ≤ a * θ) : x ^ θ ≤ 1 / 2 ^ b := by
  refine (rpow_le_rpow h0 h θ0).trans ?_
  rw [← one_div_pow, ← one_div_pow, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hθ
theorem expo_mem (ρ : Row) : 0 ≤ expo ρ ∧ expo ρ ≤ 1 ∧ (9921 / 10000 : ℝ) ≤ expo ρ := by
  unfold expo order; split_ifs <;> norm_num
theorem ending_pow {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (p2 : 9921 / 10000 ≤ p) {flip : ℕ} (f0 : 1000 ≤ flip) (f1 : flip ≤ 7000)
    {x U e : ℝ} (x0 : 0 ≤ x) (u0 : 0 ≤ U) (e0 : 0 ≤ e) (hu : U ^ p ≤ e + 1 / 2 ^ 297) (weak) :
    ((1 + 1 / 2 ^ 34) * Num.ending flip x U weak) ^ p ≤
      (1 + 1 / 2 ^ 17) * (x ^ p + (if weak then 1 else (flip : ℝ) / 1000) * e) + 2 / 2 ^ 247 := by
  have g0 : (1 : ℝ) ≤ flip / 1000 := by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 1000 ≤ flip)
  have g1 : (flip : ℝ) / 1000 ≤ 7 := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : flip ≤ 7 * 1000)
  have s₁ : (1 / 2 ^ 249 : ℝ) ^ p ≤ 1 / 2 ^ 247 := rpow_two_le 249 247 (by positivity) le_rfl p0 (by push_cast; linarith only [p2])
  have s₂ : (1 / 2 ^ 437 : ℝ) ^ p ≤ 1 / 2 ^ 433 := rpow_two_le 437 433 (by positivity) le_rfl p0 (by push_cast; linarith only [p2])
  have xp := rpow_nonneg x0 p
  have d0 : (0 : ℝ) ≤ 1 / 2 ^ 249 := by positivity
  have top {T t : ℝ} (T0 : 0 ≤ T) (ht : T ^ p ≤ t) : ((1 + 1 / 2 ^ 34) * ((1 + 1 / 2 ^ 19) * (x + 1 / 2 ^ 249 + T))) ^ p ≤
      (1 + 1 / 2 ^ 34) * ((1 + 1 / 2 ^ 19) * (x ^ p + 1 / 2 ^ 247 + t)) := by
    refine (pw (by norm_num) (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ((pw (by norm_num) (by positivity) p0 p1).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by norm_num))
    exact (sub (by positivity) T0 p0 p1).trans (add_le_add ((sub x0 d0 p0 p1).trans (add_le_add le_rfl s₁)) ht)
  cases weak
  · simp only [Num.ending, Bool.false_eq_true, if_false]
    generalize (flip : ℝ) / 1000 = g at *
    have gp : 0 ≤ g := by linarith
    have t : ((1 + 1 / 2 ^ 35) * (g * ((1 + 1 / 2 ^ 19) * U) + 1 / 2 ^ 437)) ^ p ≤
        (1 + 1 / 2 ^ 35) * (g * ((1 + 1 / 2 ^ 19) * (e + 1 / 2 ^ 297)) + 1 / 2 ^ 433) := by
      refine (pw (by norm_num) (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (sub (by positivity) (by positivity) p0 p1).trans (add_le_add ?_ s₂)
      exact (pw g0 (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ((pw (by norm_num) u0 p0 p1).trans
        (mul_le_mul_of_nonneg_left hu (by norm_num))) gp)
    refine (top (by positivity) t).trans ?_
    have ge := mul_nonneg gp e0
    linarith
  · simp only [Num.ending, if_true]
    refine (top u0 hu).trans ?_
    linarith
theorem box_real {P y X fr mk l L x e g α β γ p E : ℝ} (hP : 1 ≤ 1 / P) (y0 : 0 ≤ y) (X0 : 0 ≤ X) (fr0 : 0 ≤ fr) (fr1 : fr ≤ 1 / 2 ^ 300)
    (l0 : 0 ≤ l) (L0 : 0 ≤ L) (s : exp (mk + l + L) ≤ E) (E4 : E ≤ 4)
    (c1 : γ ≤ 1) (c2 : 248 / 249 ≤ γ) (b1 : β * γ ≤ 1) (b2 : 299 / 300 ≤ β * γ) (hp : p = α * (β * γ))
    (hX : X ^ p ≤ (1 + 1 / 2 ^ 17) * (x + g * e) + 2 / 2 ^ 247)
    (hy : y ≤ 1 / P * (1 / 2 ^ 249 + exp l * ((√(exp L * X ^ α + fr) + 0) ^ 2) ^ β)) :
    exp mk * y ^ γ ≤ 1 / P * (E * (1 + 1 / 2 ^ 17) * (x + g * e) + 1 / 2 ^ 240) := by
  have Xp := rpow_nonneg X0 α
  have Y0 : 0 ≤ exp L * X ^ α + fr := by positivity
  rw [add_zero, sq_sqrt Y0] at hy
  have c0 : (0 : ℝ) ≤ γ := by linarith only [c2]
  have b0 : (0 : ℝ) ≤ β * γ := by linarith only [b2]
  have s₁ : (1 / 2 ^ 249 : ℝ) ^ γ ≤ 1 / 2 ^ 248 := rpow_two_le 249 248 (by positivity) le_rfl c0 (by push_cast; linarith only [c2])
  have s₂ : fr ^ (β * γ) ≤ 1 / 2 ^ 299 := rpow_two_le 300 299 fr0 fr1 b0 (by push_cast; linarith only [b2])
  have a : ((exp L * X ^ α + fr) ^ β) ^ γ ≤ exp L * X ^ p + 1 / 2 ^ 299 := by
    rw [← rpow_mul Y0]
    refine (sub (by positivity) fr0 b0 b1).trans (add_le_add ((pw (one_le_exp L0) Xp b0 b1).trans (le_of_eq ?_)) s₂)
    rw [← rpow_mul X0, hp]
  have Z0 := rpow_nonneg Y0 β
  have P0 : 0 ≤ 1 / P := zero_le_one.trans hP
  have b : y ^ γ ≤ 1 / P * (1 / 2 ^ 248 + exp l * (exp L * X ^ p + 1 / 2 ^ 299)) := by
    refine (rpow_le_rpow y0 hy c0).trans ((pw hP (by positivity) c0 c1).trans (mul_le_mul_of_nonneg_left ?_ P0))
    exact (sub (by positivity) (by positivity) c0 c1).trans (add_le_add s₁ ((pw (one_le_exp l0) Z0 c0 c1).trans
      (mul_le_mul_of_nonneg_left a (exp_pos _).le)))
  refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans ?_
  rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ P0
  have e₁ : exp mk ≤ E := (exp_le_exp.2 (by linarith only [l0, L0])).trans s
  have e₂ : exp mk * exp l ≤ E := by rw [← exp_add]; exact (exp_le_exp.2 (by linarith only [L0])).trans s
  have e₃ : exp mk * exp l * exp L ≤ E := by rw [← exp_add, ← exp_add]; exact s
  have r : exp mk * exp l * exp L * X ^ p ≤ E * ((1 + 1 / 2 ^ 17) * (x + g * e) + 2 / 2 ^ 247) :=
    mul_le_mul e₃ hX (rpow_nonneg X0 _) ((exp_pos _).le.trans s)
  have z : exp mk * (1 / 2 ^ 248 + exp l * (exp L * X ^ p + 1 / 2 ^ 299)) =
      exp mk * (1 / 2 ^ 248) + exp mk * exp l * exp L * X ^ p + exp mk * exp l * (1 / 2 ^ 299) := by ring
  have z' : E * ((1 + 1 / 2 ^ 17) * (x + g * e) + 2 / 2 ^ 247) = E * (1 + 1 / 2 ^ 17) * (x + g * e) + E * (2 / 2 ^ 247) := by ring
  rw [z]; rw [z'] at r; linarith only [e₁, e₂, r, E4]
end Rime.Mldsa87.MaskedForm.Model.Closed
