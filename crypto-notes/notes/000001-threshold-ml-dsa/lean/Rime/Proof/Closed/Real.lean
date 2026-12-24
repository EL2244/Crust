import Rime.Proof.Bound.SmallGain
import Rime.Proof.Bound.Statement.Num
import Rime.Proof.ClosedClaims
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Model.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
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
theorem exp_41 {x : ℝ} (h : x ≤ 4095 / 10000) : exp x ≤ 15085 / 10000 := by
  have e : exp x = exp (x / 64) ^ 64 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  exact (pow_le_pow_left₀ (exp_pos _).le (exp_le (y := 4095 / 640000) (by linarith) (by norm_num) (by norm_num)) 64).trans (by norm_num)
theorem expo_mem : 0 ≤ expo ∧ expo ≤ 1 ∧ (9996 / 10000 : ℝ) ≤ expo := by unfold expo; norm_num
theorem ending_pow {flip : ℕ} (f0 : 1000 ≤ flip) (f1 : flip ≤ 4000) {x U e : ℝ} (x0 : 0 ≤ x) (u0 : 0 ≤ U) (e0 : 0 ≤ e)
    (hu : U ^ expo ≤ e + 1 / 2 ^ 299) (weak) :
    ((1 + 1 / 2 ^ 34) * Num.ending flip x U weak) ^ expo ≤
      (1 + 1 / 2 ^ 17) * (x ^ expo + (if weak then 1 else (flip : ℝ) / 1000) * e) + 3 / 2 ^ 218 := by
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have g0 : (1 : ℝ) ≤ flip / 1000 := by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 1000 ≤ flip)
  have g1 : (flip : ℝ) / 1000 ≤ 4 := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : flip ≤ 4 * 1000)
  have s₁ : (1 / 2 ^ 218 : ℝ) ^ expo ≤ 1 / 2 ^ 217 := rpow_small 217 (by positivity) le_rfl (by norm_num; linarith)
  have s₂ : (1 / 2 ^ 309 : ℝ) ^ expo ≤ 1 / 2 ^ 308 := rpow_small 308 (by positivity) le_rfl (by norm_num; linarith)
  have xp := rpow_nonneg x0 expo
  have d0 : (0 : ℝ) ≤ 1 / 2 ^ 218 := by positivity
  have top {T t : ℝ} (T0 : 0 ≤ T) (ht : T ^ expo ≤ t) : ((1 + 1 / 2 ^ 34) * ((1 + 1 / 2 ^ 19) * (x + 1 / 2 ^ 218 + T))) ^ expo ≤
      (1 + 1 / 2 ^ 34) * ((1 + 1 / 2 ^ 19) * (x ^ expo + 1 / 2 ^ 217 + t)) := by
    refine (pw (by norm_num) (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ((pw (by norm_num) (by positivity) p0 p1).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by norm_num))
    exact (sub (by positivity) T0 p0 p1).trans (add_le_add ((sub x0 d0 p0 p1).trans (add_le_add le_rfl s₁)) ht)
  cases weak
  · simp only [Num.ending, Bool.false_eq_true, if_false]
    generalize (flip : ℝ) / 1000 = g at *
    have gp : 0 ≤ g := by linarith
    have t : ((1 + 1 / 2 ^ 35) * (g * ((1 + 1 / 2 ^ 19) * U) + 1 / 2 ^ 309)) ^ expo ≤
        (1 + 1 / 2 ^ 35) * (g * ((1 + 1 / 2 ^ 19) * (e + 1 / 2 ^ 299)) + 1 / 2 ^ 308) := by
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
theorem box_real {P y X fr mk l L x e g α β γ : ℝ} (hP : 1 ≤ 1 / P) (y0 : 0 ≤ y) (X0 : 0 ≤ X) (fr0 : 0 ≤ fr) (fr1 : fr ≤ 1 / 2 ^ 300)
    (l0 : 0 ≤ l) (L0 : 0 ≤ L) (s : mk + l + L ≤ 4095 / 10000) (x0 : 0 ≤ x) (ge : 0 ≤ g * e)
    (c1 : γ ≤ 1) (c2 : 217 / 218 ≤ γ) (b1 : β * γ ≤ 1) (b2 : 299 / 300 ≤ β * γ) (hp : expo = α * (β * γ))
    (hX : X ^ expo ≤ (1 + 1 / 2 ^ 17) * (x + g * e) + 3 / 2 ^ 218)
    (hy : y ≤ 1 / P * (1 / 2 ^ 218 + exp l * ((√(exp L * X ^ α + fr) + 0) ^ 2) ^ β)) :
    exp mk * y ^ γ ≤ 1 / P * (151 / 100 * (x + g * e) + 1 / 2 ^ 215) := by
  have Xp := rpow_nonneg X0 α
  have Y0 : 0 ≤ exp L * X ^ α + fr := by positivity
  rw [add_zero, sq_sqrt Y0] at hy
  have c0 : (0 : ℝ) ≤ γ := by linarith only [c2]
  have b0 : (0 : ℝ) ≤ β * γ := by linarith only [b2]
  have s₁ : (1 / 2 ^ 218 : ℝ) ^ γ ≤ 1 / 2 ^ 217 := rpow_small 217 (by positivity) le_rfl (by push_cast; linarith only [c2])
  have s₂ : fr ^ (β * γ) ≤ 1 / 2 ^ 299 := rpow_small 299 fr0 fr1 (by push_cast; linarith only [b2])
  have a : ((exp L * X ^ α + fr) ^ β) ^ γ ≤ exp L * X ^ expo + 1 / 2 ^ 299 := by
    rw [← rpow_mul Y0]
    refine (sub (by positivity) fr0 b0 b1).trans (add_le_add ((pw (one_le_exp L0) Xp b0 b1).trans (le_of_eq ?_)) s₂)
    rw [← rpow_mul X0, hp]
  have Z0 := rpow_nonneg Y0 β
  have P0 : 0 ≤ 1 / P := zero_le_one.trans hP
  have b : y ^ γ ≤ 1 / P * (1 / 2 ^ 217 + exp l * (exp L * X ^ expo + 1 / 2 ^ 299)) := by
    refine (rpow_le_rpow y0 hy c0).trans ((pw hP (by positivity) c0 c1).trans (mul_le_mul_of_nonneg_left ?_ P0))
    exact (sub (by positivity) (by positivity) c0 c1).trans (add_le_add s₁ ((pw (one_le_exp l0) Z0 c0 c1).trans
      (mul_le_mul_of_nonneg_left a (exp_pos _).le)))
  refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans ?_
  rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ P0
  have e₁ : exp mk ≤ 15085 / 10000 := exp_41 (by linarith only [s, l0, L0])
  have e₂ : exp mk * exp l ≤ 15085 / 10000 := by rw [← exp_add]; exact exp_41 (by linarith only [s, L0])
  have e₃ : exp mk * exp l * exp L ≤ 15085 / 10000 := by rw [← exp_add, ← exp_add]; exact exp_41 s
  have r : exp mk * exp l * exp L * X ^ expo ≤ 15085 / 10000 * ((1 + 1 / 2 ^ 17) * (x + g * e) + 3 / 2 ^ 218) :=
    mul_le_mul e₃ hX (rpow_nonneg X0 _) (by norm_num)
  have z : exp mk * (1 / 2 ^ 217 + exp l * (exp L * X ^ expo + 1 / 2 ^ 299)) =
      exp mk * (1 / 2 ^ 217) + exp mk * exp l * exp L * X ^ expo + exp mk * exp l * (1 / 2 ^ 299) := by ring
  rw [z]; linarith only [e₁, e₂, r, x0, ge]
end Rime.Model.Closed
