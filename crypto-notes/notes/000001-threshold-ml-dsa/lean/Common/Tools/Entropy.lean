import Common.Tools.EntropyClash
import Common.Tools.EntropyGauss
/-! # The min-entropy of high bits, on average over the matrix

If each coefficient of `y` puts mass at most `1/8` on each residue modulo `q`, then for most matrices no value of
`HighBits(A y + a)` or of the high part of Power2Round has a noticeable chance, whatever the offset `a`. -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {α : Type}
namespace Entropy
def eps : ℝ≥0∞ := 2⁻¹ ^ 1001
theorem eps_ne_zero : eps ≠ 0 := by simp [eps]
theorem eps_ne_top : eps ≠ ⊤ := by simp [eps]

theorem numbers : eps + eps⁻¹ * ((1 / 8) ^ 5 + (1 / 4) ^ 6) ^ 256 ≤ (2⁻¹ : ℝ≥0∞) ^ 1000 := by
  have two : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) + 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n := fun n => by
    rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have anti : ∀ m n : ℕ, n ≤ m → (2⁻¹ : ℝ≥0∞) ^ m ≤ 2⁻¹ ^ n := fun m n h =>
    pow_le_pow_right_of_le_one' (by simp) h
  have e8 : (1 / 8 : ℝ≥0∞) = 2⁻¹ ^ 3 := by rw [← ENNReal.inv_pow]; norm_num
  have e4 : (1 / 4 : ℝ≥0∞) = 2⁻¹ ^ 2 := by rw [← ENNReal.inv_pow]; norm_num
  have h1 : ((1 / 8) ^ 5 + (1 / 4) ^ 6 : ℝ≥0∞) ≤ 2⁻¹ ^ 11 := by
    rw [e8, e4, ← pow_mul, ← pow_mul, ← two 11]
    exact add_le_add (anti _ _ (by norm_num)) (anti _ _ (by norm_num))
  have h2 : ((1 / 8) ^ 5 + (1 / 4) ^ 6 : ℝ≥0∞) ^ 256 ≤ 2⁻¹ ^ 2002 :=
    (pow_le_pow_left' h1 _).trans (by rw [← pow_mul]; exact anti _ _ (by norm_num))
  rw [← two 1000]
  refine add_le_add le_rfl ((mul_le_mul_right h2 _).trans ?_)
  rw [show (2⁻¹ : ℝ≥0∞) ^ 2002 = eps * eps by rw [eps, ← pow_add], ← mul_assoc,
    ENNReal.inv_mul_cancel eps_ne_zero eps_ne_top, one_mul, eps]
end Entropy
open Entropy

/-- For this matrix, no value of the high bits of `A y + a` has a chance above `μ`, for `y` drawn from `ν`. -/
def HighMass (ν : PMF (Vec 5 Fq)) (A : Mat) (μ : ℝ≥0∞) : Prop := ∀ a : Vec 6 Fq,
  (∀ w1, mean ν (fun y => ind (highBits (A.app y + a) = w1)) ≤ μ) ∧ ∀ t1, mean ν (fun y => ind (high (A.app y + a) = t1)) ≤ μ
theorem HighMass.point {ν A μ} (h : HighMass ν A μ) (a w : Vec 6 Fq) : mean ν (fun y => ind (A.app y + a = w)) ≤ μ :=
  (mean_mono _ fun _ _ => ind_mono fun e => congrArg highBits e).trans ((h a).1 _)
/-- The bound on the masses has the mean `2^-1000` over a uniform matrix. -/
def Spread (ν : PMF (Vec 5 Fq)) : Prop := ∃ μ : Mat → ℝ≥0∞, (∀ A, HighMass ν A (μ A)) ∧ mean (unif Mat) μ ≤ 2⁻¹ ^ 1000

theorem spread_of_residue (p : PMF α) (ρ : α → Fq) (hp : ∀ c, mean p (fun a => ind (ρ a = c)) ≤ 1 / 8) :
    Spread ((each (5 * 256) fun _ => p).map fun v k => ρ (v k)) := by
  refine ⟨fun A => eps + eps⁻¹ * clash p ρ A, fun A a => ⟨fun w => ?_, fun w => ?_⟩, le_trans ?_ numbers⟩
  · rw [mean_map]
    refine le_of_sq (sq_le_pair _ _ _ fun y y' h h' => ?_) eps_ne_zero eps_ne_top
    have hs := short_of_highBits (h.trans h'.symm)
    rwa [add_sub_add_right_eq_sub, ← app_sub] at hs
  · rw [mean_map]
    refine le_of_sq (sq_le_pair _ _ _ fun y y' h h' => ?_) eps_ne_zero eps_ne_top
    have hs := short_of_high (h.trans h'.symm)
    rwa [add_sub_add_right_eq_sub, ← app_sub] at hs
  · rw [mean_add, mean_const, mean_mul]
    gcongr
    exact mean_clash _ _ hp

/-- A uniform value on at least 8 and at most `q` consecutive integers puts mass at most `1/8` on each residue. -/
theorem interval_residue (lo : ℤ) {w : ℕ} (h8 : 7 ≤ w) (hq : w < q) (c : Fq) :
    mean (unif (Fin (w + 1))) (fun a => ind (((lo + a.val : ℤ) : Fq) = c)) ≤ 1 / 8 := by
  have h := mean_unif_set {a : Fin (w + 1) | ((lo + a.val : ℤ) : Fq) = c} 1 (by
    rw [Nat.cast_one, Set.encard_le_one_iff]
    intro a b ha hb
    have e : ((a.val : ℕ) : Fq) = (b.val : ℕ) := by
      have := ha.trans hb.symm
      push_cast at this
      exact add_left_cancel this
    have h1 := a.isLt
    have h2 := b.isLt
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact Fin.ext e)
  refine h.trans ?_
  rw [Fintype.card_fin, Nat.cast_one]
  exact ENNReal.div_le_div_left (by exact_mod_cast Nat.succ_le_succ h8) _
/-- Uniform coefficients on an interval: the stock nonce and the stock key are cases. -/
theorem spread_boxInt (lo : ℤ) {w : ℕ} (h8 : 7 ≤ w) (hq : w < q) : Spread ((boxInt 5 lo w).map modq) := by
  have := spread_of_residue _ _ (interval_residue lo h8 hq)
  rwa [boxInt, PMF.monad_map_eq_map, PMF.map_comp, unif_pi]
theorem spread_stock_nonce : Spread ((boxInt 5 (-524287) 1048575).map modq) := spread_boxInt _ (by norm_num) (by norm_num)

/-- Gaussian coefficients of width at least 64. -/
theorem spread_gauss {σ : ℝ} (hσ : 64 ≤ σ) : Spread ((each (5 * 256) fun _ => gauss σ).map modq) :=
  spread_of_residue _ _ fun c => (residue hσ c).trans (ENNReal.div_le_div_left (by norm_num) _)
end Common
