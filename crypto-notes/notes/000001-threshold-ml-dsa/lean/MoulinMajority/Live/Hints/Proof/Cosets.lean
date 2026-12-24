import MoulinMajority.Live.Hints.Plan
import Common.Smoothing.Proof.Image
import Common.Tools.Product
/-! # Weights on the cosets of the lattice of the matrix -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Classical
open scoped ENNReal

theorem density_nonneg {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ Smoothing.density s t := by unfold Smoothing.density; positivity
theorem summable_density {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (u : Fin n → ℝ) :
    Summable fun y : Fin n → ℤ => ∏ i, Smoothing.density (s i) (y i - u i) :=
  Smoothing.summable_pi_prod (g := fun i (m : ℤ) => Smoothing.density (s i) (m - u i)) (fun i _ => density_nonneg (hs i) _) fun i => by
    simp only [Smoothing.density_eq_N (hs i)]; exact Smoothing.summable_N (pow_pos (hs i) 2) _
/-- The weight of a coset under a product of normal densities. -/
def fibre (A : Mat) (w u : Reals) (t : Vec 6 Fq) : ℝ≥0∞ :=
  ∑' z : Pair, if image A z = t then (∏ i, bell (w.1 i) (z.1 i - u.1 i)) * ∏ i, bell (w.2 i) (z.2 i - u.2 i) else 0
theorem fibre_eq (A : Mat) {w : Reals} (h₁ : ∀ i, 0 < w.1 i) (h₂ : ∀ i, 0 < w.2 i) (u t) :
    fibre A w u t = .ofReal (Smoothing.cosetMass A w u t) := by
  have n₁ (y : Vec 5 ℤ) : 0 ≤ ∏ i, Smoothing.density (w.1 i) (y i - u.1 i) := prod_nonneg fun i _ => density_nonneg (h₁ i) _
  have n₂ (y : Vec 6 ℤ) : 0 ≤ ∏ i, Smoothing.density (w.2 i) (y i - u.2 i) := prod_nonneg fun i _ => density_nonneg (h₂ i) _
  have all := (summable_density h₁ u.1).mul_of_nonneg (summable_density h₂ u.2) n₁ n₂
  rw [Smoothing.cosetMass, ENNReal.ofReal_tsum_of_nonneg (fun z => by split_ifs; exacts [mul_nonneg (n₁ _) (n₂ _), le_rfl])
    (Summable.of_nonneg_of_le (fun z => by split_ifs; exacts [mul_nonneg (n₁ _) (n₂ _), le_rfl])
      (fun z => by split_ifs; exacts [le_rfl, mul_nonneg (n₁ _) (n₂ _)]) all)]
  refine tsum_congr fun z => ?_
  by_cases e : image A z = t
  · rw [if_pos e, if_pos e, ENNReal.ofReal_mul (n₁ _), ENNReal.ofReal_prod_of_nonneg fun i _ => density_nonneg (h₁ i) _,
      ENNReal.ofReal_prod_of_nonneg fun i _ => density_nonneg (h₂ i) _]
    rfl
  · rw [if_neg e, if_neg e, ENNReal.ofReal_zero]
theorem fibre_near {ε σ₁ σ₂ : ℝ} {A : Mat} (p₁ : 0 < σ₁) (p₂ : 0 < σ₂) (ev : Smoothing.Even ε σ₁ σ₂ A) {w : Reals}
    (h₁ : ∀ i, σ₁ ≤ w.1 i) (h₂ : ∀ i, σ₂ ≤ w.2 i) (u t) :
    .ofReal (1 - ε) * unif (Vec 6 Fq) t ≤ fibre A w u t ∧ fibre A w u t ≤ .ofReal (1 + ε) * unif (Vec 6 Fq) t := by
  have h := abs_le.1 (ev w u h₁ h₂ t)
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (ev w u h₁ h₂ t)
  have hK : (0 : ℝ) < (q : ℝ) ^ 1536 := pow_pos (by norm_num [q]) _
  rw [fibre_eq A (fun i => p₁.trans_le (h₁ i)) fun i => p₂.trans_le (h₂ i), Smoothing.unif_vec, mul_comm, mul_comm (ENNReal.ofReal (1 + ε)),
    ← ENNReal.ofReal_mul (inv_pos.2 hK).le, ← ENNReal.ofReal_mul (inv_pos.2 hK).le]
  generalize (q : ℝ) ^ 1536 = K at h hK
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · rw [inv_mul_le_iff₀ hK]; linarith [h.1]
  · rw [le_inv_mul_iff₀ hK]; linarith [h.2]
theorem sum_fibres {α β : Type} (f : α → β) (g : β → α → ℝ≥0∞) : ∑' a, g (f a) a = ∑' b, ∑' a, if f a = b then g b a else 0 := by
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => by rw [tsum_eq_single (f a) fun b hb => if_neg (Ne.symm hb), if_pos rfl]

theorem cosetGe : CosetGe := fun ε σ₁ σ₂ A p₁ p₂ ev h₁ h₂ κ F => by
  rw [ideal, sum_fibres (Common.image A) fun w z => (∏ i, bell s₁ (z.1 i - κ.1 i)) * (∏ i, bell s₂ (z.2 i - κ.2 i)) * F w, mean, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [← mul_assoc]
  refine (mul_le_mul_left (fibre_near p₁ p₂ ev (w := (fun _ => s₁, fun _ => s₂)) (fun _ => h₁) (fun _ => h₂) κ w).1 _).trans_eq ?_
  rw [fibre, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun z => by split_ifs <;> simp

theorem prod_mixed {n : ℕ} {ω : Fin n → ℤ → ℝ≥0∞} {a : Fin n → ℤ → ℝ≥0∞} {s μ : Fin n → ℤ → ℝ}
    (h : ∀ i (z : ℤ), ω i z ≤ ∑' j, a i j * bell (s i j) (z - μ i j)) (y : Fin n → ℤ) :
    ∏ i, ω i (y i) ≤ ∑' m : Fin n → ℤ, (∏ i, a i (m i)) * ∏ i, bell (s i (m i)) (y i - μ i (m i)) := by
  refine (prod_le_prod' fun i _ => h i (y i)).trans_eq ?_
  rw [← Subgaussian.tsum_pi fun i j => a i j * bell (s i j) (y i - μ i j)]
  exact tsum_congr fun m => prod_mul_distrib
theorem coset_one {ε σ₁ σ₂ : ℝ} {A : Mat} (p₁ : 0 < σ₁) (p₂ : 0 < σ₂) (ev : Smoothing.Even ε σ₁ σ₂ A)
    {ω₁ : Fin (5 * 256) → ℤ → ℝ≥0∞} {ω₂ : Fin (6 * 256) → ℤ → ℝ≥0∞} {M₁ : Fin (5 * 256) → ℝ≥0∞} {M₂ : Fin (6 * 256) → ℝ≥0∞}
    (m₁ : ∀ j, Mixed σ₁ (ω₁ j) (M₁ j)) (m₂ : ∀ i, Mixed σ₂ (ω₂ i) (M₂ i)) (w : Vec 6 Fq) :
    (∑' z : Pair, if image A z = w then (∏ j, ω₁ j (z.1 j)) * ∏ i, ω₂ i (z.2 i) else 0) ≤
      .ofReal (1 + ε) * unif (Vec 6 Fq) w * ((∏ j, M₁ j) * ∏ i, M₂ i) := by
  choose a₁ t₁ μ₁ w₁ c₁ d₁ using m₁
  choose a₂ t₂ μ₂ w₂ c₂ d₂ using m₂
  let a (m : Pair) : ℝ≥0∞ := (∏ j, a₁ j (m.1 j)) * ∏ i, a₂ i (m.2 i)
  let b (m z : Pair) : ℝ≥0∞ := (∏ j, bell (t₁ j (m.1 j)) (z.1 j - μ₁ j (m.1 j))) * ∏ i, bell (t₂ i (m.2 i)) (z.2 i - μ₂ i (m.2 i))
  calc _ ≤ ∑' z : Pair, ∑' m : Pair, a m * if image A z = w then b m z else 0 := ENNReal.tsum_le_tsum fun z => by
        split_ifs
        · refine (mul_le_mul' (prod_mixed d₁ z.1) (prod_mixed d₂ z.2)).trans_eq ?_
          rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
          refine tsum_congr fun m => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun m' => mul_mul_mul_comm ..
        · exact zero_le
    _ = ∑' m : Pair, a m * fibre A (fun j => t₁ j (m.1 j), fun i => t₂ i (m.2 i)) (fun j => μ₁ j (m.1 j), fun i => μ₂ i (m.2 i)) w := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun m => ENNReal.tsum_mul_left
    _ ≤ ∑' m : Pair, a m * (.ofReal (1 + ε) * unif (Vec 6 Fq) w) := ENNReal.tsum_le_tsum fun m =>
        mul_le_mul_right (fibre_near p₁ p₂ ev (w := (fun j => t₁ j (m.1 j), fun i => t₂ i (m.2 i))) (fun j => w₁ j _) (fun i => w₂ i _) _ w).2 _
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right, mul_comm]
        refine mul_le_mul_right ?_ _
        simp only [a]
        rw [ENNReal.tsum_prod']
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rw [Subgaussian.tsum_pi a₁, Subgaussian.tsum_pi a₂]
        exact mul_le_mul' (prod_le_prod' fun j _ => c₁ j) (prod_le_prod' fun i _ => c₂ i)
theorem cosetLe : CosetLe := fun ε σ₁ σ₂ A p₁ p₂ ev F ω₁ ω₂ M₁ M₂ m₁ m₂ => by
  rw [sum_fibres (Common.image A) fun w z => (∏ j, ω₁ w j (z.1 j)) * (∏ i, ω₂ w i (z.2 i)) * F w, mean, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [← mul_assoc, ← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (coset_one p₁ p₂ ev (m₁ w) (m₂ w) w) _)
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun z => by split_ifs <;> simp
end MoulinMajority.Live.Hints
