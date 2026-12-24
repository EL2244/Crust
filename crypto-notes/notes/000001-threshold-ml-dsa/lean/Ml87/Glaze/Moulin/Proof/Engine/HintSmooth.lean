import Ml87.Glaze.Moulin.Proof.Engine.HintPi
import Ml87.Glaze.Moulin.Proof.Engine.HintSum
-- A copy of `Moulin.Proof.Engine.HintSmooth`, cut to what is used here, with no constant changed.
open Common.Gauss Common.Subgaussian
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
open Matrix
open Common (gauss)
variable {N A R : Type} [Fintype N] [Fintype A] [Fintype R] [DecidableEq R]

theorem prod_rho (s x : N → ℝ) :
    ∏ i, rho (s i) (x i) = Real.exp (-((fun i => x i / s i) ⬝ᵥ fun i => x i / s i) / 2) := by
  simp only [rho, ← Real.exp_sum, dotProduct, neg_div, sum_div, sum_neg_distrib]
  exact congrArg _ (congrArg _ (sum_congr rfl fun i _ => by ring))
theorem prod_rho_const (s : ℝ) (x : N → ℝ) : ∏ i, rho s (x i) = Real.exp (-(x ⬝ᵥ x / s ^ 2) / 2) := by
  rw [prod_rho fun _ => s]
  simp only [dotProduct, sum_div]
  exact congrArg _ (congrArg (-· / 2) (sum_congr rfl fun i _ => by ring))
theorem pi_gauss {s : N → ℝ} (hs : ∀ i, 0 < s i) (u : N → ℝ) (k : N → ℤ) : Common.Subgaussian.pi (fun i => gauss (s i) (u i)) k =
    .ofReal ((∏ i, rho (s i) (k i - u i)) / ∏ i, theta (s i) (u i)) := by
  rw [pi_apply, ← prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ =>
    div_nonneg (rho_pos _ _).le (theta_pos (hs i) _).le]
  exact prod_congr rfl fun i _ => gauss_apply (hs i).ne' _ _

variable {B : Matrix R N ℝ} {τ : ℝ}
theorem back_len (hB : B * Bᵀ = τ • (1 : Matrix R R ℝ)) (y : R → ℝ) : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = τ * y ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hB, smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]
omit [DecidableEq R] in
theorem back_dot (w : N → ℝ) (y : R → ℝ) : w ⬝ᵥ Bᵀ *ᵥ y = (B *ᵥ w) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose]
theorem image_len (hB : B * Bᵀ = τ • (1 : Matrix R R ℝ)) (hτ : 0 ≤ τ) (w : N → ℝ) :
    (B *ᵥ w) ⬝ᵥ (B *ᵥ w) ≤ τ * w ⬝ᵥ w := by
  have h := sum_mul_sq_le_sq_mul_sq univ w (Bᵀ *ᵥ B *ᵥ w)
  simp only [sq] at h
  change (w ⬝ᵥ Bᵀ *ᵥ B *ᵥ w) * (w ⬝ᵥ Bᵀ *ᵥ B *ᵥ w) ≤ (w ⬝ᵥ w) * ((Bᵀ *ᵥ B *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ B *ᵥ w)) at h
  rw [back_len hB, back_dot] at h
  have hw : 0 ≤ w ⬝ᵥ w := sum_nonneg fun i _ => mul_self_nonneg _
  by_contra hc
  push Not at hc
  have : 0 < (B *ᵥ w) ⬝ᵥ (B *ᵥ w) := (mul_nonneg hτ hw).trans_lt hc
  nlinarith
def weight (S : N → ℝ) (B : Matrix R N ℝ) (α : ℝ) : Matrix N N ℝ :=
  diagonal S⁻¹ * (1 + (α ^ 2)⁻¹ • (Bᵀ * B)) * diagonal S⁻¹
omit [DecidableEq R] in
theorem weight_symm (S : N → ℝ) (α : ℝ) : (weight S B α).IsSymm := by
  simp [IsSymm, weight, transpose_mul, transpose_add, transpose_smul, Matrix.mul_assoc]
omit [DecidableEq R] in
theorem weight_form (S : N → ℝ) (α : ℝ) (x : N → ℝ) : x ⬝ᵥ weight S B α *ᵥ x =
    (fun i => x i / S i) ⬝ᵥ (fun i => x i / S i) +
      (B *ᵥ fun i => x i / S i) ⬝ᵥ (B *ᵥ fun i => x i / S i) / α ^ 2 := by
  have h1 : diagonal S⁻¹ *ᵥ x = fun i => x i / S i := funext fun i => by
    rw [mulVec_diagonal, Pi.inv_apply, div_eq_inv_mul]
  have h2 : x ᵥ* diagonal S⁻¹ = fun i => x i / S i := funext fun i => by
    rw [vecMul_diagonal, Pi.inv_apply, div_eq_mul_inv]
  rw [weight, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, h1, h2, add_mulVec, one_mulVec, dotProduct_add,
    smul_mulVec, dotProduct_smul, ← mulVec_mulVec, back_dot, smul_eq_mul, div_eq_inv_mul]
theorem square {α s : ℝ} (hα : α ≠ 0) (hs : s ≠ 0) (hB : B * Bᵀ = (s ^ 2 - α ^ 2) • (1 : Matrix R R ℝ)) (w : N → ℝ)
    (y : R → ℝ) : let u := w - (s ^ 2)⁻¹ • Bᵀ *ᵥ y
    w ⬝ᵥ w + (y - B *ᵥ w) ⬝ᵥ (y - B *ᵥ w) / α ^ 2 = y ⬝ᵥ y / s ^ 2 + (u ⬝ᵥ u + (B *ᵥ u) ⬝ᵥ (B *ᵥ u) / α ^ 2) := by
  intro u
  have h1 : B *ᵥ u = B *ᵥ w - ((s ^ 2)⁻¹ * (s ^ 2 - α ^ 2)) • y := by
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec, hB, smul_mulVec, one_mulVec, smul_smul]
  have h2 : u ⬝ᵥ u = w ⬝ᵥ w - 2 * (s ^ 2)⁻¹ * (B *ᵥ w) ⬝ᵥ y + (s ^ 2)⁻¹ ^ 2 * ((s ^ 2 - α ^ 2) * y ⬝ᵥ y) := by
    rw [← back_len hB, ← back_dot]
    simp only [u, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (Bᵀ *ᵥ y) w]
    ring
  rw [h1, h2]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm y (B *ᵥ w)]
  field_simp
  ring

theorem ofReal_regroup {x y h c q : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hc : 0 ≤ c) (e : x * y = h * (c * q)) (K : ℝ≥0∞) :
    ENNReal.ofReal x * (.ofReal y * K) = .ofReal h * (.ofReal c * K * .ofReal q) := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul hx, e, ENNReal.ofReal_mul hh, ENNReal.ofReal_mul hc]
  ring

def blurred (S : N → ℝ) (B : Matrix R N ℝ) (α : ℝ) (t : R → ℝ) : PMF (R → ℤ) :=
  (Common.Subgaussian.pi fun i => gauss (S i) 0).bind fun V => Common.Subgaussian.pi fun r => gauss α (t r + (B *ᵥ fun i => V i / S i) r)
theorem blurred_apply {S : N → ℝ} {α s : ℝ} (t : R → ℝ) (hα : 0 < α) (hs : 0 < s) (hS : ∀ i, 0 < S i)
    (hB : B * Bᵀ = (s ^ 2 - α ^ 2) • (1 : Matrix R R ℝ)) (k : R → ℤ) : ∃ (c : N → ℝ) (z : (N → ℤ) → R → ℝ),
    blurred S B α t k = ∑' V : N → ℤ,
      .ofReal ((∏ r, rho s (k r - t r)) / (∏ i, theta (S i) 0) / ∏ r, theta α (z V r)) *
        .ofReal (Real.exp (-((fun i => V i - c i) ⬝ᵥ weight S B α *ᵥ fun i => V i - c i) / 2)) := by
  refine ⟨fun i => S i * ((s ^ 2)⁻¹ • Bᵀ *ᵥ fun r => k r - t r) i, fun V r => t r + (B *ᵥ fun i => V i / S i) r, ?_⟩
  rw [blurred, PMF.bind_apply]
  refine tsum_congr fun V => ?_
  have h0 : ∀ {X : Type} [Fintype X] (s x : X → ℝ), 0 ≤ ∏ i, rho (s i) (x i) := fun s x =>
    prod_nonneg fun i _ => (rho_pos _ _).le
  have h1 : 0 ≤ ∏ i, theta (S i) 0 := prod_nonneg fun i _ => (theta_pos (hS i) _).le
  have h2 : 0 ≤ ∏ r, theta α (t r + (B *ᵥ fun i => V i / S i) r) := prod_nonneg fun i _ => (theta_pos hα _).le
  rw [pi_gauss hS fun _ => 0, pi_gauss (s := fun _ => α) fun _ => hα, ← ENNReal.ofReal_mul (div_nonneg (h0 _ _) h1),
    ← ENNReal.ofReal_mul (div_nonneg (div_nonneg (h0 (fun _ => s) _) h1) h2)]
  have hu : (fun i => (V i - S i * ((s ^ 2)⁻¹ • Bᵀ *ᵥ fun r => k r - t r) i) / S i) =
      (fun i => V i / S i) - (s ^ 2)⁻¹ • Bᵀ *ᵥ fun r => k r - t r := funext fun i => by
    rw [Pi.sub_apply, sub_div, mul_div_cancel_left₀ _ (hS i).ne']
  have hy : (fun r => (k r : ℝ) - (t r + (B *ᵥ fun i => V i / S i) r)) =
      (fun r => k r - t r) - B *ᵥ fun i => V i / S i := funext fun r => by rw [Pi.sub_apply, sub_sub]
  have := square hα.ne' hs.ne' hB (fun i => V i / S i) fun r => k r - t r
  rw [prod_rho, prod_rho_const, prod_rho_const, weight_form, hu, hy, div_mul_div_comm, ← Real.exp_add, div_div _ _ (∏ r, _),
    div_mul_eq_mul_div, ← Real.exp_add]
  simp only [sub_zero]
  congr 3
  linarith

theorem blurred_close (S : N → ℝ) (B : Matrix R N ℝ) {α s ρ : ℝ} (t : R → ℝ) (hα : 1 ≤ α) (hs : α ≤ s) (hρ : 1 ≤ ρ)
    (hS : ∀ i, ρ * s ≤ α * S i) (hB : B * Bᵀ = (s ^ 2 - α ^ 2) • (1 : Matrix R R ℝ)) :
    Close (.ofReal (spreadOf α ^ Fintype.card R * spreadOf ρ ^ Fintype.card N)) (blurred S B α t)
      (Common.Subgaussian.pi fun r => gauss s (t r)) := by
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < s := by linarith
  have hρs : 0 < ρ * s := by positivity
  have hS0 : ∀ i, 0 < S i := fun i => (mul_pos_iff_of_pos_left hα0).mp (hρs.trans_le (hS i))
  have hself : ∀ {X : Type} [Fintype X] (w : X → ℝ), 0 ≤ w ⬝ᵥ w := fun w => sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨K, hK⟩ := lattice_near (weight S B α) (weight_symm S α) (r := ρ) (fun x hx => by
      rw [weight_form]
      refine add_pos_of_pos_of_nonneg ((hself _).lt_of_ne' fun h => hx (funext fun i => ?_))
        (div_nonneg (hself _) (sq_nonneg _))
      simpa [(hS0 i).ne'] using congrFun (dotProduct_self_eq_zero.mp h) i) hρ fun x => by
    have h1 := image_len hB (by nlinarith) fun i => x i / S i
    have h2 : (ρ * s / α) ^ 2 * ((fun i => x i / S i) ⬝ᵥ fun i => x i / S i) ≤ x ⬝ᵥ x := by
      rw [dotProduct, dotProduct, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h3 : (ρ * s / α / S i) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff₀ (div_pos (div_pos hρs hα0) (hS0 i)).le, div_div, div_le_one (mul_pos hα0 (hS0 i))]
        exact hS i
      calc _ = (ρ * s / α / S i) ^ 2 * (x i * x i) := by ring
        _ ≤ 1 * (x i * x i) := mul_le_mul_of_nonneg_right h3 (mul_self_nonneg _)
        _ = _ := one_mul _
    rw [weight_form]
    refine le_trans ?_ h2
    calc _ ≤ ρ ^ 2 * ((fun i => x i / S i) ⬝ᵥ (fun i => x i / S i) +
          (s ^ 2 - α ^ 2) * ((fun i => x i / S i) ⬝ᵥ fun i => x i / S i) / α ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have a1 : 0 < 1 - delta α := by linarith [delta_lt_one hα]
  have a2 : 0 < 1 + delta α := by linarith [delta_nonneg α]
  have r1 : 0 < 1 - delta ρ := by linarith [delta_lt_one hρ]
  have r2 : 0 < 1 + delta ρ := by linarith [delta_nonneg ρ]
  have hw : 0 < α * √(2 * Real.pi) := by positivity
  have hΘ : 0 < ∏ r, theta s (t r) := prod_pos fun i _ => theta_pos hs0 _
  have hT : 0 < ∏ i, theta (S i) 0 := prod_pos fun i _ => theta_pos (hS0 i) _
  have := close_of_shape (P := blurred S B α t) (Q := Common.Subgaussian.pi fun r => gauss s (t r))
    (lo := (1 - delta ρ) ^ Fintype.card N / (1 + delta α) ^ Fintype.card R)
    (hi := (1 + delta ρ) ^ Fintype.card N / (1 - delta α) ^ Fintype.card R) (by positivity)
    (.ofReal ((∏ r, theta s (t r)) / (∏ i, theta (S i) 0) / (α * √(2 * Real.pi)) ^ Fintype.card R) * K) fun k => by
      obtain ⟨c, z, h⟩ := blurred_apply t hα0 hs0 hS0 hB k
      have hG : 0 < ∏ r, rho s (k r - t r) := prod_pos fun i _ => rho_pos _ _
      have hm := fun V r => theta_mem hα0 le_rfl (z V r)
      have key : ∀ e e' : ℝ, 0 < e → 0 < e' → ENNReal.ofReal (e' ^ Fintype.card N / e ^ Fintype.card R) * (.ofReal
          ((∏ r, theta s (t r)) / (∏ i, theta (S i) 0) / (α * √(2 * Real.pi)) ^ Fintype.card R) * K *
            .ofReal ((∏ r, rho s (k r - t r)) / ∏ r, theta s (t r))) = .ofReal ((∏ r, rho s (k r - t r)) /
              (∏ i, theta (S i) 0) / ∏ _r : R, α * √(2 * Real.pi) * e) * (.ofReal (e' ^ Fintype.card N) * K) :=
        fun e e' he he' => (ofReal_regroup (by positivity) (by positivity) (by positivity) (by
          rw [prod_const, card_univ, mul_pow _ e]; field_simp) K).symm
      rw [h, pi_gauss (s := fun _ => s) fun _ => hs0, key _ _ a2 r1, key _ _ a1 r2]
      constructor
      · refine (mul_le_mul_right (hK c).1 _).trans ?_
        rw [lattice, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun V => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact div_le_div_of_nonneg_left (by positivity) (prod_pos fun r _ => theta_pos hα0 _)
          (prod_le_prod₀ (fun r _ => (theta_pos hα0 _).le) fun r _ => (hm V r).2)
      · refine le_trans ?_ (mul_le_mul_right (hK c).2 _)
        rw [lattice, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun V => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact div_le_div_of_nonneg_left (by positivity) (prod_pos fun r _ => mul_pos hw a1)
          (prod_le_prod₀ (fun r _ => (mul_pos hw a1).le) fun r _ => (hm V r).1)
  convert this using 2
  rw [spreadOf, spreadOf, div_pow, div_pow]
  field_simp

def rounding (M : Matrix R A ℝ) (W : Matrix R R ℝ) (χ : A → ℝ) : PMF (R → ℤ) :=
  (Common.Subgaussian.pi fun _ => fine 1).bind fun u => Common.Subgaussian.pi fun r => gauss 2.5 ((M *ᵥ χ + W *ᵥ u) r)
omit [DecidableEq R] in
theorem rounding_eq (M : Matrix R A ℝ) (W : Matrix R R ℝ) {σ : ℝ} (x : A → ℝ) (hσ : σ ≠ 0) :
    ((Common.Subgaussian.pi fun _ => fine σ).bind fun y => rounding M W (x + y)) = blurred
      (Sum.elim (fun _ : A => 2 ^ 160 * σ) fun _ : R => 2 ^ 160 * 1) (fromCols (σ • M) W) 2.5 (M *ᵥ x) := by
  rw [blurred, pi_sum, PMF.bind_bind]
  simp only [rounding, fine, pi_map, PMF.bind_map, Sum.elim_inl, Sum.elim_inr, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun Y => congrArg (PMF.bind _) (funext fun U => congrArg Common.Subgaussian.pi
    (funext fun r => congrArg (fun u => gauss 2.5 u) ?_)))
  have h1 : (fun i => ((Sum.elim Y U i : ℤ) : ℝ) / Sum.elim (fun _ : A => 2 ^ 160 * σ) (fun _ : R => 2 ^ 160 * 1) i) =
      Sum.elim (σ⁻¹ • fun k => (Y k : ℝ) / 2 ^ 160) fun r => (U r : ℝ) / 2 ^ 160 := funext fun i => by
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
  rw [h1, fromCols_mulVec_sumElim, smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hσ, one_smul, mulVec_add,
    add_assoc]
  rfl
theorem rounding_close (M : Matrix R A ℝ) (W : Matrix R R ℝ) {s σ : ℝ} (x : A → ℝ) (hs : 3 ≤ s) (hs' : s ≤ 2 ^ 150)
    (hσ : 1 ≤ σ) (hW : W * Wᵀ = (s ^ 2 - 6.25) • (1 : Matrix R R ℝ) - σ ^ 2 • (M * Mᵀ)) :
    Close (.ofReal ((spreadOf 2.5 * spreadOf 8) ^ Fintype.card R * spreadOf 8 ^ Fintype.card A))
      ((Common.Subgaussian.pi fun _ => fine σ).bind fun y => rounding M W (x + y)) (Common.Subgaussian.pi fun r => gauss s ((M *ᵥ x) r)) := by
  rw [rounding_eq M W x (by linarith)]
  have h := blurred_close (Sum.elim (fun _ : A => 2 ^ 160 * σ) fun _ : R => 2 ^ 160 * 1) (fromCols (σ • M) W)
    (α := 2.5) (s := s) (ρ := 8) (M *ᵥ x) (by norm_num) (by linarith) (by norm_num)
    (fun i => by cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> nlinarith) (by
      rw [transpose_fromCols, fromCols_mul_fromRows, hW, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← sq, add_sub_cancel]
      norm_num)
  convert h using 2
  rw [Fintype.card_sum, pow_add, mul_pow]
  ring
end Moulin.Engine.Hint
