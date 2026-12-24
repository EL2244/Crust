import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic

open Finset
open scoped InnerProductSpace

namespace ReprogramBounds

variable {Ω : Type*} [Fintype Ω]

/-- weighted Cauchy-Schwarz -/
lemma wcs (μ x y : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : ∑ ω, μ ω * x ω ^ 2 ≤ X ^ 2) (hy : ∑ ω, μ ω * y ω ^ 2 ≤ Y ^ 2) :
    ∑ ω, μ ω * (x ω * y ω) ≤ X * Y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ω => Real.sqrt (μ ω) * x ω)
    (fun ω => Real.sqrt (μ ω) * y ω)
  have e1 : ∀ ω, Real.sqrt (μ ω) * x ω * (Real.sqrt (μ ω) * y ω) = μ ω * (x ω * y ω) := by
    intro ω; have := Real.mul_self_sqrt (hμ ω); calc _ = (Real.sqrt (μ ω) * Real.sqrt (μ ω)) * (x ω * y ω) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (z : Ω → ℝ) ω, (Real.sqrt (μ ω) * z ω) ^ 2 = μ ω * z ω ^ 2 := by
    intro z ω; rw [mul_pow, Real.sq_sqrt (hμ ω)]
  simp only [e1, e2] at h
  have hx0 : 0 ≤ ∑ ω, μ ω * x ω ^ 2 := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)
  have hy0 : 0 ≤ ∑ ω, μ ω * y ω ^ 2 := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)
  have h2 : (∑ ω, μ ω * (x ω * y ω)) ^ 2 ≤ (X * Y) ^ 2 := by
    calc _ ≤ _ := h
      _ ≤ X ^ 2 * Y ^ 2 := mul_le_mul hx hy hy0 (sq_nonneg _)
      _ = _ := by ring
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hX hY)).2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- an orthogonal projector -/
structure IsProj (P : E →ₗ[ℂ] E) : Prop where
  idem : ∀ x, P (P x) = P x
  symm : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ

lemma IsProj.norm_le {P : E →ₗ[ℂ] E} (h : IsProj P) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  have h1 : ⟪P x, P x⟫_ℂ = ⟪x, P x⟫_ℂ := by rw [h.symm, h.idem]
  have h2 : ‖P x‖ ^ 2 ≤ ‖x‖ * ‖P x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) x (P x)
    rw [← h1, inner_self_eq_norm_sq_to_K] at this
    simpa using this
  by_cases h0 : ‖P x‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- K is an isometry that fixes the kernel of P -/
lemma diff_norm {P : E →ₗ[ℂ] E} (h : IsProj P) (K : E →ₗᵢ[ℂ] E) (hK : ∀ x, P x = 0 → K x = x) (x : E) :
    K x - x = K (P x) - P x := by
  have : K (x - P x) = x - P x := hK _ (by rw [map_sub, h.idem, sub_self])
  rw [map_sub] at this
  calc K x - x = (K x - K (P x)) + K (P x) - x := by abel
    _ = _ := by rw [this]; abel

lemma diff_le {P : E →ₗ[ℂ] E} (h : IsProj P) (K : E →ₗᵢ[ℂ] E) (hK : ∀ x, P x = 0 → K x = x) (x : E) :
    ‖K x - x‖ ≤ 2 * ‖P x‖ := by
  rw [diff_norm h K hK]
  calc _ ≤ ‖K (P x)‖ + ‖P x‖ := norm_sub_le _ _
    _ = _ := by rw [K.norm_map]; ring

lemma diff_inner {P : E →ₗ[ℂ] E} (h : IsProj P) (K : E →ₗᵢ[ℂ] E) (hK : ∀ x, P x = 0 → K x = x) (φ x : E) :
    ‖⟪φ, K x - x⟫_ℂ‖ ≤ 2 * (‖P φ‖ * ‖P x‖) := by
  have hk : K (φ - P φ) = φ - P φ := hK _ (by rw [map_sub, h.idem, sub_self])
  have h0 : ⟪φ - P φ, K x - x⟫_ℂ = 0 := by
    rw [inner_sub_right]
    conv_lhs => lhs; rw [← hk, K.inner_map_map]
    exact sub_self _
  have h1 : ⟪φ, K x - x⟫_ℂ = ⟪P φ, K x - x⟫_ℂ := by
    rw [inner_sub_left] at h0; exact sub_eq_zero.mp h0
  rw [h1]
  calc _ ≤ ‖P φ‖ * ‖K x - x‖ := norm_inner_le_norm _ _
    _ ≤ ‖P φ‖ * (2 * ‖P x‖) := mul_le_mul_of_nonneg_left (diff_le h K hK x) (norm_nonneg _)
    _ = _ := by ring

/-- the run under H -/
def runH (W : ℕ → E ≃ₗᵢ[ℂ] E) (ψ : E) : ℕ → E
  | 0 => ψ
  | t + 1 => W t (runH W ψ t)

/-- the run under G: layer t is W t after K t, K t = O_H^(-1) O_G -/
def runG (W : ℕ → E ≃ₗᵢ[ℂ] E) (K : ℕ → E →ₗᵢ[ℂ] E) (ψ : E) : ℕ → E
  | 0 => ψ
  | t + 1 => W t (K t (runG W K ψ t))

lemma runH_norm (W : ℕ → E ≃ₗᵢ[ℂ] E) (ψ : E) (t : ℕ) : ‖runH W ψ t‖ = ‖ψ‖ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runH, ih]

lemma runG_norm (W : ℕ → E ≃ₗᵢ[ℂ] E) (K : ℕ → E →ₗᵢ[ℂ] E) (ψ : E) (t : ℕ) : ‖runG W K ψ t‖ = ‖ψ‖ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runG, ih]

theorem both (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (W : ℕ → E ≃ₗᵢ[ℂ] E) (K : Ω → ℕ → E →ₗᵢ[ℂ] E)
    (P : Ω → ℕ → E →ₗ[ℂ] E) (hP : ∀ ω t, IsProj (P ω t)) (hK : ∀ ω t x, P ω t x = 0 → K ω t x = x)
    (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (hs : ∀ t φ, ‖φ‖ ≤ 1 → ∑ ω, μ ω * ‖P ω t φ‖ ^ 2 ≤ a t ^ 2)
    (ψ : E) (hψ : ‖ψ‖ ≤ 1) (d : ℕ) :
    (∑ ω, μ ω * ‖runG W (K ω) ψ d - runH W ψ d‖ ^ 2 ≤ (2 * ∑ t ∈ range d, a t) ^ 2) ∧
    ∀ φ, ‖φ‖ ≤ 1 → |∑ ω, μ ω * (⟪φ, runG W (K ω) ψ d - runH W ψ d⟫_ℂ).re| ≤ 2 * (∑ t ∈ range d, a t) ^ 2 := by
  induction d with
  | zero => simp [runG, runH]
  | succ d ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set A := ∑ t ∈ range d, a t with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun t _ => ha t
    have hh : ‖runH W ψ d‖ ≤ 1 := by rw [runH_norm]; exact hψ
    have hp := hs d _ hh
    rw [Finset.sum_range_succ]
    constructor
    · have step : ∀ ω, ‖runG W (K ω) ψ (d + 1) - runH W ψ (d + 1)‖ ≤
          ‖runG W (K ω) ψ d - runH W ψ d‖ + 2 * ‖P ω d (runH W ψ d)‖ := by
        intro ω
        have : runG W (K ω) ψ (d + 1) - runH W ψ (d + 1) =
            W d (K ω d (runG W (K ω) ψ d - runH W ψ d) + (K ω d (runH W ψ d) - runH W ψ d)) := by
          simp [runG, runH, map_sub]
        rw [this, LinearIsometryEquiv.norm_map]
        calc _ ≤ ‖K ω d (runG W (K ω) ψ d - runH W ψ d)‖ + ‖K ω d (runH W ψ d) - runH W ψ d‖ := norm_add_le _ _
          _ ≤ _ := by rw [LinearIsometry.norm_map]; exact add_le_add le_rfl (diff_le (hP ω d) _ (hK ω d) _)
      have cs := wcs μ (fun ω => ‖runG W (K ω) ψ d - runH W ψ d‖) (fun ω => ‖P ω d (runH W ψ d)‖) hμ
        (by positivity : 0 ≤ 2 * A) (ha d) ih1 hp
      calc _ ≤ ∑ ω, μ ω * (‖runG W (K ω) ψ d - runH W ψ d‖ + 2 * ‖P ω d (runH W ψ d)‖) ^ 2 := by
            refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)
            exact pow_le_pow_left₀ (norm_nonneg _) (step ω) 2
        _ = ∑ ω, μ ω * ‖runG W (K ω) ψ d - runH W ψ d‖ ^ 2
            + 4 * ∑ ω, μ ω * (‖runG W (K ω) ψ d - runH W ψ d‖ * ‖P ω d (runH W ψ d)‖)
            + 4 * ∑ ω, μ ω * ‖P ω d (runH W ψ d)‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ _ := by nlinarith
    · intro φ hφ
      set φ' := (W d).symm φ with hφ'
      have hφ1 : ‖φ'‖ ≤ 1 := by rw [hφ', LinearIsometryEquiv.norm_map]; exact hφ
      have split : ∀ ω, (⟪φ, runG W (K ω) ψ (d + 1) - runH W ψ (d + 1)⟫_ℂ).re =
          (⟪φ', runG W (K ω) ψ d - runH W ψ d⟫_ℂ).re + (⟪φ', K ω d (runG W (K ω) ψ d) - runG W (K ω) ψ d⟫_ℂ).re := by
        intro ω
        have e : runG W (K ω) ψ (d + 1) - runH W ψ (d + 1) =
            W d ((runG W (K ω) ψ d - runH W ψ d) + (K ω d (runG W (K ω) ψ d) - runG W (K ω) ψ d)) := by
          simp [runG, runH, map_sub]
        have e2 : φ = W d φ' := by simp [hφ']
        rw [e, e2, LinearIsometryEquiv.inner_map_map, inner_add_right, Complex.add_re]
      have bd : ∀ ω, |(⟪φ', K ω d (runG W (K ω) ψ d) - runG W (K ω) ψ d⟫_ℂ).re| ≤
          2 * (‖P ω d φ'‖ * ‖P ω d (runH W ψ d)‖) + 2 * (‖P ω d φ'‖ * ‖runG W (K ω) ψ d - runH W ψ d‖) := by
        intro ω
        have t1 : ‖P ω d (runG W (K ω) ψ d)‖ ≤ ‖P ω d (runH W ψ d)‖ + ‖runG W (K ω) ψ d - runH W ψ d‖ := by
          have : P ω d (runG W (K ω) ψ d) = P ω d (runH W ψ d) + P ω d (runG W (K ω) ψ d - runH W ψ d) := by
            rw [map_sub]; abel
          rw [this]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ((hP ω d).norm_le _))
        calc _ ≤ ‖⟪φ', K ω d (runG W (K ω) ψ d) - runG W (K ω) ψ d⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ 2 * (‖P ω d φ'‖ * ‖P ω d (runG W (K ω) ψ d)‖) := diff_inner (hP ω d) _ (hK ω d) _ _
          _ ≤ _ := by nlinarith [norm_nonneg (P ω d φ')]
      have c1 := wcs μ (fun ω => ‖P ω d φ'‖) (fun ω => ‖P ω d (runH W ψ d)‖) hμ (ha d) (ha d) (hs d _ hφ1) hp
      have c2 := wcs μ (fun ω => ‖P ω d φ'‖) (fun ω => ‖runG W (K ω) ψ d - runH W ψ d‖) hμ (ha d)
        (by positivity : 0 ≤ 2 * A) (hs d _ hφ1) ih1
      have s2 : |∑ ω, μ ω * (⟪φ', K ω d (runG W (K ω) ψ d) - runG W (K ω) ψ d⟫_ℂ).re| ≤
          2 * (a d * a d) + 2 * (a d * (2 * A)) := by
        calc _ ≤ ∑ ω, |μ ω * (⟪φ', K ω d (runG W (K ω) ψ d) - runG W (K ω) ψ d⟫_ℂ).re| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ω, μ ω * (2 * (‖P ω d φ'‖ * ‖P ω d (runH W ψ d)‖) + 2 * (‖P ω d φ'‖ * ‖runG W (K ω) ψ d - runH W ψ d‖)) := by
              refine Finset.sum_le_sum fun ω _ => ?_
              rw [abs_mul, abs_of_nonneg (hμ ω)]
              exact mul_le_mul_of_nonneg_left (bd ω) (hμ ω)
          _ = 2 * ∑ ω, μ ω * (‖P ω d φ'‖ * ‖P ω d (runH W ψ d)‖)
              + 2 * ∑ ω, μ ω * (‖P ω d φ'‖ * ‖runG W (K ω) ψ d - runH W ψ d‖) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun ω _ => by ring
          _ ≤ _ := by linarith
      have : ∑ ω, μ ω * (⟪φ, runG W (K ω) ψ (d + 1) - runH W ψ (d + 1)⟫_ℂ).re =
          ∑ ω, μ ω * (⟪φ', runG W (K ω) ψ d - runH W ψ d⟫_ℂ).re +
          ∑ ω, μ ω * (⟪φ', K ω d (runG W (K ω) ψ d) - runG W (K ω) ψ d⟫_ℂ).re := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by rw [split, mul_add]
      rw [this]
      have := abs_add_le (∑ ω, μ ω * (⟪φ', runG W (K ω) ψ d - runH W ψ d⟫_ℂ).re)
        (∑ ω, μ ω * (⟪φ', K ω d (runG W (K ω) ψ d) - runG W (K ω) ψ d⟫_ℂ).re)
      have i2 := ih2 φ' hφ1
      nlinarith

lemma IsProj.inner_self {P : E →ₗ[ℂ] E} (h : IsProj P) (x y : E) :
    (⟪P x, P y⟫_ℂ).re = (⟪P x, y⟫_ℂ).re := by
  rw [h.symm x (P y), h.idem, ← h.symm]

lemma nsq_add (x y : E) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 := by
  simpa using norm_add_sq (𝕜 := ℂ) x y

lemma refl_norm {Q : E →ₗ[ℂ] E} (hQ : IsProj Q) (h : E) : ‖Q h + (Q h - h)‖ = ‖h‖ := by
  have o : (⟪Q h, Q h - h⟫_ℂ).re = 0 := by rw [inner_sub_right, Complex.sub_re, hQ.inner_self, sub_self]
  have o' : (⟪Q h, h - Q h⟫_ℂ).re = 0 := by rw [inner_sub_right, Complex.sub_re, hQ.inner_self, sub_self]
  have a := nsq_add (Q h) (Q h - h)
  have b := nsq_add (Q h) (h - Q h)
  rw [o] at a; rw [o', add_sub_cancel, norm_sub_rev] at b
  have : ‖Q h + (Q h - h)‖ ^ 2 = ‖h‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

/-- Abstract form: the mean chance of the outcome Q under G is within 4 (sum a)^2 of its chance under H. -/
theorem mean_close (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (h1 : ∑ ω, μ ω = 1) (W : ℕ → E ≃ₗᵢ[ℂ] E) (K : Ω → ℕ → E →ₗᵢ[ℂ] E)
    (P : Ω → ℕ → E →ₗ[ℂ] E) (hP : ∀ ω t, IsProj (P ω t)) (hK : ∀ ω t x, P ω t x = 0 → K ω t x = x)
    (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (hs : ∀ t φ, ‖φ‖ ≤ 1 → ∑ ω, μ ω * ‖P ω t φ‖ ^ 2 ≤ a t ^ 2)
    (ψ : E) (hψ : ‖ψ‖ ≤ 1) (d : ℕ) (Q : E →ₗ[ℂ] E) (hQ : IsProj Q) :
    |∑ ω, μ ω * ‖Q (runG W (K ω) ψ d)‖ ^ 2 - ‖Q (runH W ψ d)‖ ^ 2| ≤ 4 * (∑ t ∈ range d, a t) ^ 2 := by
  obtain ⟨b1, b2⟩ := both μ hμ W K P hP hK a ha hs ψ hψ d
  set h := runH W ψ d with hh
  have hn : ‖h‖ ≤ 1 := by rw [hh, runH_norm]; exact hψ
  have b3 := b2 (Q h + (Q h - h)) (by rw [refl_norm hQ]; exact hn)
  have key : ∀ ω, ‖Q (runG W (K ω) ψ d)‖ ^ 2 - ‖Q h‖ ^ 2 =
      (⟪Q h + (Q h - h), runG W (K ω) ψ d - h⟫_ℂ).re +
      (‖Q (runG W (K ω) ψ d - h)‖ ^ 2 - ‖runG W (K ω) ψ d - h‖ ^ 2 / 2) := by
    intro ω
    set e := runG W (K ω) ψ d - h with he
    have g : runG W (K ω) ψ d = h + e := by rw [he]; abel
    have n1 : ‖h + e‖ = ‖h‖ := by rw [← g, runG_norm, hh, runH_norm]
    have x1 := nsq_add h e
    have x2 := nsq_add (Q h) (Q e)
    rw [n1] at x1
    rw [hQ.inner_self] at x2
    rw [g, map_add, x2, inner_add_left, inner_sub_left, Complex.add_re, Complex.sub_re]
    linarith
  have e0 : ∑ ω, μ ω * ‖Q (runG W (K ω) ψ d)‖ ^ 2 - ‖Q h‖ ^ 2 =
      ∑ ω, μ ω * (⟪Q h + (Q h - h), runG W (K ω) ψ d - h⟫_ℂ).re +
      ∑ ω, μ ω * (‖Q (runG W (K ω) ψ d - h)‖ ^ 2 - ‖runG W (K ω) ψ d - h‖ ^ 2 / 2) := by
    have : ‖Q h‖ ^ 2 = ∑ ω, μ ω * ‖Q h‖ ^ 2 := by rw [← Finset.sum_mul, h1, one_mul]
    rw [this, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by rw [← mul_sub, key, mul_add]
  have s2 : |∑ ω, μ ω * (‖Q (runG W (K ω) ψ d - h)‖ ^ 2 - ‖runG W (K ω) ψ d - h‖ ^ 2 / 2)| ≤
      (∑ ω, μ ω * ‖runG W (K ω) ψ d - h‖ ^ 2) / 2 := by
    calc _ ≤ ∑ ω, |μ ω * (‖Q (runG W (K ω) ψ d - h)‖ ^ 2 - ‖runG W (K ω) ψ d - h‖ ^ 2 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω, μ ω * ‖runG W (K ω) ψ d - h‖ ^ 2 / 2 := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [abs_mul, abs_of_nonneg (hμ ω), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
          have := pow_le_pow_left₀ (norm_nonneg _) (hQ.norm_le (runG W (K ω) ψ d - h)) 2
          have p0 := sq_nonneg ‖Q (runG W (K ω) ψ d - h)‖
          rw [abs_le]; constructor <;> linarith
      _ = _ := by rw [Finset.sum_div]
  rw [e0]
  have := abs_add_le (∑ ω, μ ω * (⟪Q h + (Q h - h), runG W (K ω) ψ d - h⟫_ℂ).re)
    (∑ ω, μ ω * (‖Q (runG W (K ω) ψ d - h)‖ ^ 2 - ‖runG W (K ω) ψ d - h‖ ^ 2 / 2))
  nlinarith

/-- widths: (sum sqrt(w_t p))^2 <= d Q p -/
lemma widths (w : ℕ → ℕ) (p : ℝ) (hp : 0 ≤ p) (d : ℕ) :
    (∑ t ∈ range d, Real.sqrt (w t * p)) ^ 2 ≤ d * (∑ t ∈ range d, (w t : ℝ)) * p := by
  have h := sq_sum_le_card_mul_sum_sq (s := range d) (f := fun t => Real.sqrt (w t * p))
  simp only [Finset.card_range] at h
  have e : ∑ t ∈ range d, Real.sqrt (w t * p) ^ 2 = (∑ t ∈ range d, (w t : ℝ)) * p := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => Real.sq_sqrt (by positivity)
  rw [e] at h; linarith [h, mul_assoc (d : ℝ) (∑ t ∈ range d, (w t : ℝ)) p]

section concrete
variable {B X : Type*} [Fintype B]
open Classical

/-- projector on the basis states that meet a predicate -/
noncomputable def diag (c : B → Prop) : EuclideanSpace ℂ B →ₗ[ℂ] EuclideanSpace ℂ B where
  toFun x := WithLp.toLp 2 fun b => if c b then x b else 0
  map_add' x y := by ext b; by_cases h : c b <;> simp [h]
  map_smul' r x := by ext b; by_cases h : c b <;> simp [h]

omit [Fintype B] in
lemma diag_apply (c : B → Prop) (x : EuclideanSpace ℂ B) (b : B) : diag c x b = if c b then x b else 0 := rfl

lemma diag_proj (c : B → Prop) : IsProj (diag c) where
  idem x := by ext b; by_cases h : c b <;> simp [diag_apply, h]
  symm x y := by
    simp only [PiLp.inner_apply, diag_apply]
    exact Finset.sum_congr rfl fun b _ => by by_cases h : c b <;> simp [h]

/-- a layer of w addresses meets a random set, each point lying in it with chance at most p -/
lemma diag_small (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (S : Ω → X → Prop) (p : ℝ) (hp : 0 ≤ p)
    (hS : ∀ x, ∑ ω, (if S ω x then μ ω else 0) ≤ p) (w : ℕ) (ad : B → Fin w → X)
    (φ : EuclideanSpace ℂ B) (hφ : ‖φ‖ ≤ 1) :
    ∑ ω, μ ω * ‖diag (fun b => ∃ i, S ω (ad b i)) φ‖ ^ 2 ≤ Real.sqrt (w * p) ^ 2 := by
  rw [Real.sq_sqrt (by positivity)]
  have n1 : ∑ b, ‖φ b‖ ^ 2 ≤ 1 := by
    rw [← EuclideanSpace.norm_sq_eq]; exact pow_le_one₀ (norm_nonneg _) hφ
  have t : ∀ ω b, μ ω * ‖diag (fun b => ∃ i, S ω (ad b i)) φ b‖ ^ 2 ≤
      (∑ i, if S ω (ad b i) then μ ω else 0) * ‖φ b‖ ^ 2 := by
    intro ω b
    have nn : ∀ i, 0 ≤ (if S ω (ad b i) then μ ω else 0) := fun i => by split_ifs; exact hμ ω; exact le_rfl
    rw [diag_apply]
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := Finset.single_le_sum (f := fun i => if S ω (ad b i) then μ ω else 0) (fun i _ => nn i) (Finset.mem_univ i)
      simpa [hi] using this
    · simp only [norm_zero]
      have := Finset.sum_nonneg (s := Finset.univ) fun i _ => nn i
      have h2 := mul_nonneg this (sq_nonneg ‖φ b‖)
      simpa using h2
  calc _ = ∑ ω, ∑ b, μ ω * ‖diag (fun b => ∃ i, S ω (ad b i)) φ b‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    _ ≤ ∑ ω, ∑ b, (∑ i, if S ω (ad b i) then μ ω else 0) * ‖φ b‖ ^ 2 :=
        Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun b _ => t ω b
    _ = ∑ b, (∑ i, ∑ ω, if S ω (ad b i) then μ ω else 0) * ‖φ b‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, Finset.sum_comm]
    _ ≤ ∑ b, (w * p) * ‖φ b‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc _ ≤ ∑ _i : Fin w, p := Finset.sum_le_sum fun i _ => hS _
          _ = _ := by simp
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) n1

/-- Basis states b name the addresses ad t b i of layer t; K ω t (the oracle G undone by H)
fixes every vector supported where no address lies in S ω. -/
theorem reprogram_bound_oracle (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (h1 : ∑ ω, μ ω = 1) (S : Ω → X → Prop) (p : ℝ) (hp : 0 ≤ p)
    (hS : ∀ x, ∑ ω, (if S ω x then μ ω else 0) ≤ p) (w : ℕ → ℕ) (ad : ∀ t, B → Fin (w t) → X)
    (W : ℕ → EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B) (K : Ω → ℕ → EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (hK : ∀ ω t x, (∀ b, (∃ i, S ω (ad t b i)) → x b = 0) → K ω t x = x)
    (ψ : EuclideanSpace ℂ B) (hψ : ‖ψ‖ ≤ 1) (d : ℕ) (out : B → Prop) :
    |∑ ω, μ ω * ‖diag out (runG W (K ω) ψ d)‖ ^ 2 - ‖diag out (runH W ψ d)‖ ^ 2| ≤
      4 * (d * (∑ t ∈ range d, (w t : ℝ)) * p) := by
  have := mean_close μ hμ h1 W K (fun ω t => diag fun b => ∃ i, S ω (ad t b i)) (fun ω t => diag_proj _)
    (fun ω t x hx => hK ω t x fun b hb => by
      have := congrArg (fun v : EuclideanSpace ℂ B => v b) hx
      simpa [diag_apply, hb] using this)
    (fun t => Real.sqrt (w t * p)) (fun t => Real.sqrt_nonneg _)
    (fun t φ hφ => diag_small μ hμ S p hp hS (w t) (ad t) φ hφ) ψ hψ d _ (diag_proj out)
  linarith [widths w p hp d]

/-- the unitary of a permutation of the basis -/
noncomputable def perm (σ : Equiv.Perm B) : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ

lemma perm_apply (σ : Equiv.Perm B) (x : EuclideanSpace ℂ B) (b : B) : perm σ x b = x (σ.symm b) := by
  simp [perm, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- a query algorithm run on the function f: layer t permutes the basis by O f t, then applies U t -/
noncomputable def run {Y : Type*} (O : (X → Y) → ℕ → Equiv.Perm B) (U : ℕ → EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (ψ : EuclideanSpace ℂ B) (f : X → Y) : ℕ → EuclideanSpace ℂ B
  | 0 => ψ
  | t + 1 => U t (perm (O f t) (run O U ψ f t))

/-- For fixed H and start vector ψ: layer t reads the function at the w t addresses ad t b only; G ω = H off S ω;
each point lies in S with chance at most p. The chances of the output differ by at most 4 d Q p. -/
theorem reprogram_bound_run {Y : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (h1 : ∑ ω, μ ω = 1) (S : Ω → X → Prop) (p : ℝ) (hp : 0 ≤ p)
    (hS : ∀ x, ∑ ω, (if S ω x then μ ω else 0) ≤ p) (H : X → Y) (G : Ω → X → Y) (hG : ∀ ω x, ¬ S ω x → G ω x = H x)
    (w : ℕ → ℕ) (ad : ∀ t, B → Fin (w t) → X) (O : (X → Y) → ℕ → Equiv.Perm B)
    (hO : ∀ f g t b, (∀ i, f (ad t b i) = g (ad t b i)) → O f t b = O g t b)
    (U : ℕ → EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B) (ψ : EuclideanSpace ℂ B) (hψ : ‖ψ‖ ≤ 1) (d : ℕ) (out : B → Prop) :
    |∑ ω, μ ω * ‖diag out (run O U ψ (G ω) d)‖ ^ 2 - ‖diag out (run O U ψ H d)‖ ^ 2| ≤
      4 * (d * (∑ t ∈ range d, (w t : ℝ)) * p) := by
  let W : ℕ → EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B := fun t => (perm (O H t)).trans (U t)
  let K : Ω → ℕ → EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B :=
    fun ω t => ((perm (O (G ω) t)).trans (perm (O H t)).symm).toLinearIsometry
  have rH : ∀ t, run O U ψ H t = runH W ψ t := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => simp [run, runH, ih, W]
  have rG : ∀ ω t, run O U ψ (G ω) t = runG W (K ω) ψ t := by
    intro ω t; induction t with
    | zero => rfl
    | succ t ih => simp [run, runG, ih, W, K]
  simp only [rH, rG]
  refine reprogram_bound_oracle μ hμ h1 S p hp hS w ad W K ?_ ψ hψ d out
  intro ω t x hx
  have eqo : ∀ b, ¬ (∃ i, S ω (ad t b i)) → O (G ω) t b = O H t b := fun b hb =>
    hO _ _ t b fun i => hG ω _ fun hi => hb ⟨i, hi⟩
  have : perm (O (G ω) t) x = perm (O H t) x := by
    ext c
    rw [perm_apply, perm_apply]
    by_cases h1 : ∃ i, S ω (ad t ((O (G ω) t).symm c) i)
    · by_cases h2 : ∃ i, S ω (ad t ((O H t).symm c) i)
      · rw [hx _ h1, hx _ h2]
      · have := eqo _ h2
        rw [Equiv.apply_symm_apply] at this
        rw [← this, Equiv.symm_apply_apply, this]
    · have := eqo _ h1
      rw [Equiv.apply_symm_apply] at this
      conv_rhs => rw [this, Equiv.symm_apply_apply]
  simp [K, this]

/-- the standard oracle |x, y, z> -> |x, y + f x, z> -/
def stdO {Y Z : Type*} [AddCommGroup Y] (f : X → Y) : Equiv.Perm (X × Y × Z) where
  toFun b := (b.1, b.2.1 + f b.1, b.2.2)
  invFun b := (b.1, b.2.1 - f b.1, b.2.2)
  left_inv b := by simp
  right_inv b := by simp

/-- reprogram_bound_run for d sequential queries to the standard oracle: 4 d^2 p. -/
theorem reprogram_bound_std {Y Z : Type*} [AddCommGroup Y] [Fintype X] [Fintype Y] [Fintype Z]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (h1 : ∑ ω, μ ω = 1) (S : Ω → X → Prop) (p : ℝ) (hp : 0 ≤ p)
    (hS : ∀ x, ∑ ω, (if S ω x then μ ω else 0) ≤ p) (H : X → Y) (G : Ω → X → Y) (hG : ∀ ω x, ¬ S ω x → G ω x = H x)
    (U : ℕ → EuclideanSpace ℂ (X × Y × Z) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (X × Y × Z)) (ψ : EuclideanSpace ℂ (X × Y × Z))
    (hψ : ‖ψ‖ ≤ 1) (d : ℕ) (out : X × Y × Z → Prop) :
    |∑ ω, μ ω * ‖diag out (run (fun f _ => stdO f) U ψ (G ω) d)‖ ^ 2 - ‖diag out (run (fun f _ => stdO f) U ψ H d)‖ ^ 2| ≤
      4 * (d ^ 2 * p) := by
  have := reprogram_bound_run μ hμ h1 S p hp hS H G hG (fun _ => 1) (fun _ b _ => b.1) (fun f _ => stdO f)
    (fun f g _ b h => by simp [stdO, h 0]) U ψ hψ d out
  simpa [sq] using this

/-- The constant 4 is sharp, and needs a query in superposition. One of N points is marked, so p = 1/N; H is 0 and G is 1 at the
mark. A run with one query to the standard oracle tells them apart with advantage 4p(1 - p). -/
theorem reprogram_tight [Fintype X] [Nonempty X] :
    ∃ (U : ℕ → EuclideanSpace ℂ (X × ZMod 2 × Unit) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (X × ZMod 2 × Unit)) (ψ : _) (out : _ → Prop), ‖ψ‖ = 1 ∧
      ‖diag out (run (fun f _ => stdO f) U ψ 0 1)‖ ^ 2
        - ∑ ω : X, (Fintype.card X : ℝ)⁻¹ * ‖diag out (run (fun f _ => stdO f) U ψ (Pi.single ω 1) 1)‖ ^ 2
      = 4 * (Fintype.card X : ℝ)⁻¹ * (1 - (Fintype.card X : ℝ)⁻¹) := by
  set N : ℝ := (Fintype.card X : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set c : ℝ := √(2 * N)⁻¹
  have cc : c * c = (2 * N)⁻¹ := Real.mul_self_sqrt (by positivity)
  let sg : ZMod 2 → ℝ := fun y => if y = 0 then 1 else -1
  let ψ : EuclideanSpace ℂ (X × ZMod 2 × Unit) := WithLp.toLp 2 fun b => ((c * sg b.2.1 : ℝ) : ℂ)
  have z2 : ∀ g : ZMod 2 → ℝ, ∑ y, g y = g 0 + g 1 := fun g => Fin.sum_univ_two g
  have ov : ∀ f : X → ZMod 2, ⟪ψ, perm (stdO f) ψ⟫_ℂ = ((N⁻¹ * ∑ x, sg (f x) : ℝ) : ℂ) := by
    intro f
    have : ∀ x, ∑ y, c * sg (y - f x) * (c * sg y) = N⁻¹ * sg (f x) := by
      intro x
      have h : ∀ a : ZMod 2, sg (0 - a) * sg 0 = sg a ∧ sg (1 - a) * sg 1 = sg a := by
        intro a
        have m : (0 : ZMod 2) - 1 = 1 := by decide
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;> simp [sg, m]
      rw [z2]
      calc _ = c * c * (sg (0 - f x) * sg 0) + c * c * (sg (1 - f x) * sg 1) := by ring
        _ = _ := by rw [(h _).1, (h _).2, cc]; field_simp; ring
    simp only [PiLp.inner_apply, perm_apply, stdO, Equiv.coe_fn_symm_mk, ψ, RCLike.inner_apply, Complex.conj_ofReal,
      Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, ← Complex.ofReal_mul, ← Complex.ofReal_sum, this,
      Finset.mul_sum]
  have o0 : ⟪ψ, perm (stdO (0 : X → ZMod 2)) ψ⟫_ℂ = 1 := by
    rw [ov]; simp [sg, ← hN, N0.ne']
  have n1 : ‖ψ‖ = 1 := by
    have e : perm (stdO (0 : X → ZMod 2)) ψ = ψ := by ext b; simp [perm_apply, stdO]
    rw [e, inner_self_eq_norm_sq_to_K] at o0
    have : ‖ψ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using o0)
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using this)
  let i0 : X × ZMod 2 × Unit := (Classical.arbitrary X, 0, ())
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (ι := X × ZMod 2 × Unit)
    (by simp) (v := fun _ => ψ) (s := {i0}) ⟨fun _ => n1, Subsingleton.pairwise⟩
  have rd : ∀ f : X → ZMod 2, ‖diag (· = i0) (run (fun f _ => stdO f) (fun _ => b.repr) ψ f 1)‖ ^ 2
      = ‖⟪ψ, perm (stdO f) ψ⟫_ℂ‖ ^ 2 := by
    intro f
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i0 (fun j _ h => by simp [diag_apply, h]) (by simp)]
    simp [diag_apply, run, b.repr_apply_apply, hb i0 rfl]
  refine ⟨fun _ => b.repr, ψ, (· = i0), n1, ?_⟩
  have sm : ∀ ω : X, ∑ x, sg ((Pi.single ω 1 : X → ZMod 2) x) = N - 2 := by
    intro ω
    have : ∀ x, sg ((Pi.single ω 1 : X → ZMod 2) x) = 1 - if x = ω then 2 else 0 := by
      intro x; by_cases h : x = ω
      · subst h; simp [sg]; norm_num
      · simp [sg, h]
    simp [this, hN]
  simp only [rd, o0, ov, sm, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
  simp [sg, ← hN]
  field_simp; ring
end concrete

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- One release: an isometry U and a contraction U' that agree on im P move an overlap by at most
2 |(1-P) psi| |(1-P) chi|. -/
theorem swap_step {P : E →ₗ[ℂ] E} (hP : IsProj P) (U : E →ₗᵢ[ℂ] F) (U' : E →ₗ[ℂ] F) (hc : ∀ x, ‖U' x‖ ≤ ‖x‖)
    (hag : ∀ x, U' (P x) = U (P x)) (ψ χ : E) :
    ‖⟪U ψ, U' χ⟫_ℂ - ⟪ψ, χ⟫_ℂ‖ ≤ 2 * (‖ψ - P ψ‖ * ‖χ - P χ‖) := by
  set r := χ - P χ with hr
  have Pr : P r = 0 := by rw [hr, map_sub, hP.idem, sub_self]
  have orth : ∀ x, ⟪P x, r⟫_ℂ = 0 := fun x => by rw [hP.symm, Pr, inner_zero_right]
  -- a contraction that is isometric on im P keeps its orthogonal complement
  have z : ⟪U (P ψ), U' r⟫_ℂ = 0 := by
    by_contra hne
    set c := ⟪U (P ψ), U' r⟫_ℂ with hcdef
    have cpos : 0 < ‖c‖ ^ 2 := by positivity
    have all : ∀ s : ℝ, 2 * s * ‖c‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      intro s
      have h1 := hc (P (((s : ℂ) * c) • ψ) + r)
      rw [map_add, hag] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [nsq_add, nsq_add, orth, U.norm_map, map_smul, map_smul, inner_smul_left, ← hcdef] at h2
      have e : ((starRingEnd ℂ) ((s : ℂ) * c) * c).re = s * ‖c‖ ^ 2 := by
        rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [e] at h2
      simp only [Complex.zero_re] at h2
      nlinarith [sq_nonneg ‖U' r‖]
    have := all ((‖r‖ ^ 2 + 1) / (2 * ‖c‖ ^ 2))
    have e : 2 * ((‖r‖ ^ 2 + 1) / (2 * ‖c‖ ^ 2)) * ‖c‖ ^ 2 = ‖r‖ ^ 2 + 1 := by field_simp
    linarith
  have hχ : χ = P χ + r := by rw [hr]; abel
  have e1 : ⟪U ψ, U' χ⟫_ℂ - ⟪ψ, χ⟫_ℂ = ⟪U (ψ - P ψ), U' r⟫_ℂ - ⟪ψ - P ψ, r⟫_ℂ := by
    have a1 : ⟪U ψ, U' χ⟫_ℂ = ⟪ψ, P χ⟫_ℂ + ⟪U ψ, U' r⟫_ℂ := by
      conv_lhs => rw [hχ, map_add, hag, inner_add_right, U.inner_map_map]
    have a2 : ⟪ψ, χ⟫_ℂ = ⟪ψ, P χ⟫_ℂ + ⟪ψ, r⟫_ℂ := by
      conv_lhs => rw [hχ, inner_add_right]
    rw [a1, a2, U.map_sub, inner_sub_left, inner_sub_left, z, orth]; ring
  rw [e1]
  calc _ ≤ ‖⟪U (ψ - P ψ), U' r⟫_ℂ‖ + ‖⟪ψ - P ψ, r⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖U (ψ - P ψ)‖ * ‖U' r‖ + ‖ψ - P ψ‖ * ‖r‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖ψ - P ψ‖ * ‖r‖ + ‖ψ - P ψ‖ * ‖r‖ := by
        rw [U.norm_map]; exact add_le_add (mul_le_mul_of_nonneg_left (hc r) (norm_nonneg _)) le_rfl
    _ = _ := by ring

lemma gap_le {Q : E →ₗ[ℂ] E} (hQ : IsProj Q) (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (‖Q a‖ ^ 2 - ‖Q b‖ ^ 2) ^ 2 ≤ 2 * (1 - (⟪a, b⟫_ℂ).re) := by
  have n1 : ‖a - b‖ ^ 2 = 2 * (1 - (⟪a, b⟫_ℂ).re) := by
    have := norm_sub_sq (𝕜 := ℂ) a b
    rw [ha, hb] at this; simp only [RCLike.re_to_complex] at this; linarith
  have sq : ∀ x : E, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x => by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
  have sy : ∀ x y : E, (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := fun x y => by
    simpa using inner_re_symm (𝕜 := ℂ) x y
  have e : (⟪Q (a + b) + (Q (a + b) - (a + b)), a - b⟫_ℂ).re = 2 * (‖Q a‖ ^ 2 - ‖Q b‖ ^ 2) := by
    have q1 : (⟪Q a, a⟫_ℂ).re = ‖Q a‖ ^ 2 := by rw [← hQ.inner_self, sq]
    have q2 : (⟪Q b, b⟫_ℂ).re = ‖Q b‖ ^ 2 := by rw [← hQ.inner_self, sq]
    have q3 : (⟪Q a, b⟫_ℂ).re = (⟪Q b, a⟫_ℂ).re := by rw [hQ.symm, sy]
    have q4 := sy a b
    have q5 := sq a
    have q6 := sq b
    rw [ha] at q5; rw [hb] at q6
    simp only [map_add, inner_add_left, inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
    linarith
  have b1 : |(⟪Q (a + b) + (Q (a + b) - (a + b)), a - b⟫_ℂ).re| ≤ 2 * ‖a - b‖ := by
    calc _ ≤ ‖⟪Q (a + b) + (Q (a + b) - (a + b)), a - b⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Q (a + b) + (Q (a + b) - (a + b))‖ * ‖a - b‖ := norm_inner_le_norm _ _
      _ ≤ 2 * ‖a - b‖ := by
        rw [refl_norm hQ]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith [norm_add_le a b]
  rw [e, abs_le] at b1
  rw [← n1]
  exact sq_le_sq' (by linarith [b1.1]) (by linarith [b1.2])

/-- a run by isometries -/
def runI (U : ℕ → E →ₗᵢ[ℂ] E) (ψ : E) : ℕ → E
  | 0 => ψ
  | t + 1 => U t (runI U ψ t)

lemma runI_norm (U : ℕ → E →ₗᵢ[ℂ] E) (ψ : E) (t : ℕ) : ‖runI U ψ t‖ = ‖ψ‖ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runI, ih]

/-- All releases. World 0 runs U, world 1 runs V. R: all unused cells are uniform; U keeps it.
On im (P t) and im R the steps agree (P t = 1 for common steps); V never restores an unused cell spoilt earlier.
Then output chances differ by at most the root of 2 sum_t (|(1-P t) u_t|^2 + |(1-P t) v_t|^2), u_t and v_t the states of the U and V runs at step t < n. -/
theorem swap_all (U V : ℕ → E →ₗᵢ[ℂ] E) (P : ℕ → E →ₗ[ℂ] E) (R : E →ₗ[ℂ] E) (hP : ∀ t, IsProj (P t)) (hR : IsProj R)
    (hc : ∀ t x, P t (R x) = R (P t x)) (hU : ∀ t x, R (U t (R x)) = U t (R x))
    (hag : ∀ t x, V t (P t (R x)) = U t (P t (R x))) (ψ : E) (hψ : ‖ψ‖ = 1) (h0 : R ψ = ψ)
    (n : ℕ) (hV : ∀ t < n, R (V t (runI V ψ t - R (runI V ψ t))) = 0) (Q : E →ₗ[ℂ] E) (hQ : IsProj Q) :
    (‖Q (runI U ψ n)‖ ^ 2 - ‖Q (runI V ψ n)‖ ^ 2) ^ 2 ≤
      2 * ∑ t ∈ range n, (‖runI U ψ t - P t (runI U ψ t)‖ ^ 2 + ‖runI V ψ t - P t (runI V ψ t)‖ ^ 2) := by
  have Rψ : ∀ t, R (runI U ψ t) = runI U ψ t := by
    intro t; induction t with
    | zero => exact h0
    | succ t ih => have := hU t (runI U ψ t); rw [ih] at this; exact this
  have key : 1 - (⟪runI U ψ n, R (runI V ψ n)⟫_ℂ).re ≤
      ∑ t ∈ range n, (‖runI U ψ t - P t (runI U ψ t)‖ ^ 2 + ‖runI V ψ t - P t (runI V ψ t)‖ ^ 2) := by
    induction n with
    | zero =>
      have : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ψ
      simp only [runI, h0, this, hψ, Finset.range_zero, Finset.sum_empty]; norm_num
    | succ n ih =>
      have ih := ih fun t ht => hV t (by omega)
      have pr : IsProj ((P n).comp R) :=
        ⟨fun x => by simp only [LinearMap.comp_apply]; rw [← hc, hR.idem, (hP n).idem],
         fun x y => by simp only [LinearMap.comp_apply]; rw [(hP n).symm, hR.symm, hc]⟩
      have st := swap_step pr (U n) (R.comp (V n).toLinearMap)
        (fun x => by simpa using (hR.norm_le (V n x)))
        (fun x => by
          simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
          rw [hag, hc, hU])
        (runI U ψ n) (R (runI V ψ n))
      simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap] at st
      have e1 : R (V n (R (runI V ψ n))) = R (runI V ψ (n + 1)) := by
        have := hV n (by omega)
        rw [map_sub, map_sub, sub_eq_zero] at this
        exact this.symm
      have e2 : ‖R (runI V ψ n) - P n (R (R (runI V ψ n)))‖ ≤ ‖runI V ψ n - P n (runI V ψ n)‖ := by
        rw [hR.idem, hc, ← map_sub]; exact hR.norm_le _
      rw [e1, Rψ] at st
      have e3 := (Complex.abs_re_le_norm _).trans st
      rw [Complex.sub_re, abs_le] at e3
      rw [Finset.sum_range_succ]
      have m := mul_le_mul_of_nonneg_left e2 (norm_nonneg (runI U ψ n - P n (runI U ψ n)))
      have : runI U ψ (n + 1) = U n (runI U ψ n) := rfl
      rw [this]
      nlinarith [e3.1, sq_nonneg (‖runI U ψ n - P n (runI U ψ n)‖ - ‖runI V ψ n - P n (runI V ψ n)‖)]
  have g := gap_le hQ (runI U ψ n) (runI V ψ n) (by rw [runI_norm, hψ]) (by rw [runI_norm, hψ])
  rw [← hR.symm, Rψ] at key
  linarith

end ReprogramBounds
#print axioms ReprogramBounds.swap_all
#print axioms ReprogramBounds.mean_close
#print axioms ReprogramBounds.reprogram_bound_oracle
#print axioms ReprogramBounds.reprogram_bound_run
#print axioms ReprogramBounds.reprogram_bound_std
#print axioms ReprogramBounds.swap_step
#print axioms ReprogramBounds.reprogram_tight
