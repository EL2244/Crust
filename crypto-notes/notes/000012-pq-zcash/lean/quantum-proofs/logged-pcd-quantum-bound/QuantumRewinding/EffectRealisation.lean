import QuantumRewinding.Dephase
/-! Every effect is realised; so Test and Dephase exist.  The map S of the rate step is a contraction.  The trace character.  Call counts. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Every effect has the form ι†Yι with an isometry ι and a projector Y. -/
theorem realise {X : E →ₗ[ℂ] E} (hX : Pos X) (h1 : X ≼ 1) :
    ∃ (ι : E →ₗ[ℂ] Reg Bool E) (Y : Reg Bool E →ₗ[ℂ] Reg Bool E), ι† ∘ₗ ι = 1 ∧ Proj Y ∧ ι† ∘ₗ Y ∘ₗ ι = X := by
  obtain ⟨Ga, ha⟩ := exists_fn hX.sym fun σ => ((√σ : ℝ) : ℂ)
  obtain ⟨Gb, hb⟩ := exists_fn hX.sym fun σ => ((√(1 - σ) : ℝ) : ℂ)
  have l0 : ∀ i, 0 ≤ el hX.sym i := fun i => by rw [el_eq]; exact hX.nonneg _
  have l1 : ∀ i, 0 ≤ 1 - el hX.sym i := fun i => by
    have := h1 (eb hX.sym i)
    rw [ev_one, eb_norm, ← el_eq] at this; linarith
  have na : ∀ x, ‖Ga x‖ ^ 2 = ev X x := fun x => by
    rw [ha.norm hX.sym, IsFn.ev hX.sym (g := fun σ => σ) isFn_self]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (l0 _)]
  have nb : ∀ x, ‖Gb x‖ ^ 2 = ‖x‖ ^ 2 - ev X x := fun x => by
    rw [hb.norm hX.sym, IsFn.ev hX.sym (g := fun σ => σ) isFn_self, ← sum_co hX.sym, ← Finset.sum_sub_distrib]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (l1 _), sub_mul, one_mul]
  have hY : Proj (blk fun b : Bool => if b then (1 : E →ₗ[ℂ] E) else 0) := blk_proj fun b => Proj.one.ite _
  refine ⟨col fun b => if b then Ga else Gb, _, gram_eq Proj.one fun x => ?_, hY,
    eq_of_ev (X_pos hY).sym hX.sym fun x => ?_⟩
  · rw [col_norm]; simp [na, nb]
  · rw [ev_conj, ev_blk]; simp [na]

/-- Dephase exists for every X with 1/4 ≼ X ≼ 3/4. -/
theorem exists_deph {X : E →ₗ[ℂ] E} (hX : X.IsSymmetric)
    (h : ∀ x, 1 / 4 * ‖x‖ ^ 2 ≤ ev X x ∧ ev X x ≤ 3 / 4 * ‖x‖ ^ 2) {n : ℕ} (hn : 2 ≤ n) (C : ℕ) :
    ∃ (ι : E →ₗ[ℂ] Reg Bool E) (Y : Reg Bool E →ₗ[ℂ] Reg Bool E),
      Deph X ((3 / 4) ^ C) (Real.pi / (2 * n)) (dephase ι Y n C) := by
  obtain ⟨ι, Y, a, b, c⟩ := realise ⟨hX, fun x => le_trans (by positivity) (h x).1⟩ fun x => by
    rw [ev_one]; nlinarith [(h x).2, sq_nonneg ‖x‖]
  exact ⟨ι, Y, c ▸ dephase_spec a b hn C⟩

/-- Test exists for every effect. -/
theorem exists_test {X : E →ₗ[ℂ] E} (hX : Pos X) (h1 : X ≼ 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ι : E →ₗ[ℂ] Reg Bool E) (Y : Reg Bool E →ₗ[ℂ] Reg Bool E) (μ : ℝ) (n : ℕ), TestPar τ μ n ∧
      ∀ χ, ev (ridge τ X) χ ≤ ev (test ι Y μ n) χ ∧ ev (test ι Y μ n) χ ≤ 1.03 * ev (ridge τ X) χ := by
  obtain ⟨ι, Y, a, b, c⟩ := realise hX h1
  obtain ⟨μ, n, p1, p2, p3, p4⟩ := test_param hτ
  exact ⟨ι, Y, μ, n, ⟨p1, p2, p3, p4⟩, fun χ =>
    c ▸ test_bounds (piso_of a rfl) b hτ ⟨p1, p2, p3, p4⟩ χ (LinearMap.congr_fun a χ)⟩

/-- The effect of Test is at most 1. -/
theorem test_le_one {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : PIso ι) (hY : Proj Y) {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ)
    (χ : E) : ev (test ι Y μ n) χ ≤ ‖χ‖ ^ 2 := by
  rw [ev_test]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hι.le χ)
  have N0 : 0 ≤ ∑ j ∈ range n, μ ^ j := by positivity
  have u : ∀ j, ‖(Rot ι Y ^ j) (ι χ)‖ = ‖ι χ‖ := fun j =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (((rot_uni hι hY).pow j).norm _)
  rw [testK, LinearMap.smul_apply, LinearMap.sum_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simp only [LinearMap.smul_apply, norm_smul, u, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hμ _),
    ← Finset.sum_mul]
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) inv_mul_le_one

theorem norm_of_ev {Δ : E →ₗ[ℂ] E} (hΔ : Δ.IsSymmetric) {L : ℝ} (h : ∀ x, |ev Δ x| ≤ L * ‖x‖ ^ 2) (x : E) :
    ‖Δ x‖ ^ 2 ≤ L ^ 2 * ‖x‖ ^ 2 := by
  rw [IsFn.norm hΔ isFn_self, ← sum_co hΔ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (co_nonneg _ _ _)
  have := h (eb hΔ i)
  rw [eb_norm, mul_one, ← el_eq] at this
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- S of the Rate step is a contraction, so SS† is an effect. -/
theorem rateS_contr {μ' s ν : ℝ} {J : E →ₗ[ℂ] F} {Θ : F →ₗ[ℂ] F} {Δ : E →ₗ[ℂ] E} (hν : 0 ≤ ν)
    (m0 : 0 ≤ μ') (m1 : μ' ≤ 1 / 7) (s0 : 0 ≤ s) (s1 : s ≤ 1) (hJ : ∀ x, ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) (hΘ : Proj Θ)
    (hΔ : Δ.IsSymmetric) (h : ∀ x, |ev Δ x| ≤ (ν + 2 + 1 / 7) * ‖x‖ ^ 2) (ξ : Pr F E) :
    ‖rateS (μ' * s) μ' (ν + 3) J Θ Δ ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have nξ : ‖ξ‖ ^ 2 = ‖ξ.fst‖ ^ 2 + ‖ξ.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have adj : ∀ y, ‖J† y‖ ^ 2 ≤ ‖y‖ ^ 2 := fun y => by
    have a := two_re y (J (J† y)) one_pos
    rw [← adjoint_inner_left, nsq] at a
    linarith [hJ (J† y)]
  have a1 : ‖Θ (J ξ.snd)‖ ^ 2 ≤ ‖ξ.snd‖ ^ 2 := (hΘ.le _).trans (hJ _)
  have a2 : ‖J† (Θ ξ.fst)‖ ^ 2 ≤ ‖ξ.fst‖ ^ 2 := (adj _).trans (hΘ.le _)
  have a3 := norm_of_ev hΔ h ξ.snd
  have t := two_re ((μ' : ℂ) • J† (Θ ξ.fst)) (Δ ξ.snd) (c := 1 / (ν + 3)) (by positivity)
  have g : (μ' * s) ^ 2 ≤ 1 / 49 := by nlinarith [mul_nonneg m0 s0, mul_le_mul m1 s1 s0 (by norm_num : (0:ℝ) ≤ 1 / 7)]
  have g' : μ' ^ 2 ≤ 1 / 49 := by nlinarith
  rw [rateS_ap, nsmul, pr_norm, pr_norm, nsmul, nsmul, nsub, norm_neg, inner_neg_left, Complex.neg_re, nsmul, nξ,
    inv_pow, inv_mul_le_iff₀ (by positivity)]
  rw [nsmul, div_div_eq_mul_div, div_one] at t
  set x := ‖ξ.fst‖ ^ 2
  set y := ‖ξ.snd‖ ^ 2
  have x0 : 0 ≤ x := by positivity
  have y0 : 0 ≤ y := by positivity
  have b1 : (μ' * s) ^ 2 * x ≤ 1 / 49 * x := by gcongr
  have b2 : (μ' * s) ^ 2 * ‖Θ (J ξ.snd)‖ ^ 2 ≤ 1 / 49 * y := by gcongr
  have b3 : μ' ^ 2 * ‖J† (Θ ξ.fst)‖ ^ 2 ≤ 1 / 49 * x := by gcongr
  have b4 : μ' ^ 2 * ‖J† (Θ ξ.fst)‖ ^ 2 * (ν + 3) ≤ 1 / 49 * x * (ν + 3) := by gcongr
  have b5 : 1 / (ν + 3) * ‖Δ ξ.snd‖ ^ 2 ≤ (ν + 3) * y := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hν y0]
  nlinarith [mul_nonneg hν x0, mul_nonneg hν y0, mul_nonneg (mul_nonneg hν hν) x0]
theorem gram_le_one {S : F →ₗ[ℂ] E} (h : ∀ ξ, ‖S ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2) : S ∘ₗ S† ≼ 1 := fun y => by
  have a := two_re y (S (S† y)) one_pos
  rw [← adjoint_inner_left, nsq] at a
  rw [ev_gram, ev_one]; linarith [h (S† y)]

/-- The character x ↦ (−1)^tr(x) of a finite field of characteristic 2 is not trivial. -/
theorem trace_char (K : Type) [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] :
    ∃ ψ : AddChar K ℂ, (∀ x, ψ x = (-1) ^ (Algebra.trace (ZMod 2) K x).val) ∧ ψ ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(AddChar.zmodChar 2 (show (-1 : ℂ) ^ 2 = 1 by norm_num)).compAddMonoidHom
    (Algebra.trace (ZMod 2) K).toAddMonoidHom, fun x => rfl, fun h => ?_⟩
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 2) K 1
  have e : (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K x).val = 1 := congrArg (· x) (congrArg DFunLike.coe h)
  rw [hx, ZMod.val_one] at e
  norm_num at e

/-- Calls of Search: Cn rotations, C copies of Y and the last measurement. -/
theorem search_calls {C : ℕ} (hC : 1 ≤ C) {τ : ℝ} (hτ : 0 < τ) :
    ((C * ⌈√(2 / (C * τ))⌉₊ + C + 1 : ℕ) : ℝ) ≤ √(2 * C / τ) + 2 * C + 1 := by
  have c0 : (0 : ℝ) < C := by positivity
  have h := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 / (C * τ)))).le
  have e : √(2 * C / τ) = C * √(2 / (C * τ)) := by
    rw [show 2 * C / τ = (C : ℝ) ^ 2 * (2 / (C * τ)) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq c0.le]
  push_cast; nlinarith

end QuantumRewinding
