import Graupel.Proof.BindBasis
import Graupel.Proof.BindFrame
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range Module

theorem norm_nonneg' (v : Coefficients) : 0 ≤ norm v := Real.sqrt_nonneg _
theorem abs_le_norm (v : Coefficients) (k : Fin 15360) : |(v k : ℝ)| ≤ norm v :=
  Real.abs_le_sqrt (single_le_sum (f := fun k => (v k : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k))

theorem det_eq (a : RingOk) : ((LinearMap.det (LinearMap.mulLeft ℤ a) : ℤ) : ℂ) = ∏ σ : RingOk →+* ℂ, σ a := by
  let e : Fin 15360 ≃ (RingOk →+* ℂ) := (Fintype.equivFinOfCardEq card_embeddings).symm
  let F : Matrix (Fin 15360) (Fin 15360) ℂ := Matrix.of fun j k => e j (RingOk.basis k)
  let M := LinearMap.toMatrix RingOk.bas RingOk.bas (LinearMap.mulLeft ℤ a)
  have hF : F.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hFv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := ((frame_basis v).1.trans (e.sum_comp _).ge).trans (le_of_eq (sum_eq_zero fun j _ => by
      rw [show ∑ i, e j (RingOk.basis i) * v i = 0 from congrFun hFv j, norm_zero, zero_pow two_ne_zero]))
    have h2 : ∑ i, ‖v i‖ ^ 2 = 0 := le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    exact hv (funext fun i => by simpa using (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 i (mem_univ i))
  have hM : F * M.map (Int.castRingHom ℂ) = Matrix.diagonal (fun j => e j a) * F := by
    ext j k
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have := congrArg (e j) (RingOk.bas.sum_repr (a * RingOk.basis k))
    rw [map_mul (e j), map_sum] at this
    refine Eq.trans (sum_congr rfl fun i _ => ?_) this
    rw [map_zsmul, zsmul_eq_mul, mul_comm, RingOk.bas_apply, Matrix.map_apply,
      show M i k = RingOk.bas.repr (a * RingOk.basis k) i by rw [← RingOk.bas_apply]; exact LinearMap.toMatrix_apply ..]
    rfl
  have := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm, mul_left_inj' hF, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, LinearMap.det_toMatrix, e.prod_comp fun σ => σ a] at this
  exact this
instance : Module.Free ℤ RingOk := Module.Free.of_basis RingOk.bas
instance : Module.Finite ℤ RingOk := Module.Finite.of_basis RingOk.bas
theorem card_quot {a : RingOk} (ha : a ≠ 0) :
    Nat.card (RingOk ⧸ LinearMap.range (LinearMap.mulLeft ℤ a)) = (LinearMap.det (LinearMap.mulLeft ℤ a)).natAbs :=
  (Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective (LinearMap.mulLeft ℤ a) (mul_right_injective₀ ha))).symm
theorem prod_le_pow {ι : Type} [Fintype ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) {c : ℝ} (hc : 0 < c)
    (h : ∑ i, z i ≤ Fintype.card ι * c) : ∏ i, z i ≤ c ^ Fintype.card ι := by
  calc ∏ i, z i ≤ ∏ i, c * Real.exp (z i / c - 1) := prod_le_prod₀ (fun i _ => hz i) fun i _ => by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z i / c - 1)) hc.le
        rwa [sub_add_cancel, mul_div_cancel₀ _ hc.ne'] at this
    _ = c ^ Fintype.card ι * Real.exp ((∑ i, z i) / c - Fintype.card ι) := by
        rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, sum_sub_distrib, sum_const, card_univ, sum_div,
          nsmul_eq_mul, mul_one]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by rw [sub_nonpos, div_le_iff₀ hc]; exact h))
theorem prod_le (v : Coefficients) {M : ℕ} (hM : 0 < M) (h : ∀ k, |v k| ≤ M) :
    ‖∏ σ : RingOk →+* ℂ, σ (RingOk.element v)‖ ≤ (16 * √77 * M) ^ 15360 := by
  have h1 : norm v ^ 2 ≤ 15360 * M ^ 2 := by
    rw [norm_sq]
    calc _ ≤ ∑ _k : Fin 15360, (M : ℝ) ^ 2 := sum_le_sum fun k _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast h k) 2
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have h2 := prod_le_pow (fun σ : RingOk →+* ℂ => ‖σ (RingOk.element v)‖ ^ 2) (fun _ => sq_nonneg _) (c := (16 * √77 * M) ^ 2)
    (by positivity) (by
      simp only [card_embeddings, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 77 by norm_num)]
      have := (frame_elt v).2
      push_cast; linarith)
  rw [card_embeddings, prod_pow, ← pow_mul, mul_comm 2, pow_mul, ← norm_prod] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
theorem card_le_det (I : Ideal RingOk) {a : RingOk} (ha : a ≠ 0) (hI : a ∈ I) :
    Finite (RingOk ⧸ I) ∧ Nat.card (RingOk ⧸ I) ≤ (LinearMap.det (LinearMap.mulLeft ℤ a)).natAbs := by
  have hfin : Finite (RingOk ⧸ LinearMap.range (LinearMap.mulLeft ℤ a)) := Nat.finite_of_card_ne_zero (by
    rw [card_quot ha, Int.natAbs_ne_zero, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    exact mul_right_injective₀ ha)
  let f := (LinearMap.range (LinearMap.mulLeft ℤ a)).liftQ (Ideal.Quotient.mkₐ ℤ I).toLinearMap (by
    rintro _ ⟨y, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right y hI))
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact ⟨Finite.of_surjective f hf, card_quot ha ▸ Nat.card_le_card_of_surjective f hf⟩
theorem gapAt : GapAt (16 * √77) := by
  intro I v M hv hI hM
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h0 => hv (funext fun k => by simpa [h0] using hM k)
  have h1 := card_le_det I (fun h => hv (RingOk.element_bijective.1 (h.trans elt_zero.symm))) hI
  have h2 := prod_le v hM0 hM
  rw [← det_eq, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at h2
  exact ⟨h1.1, (Nat.cast_le.2 h1.2).trans h2⟩
theorem kappa_le : 16 * √77 ≤ (140.4 : ℝ) := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

end Graupel.Proof.Bind
