import Mathlib
import DiscreteGaussianTails
set_option linter.unusedSectionVars false

section
open Real Matrix
namespace LatticeThetaSums
variable {n : ℕ}
/-- Abstract form: dual minimum tied to the determinant (as for ideals); D0 = cap on √det. -/
theorem capped (hn : n ≠ 0) (Q : Matrix (Fin n) (Fin n) ℝ) (pd : Q.PosDef) (Δ γ D0 t β : ℝ) (Δ0 : 0 < Δ) (γ0 : 0 < γ) (d0 : 0 < D0)
    (hD : γ^n * (D0^2 * Δ) ≤ 1) (h : ∀ m, m ≠ 0 → 1 ≤ (re m ⬝ᵥ Q⁻¹ *ᵥ re m / n)^n * (Q.det * Δ)) (t0 : 0 < t) (t1 : t ≤ 1)
    (hβ : exp (-π * (1 - t) * (n * γ)) / √(t^n) ≤ β) (β1 : β < 1) (c) :
    th Q c ≤ 1 / (1 - β) / min √Q.det D0 ∧ (√Q.det ≤ D0 → 1 - β / (1 - β) ≤ √Q.det * th Q c) := by
  have n0 : (0:ℝ) < n := by positivity
  have sm : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef → (∀ m, m ≠ 0 → 1 ≤ (re m ⬝ᵥ Q⁻¹ *ᵥ re m / n)^n * (Q.det * Δ)) → √Q.det ≤ D0 →
      th Q⁻¹ 0 ≤ 1 / (1 - β) := fun Q pd h le => lam1 _ pd.inv t _ β t0 t1 (fun m hm => by
    have q := qnn _ pd.inv (re m)
    have l2 : Q.det ≤ D0^2 := (sqrt_le_iff.1 le).2
    rw [mul_comm, ← le_div_iff₀ n0]
    refine (pow_le_pow_iff_left₀ γ0.le (by positivity) hn).1 (le_of_mul_le_mul_right (hD.trans ((h m hm).trans ?_)) (by positivity))
    gcongr) hβ β1
  have dp := pd.det_pos
  refine ⟨?_, fun le => ?_⟩
  · rcases le_total √Q.det D0 with le | le
    · rw [min_eq_left le, le_div_iff₀ (sqrt_pos.2 dp), mul_comm]; exact (th_le Q pd c).trans (sm Q pd h le)
    · have l2 : D0^2 ≤ Q.det := (le_sqrt d0.le dp.le).1 le
      obtain ⟨u, u0, hu⟩ : ∃ u : ℝ, 0 < u ∧ u^n = D0^2 / Q.det := ⟨_, by positivity, rpow_inv_natCast_pow (by positivity) hn⟩
      have u1 : u ≤ 1 := (pow_le_one_iff_of_nonneg u0.le hn).1 (by rw [hu, div_le_one dp]; exact l2)
      have dt : √(u • Q).det = D0 := by rw [det_smul, Fintype.card_fin, hu, div_mul_cancel₀ _ dp.ne', sqrt_sq d0.le]
      have a := (th_le _ (pd.smul u0) c).trans (sm _ (pd.smul u0) (fun m hm => (h m hm).trans (le_of_eq (by
        rw [inv_sm Q pd u u0, det_smul, Fintype.card_fin, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_pow, inv_pow]
        field_simp))) dt.le)
      have b := th_mono _ (pd.smul u0) u⁻¹ ((one_le_inv₀ u0).2 u1) c
      rw [smul_smul, inv_mul_cancel₀ u0.ne', one_smul] at b
      rw [min_eq_right le, le_div_iff₀ d0, mul_comm]; rw [dt] at a
      exact (mul_le_mul_of_nonneg_left b d0.le).trans a
  · have := (abs_le.1 (smoothL Q pd c)).1
    have := sm Q pd h le
    have e : 1 / (1 - β) = 1 + β / (1 - β) := by have : 1 - β ≠ 0 := by linarith
                                                 field_simp; ring
    linarith

theorem herm (hn : n ≠ 0) (Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℂ) (h : Fin n → ℝ) (h0 : ∀ i, 0 < h i) (hB : B.det ≠ 0)
    (e : Q.map Complex.ofRealHom = B * diagonal (fun i => (h i : ℂ)) * Bᴴ) (Δ : ℝ) (Δ0 : 0 ≤ Δ)
    (d : ∀ (m : Fin n → ℤ) (x : Fin n → ℂ), m ≠ 0 → B *ᵥ x = (fun i => (m i : ℂ)) → 1 ≤ (∏ i, ‖x i‖^2) * (‖B.det‖^2 * Δ)) :
    Q.PosDef ∧ Q.det = (∏ i, h i) * ‖B.det‖^2 ∧ (∀ m, m ≠ 0 → 1 ≤ (re m ⬝ᵥ Q⁻¹ *ᵥ re m / n)^n * (Q.det * Δ)) ∧
      ∀ y : Fin n → ℝ, y ⬝ᵥ Q *ᵥ y = ∑ i, h i * ‖(Bᴴ *ᵥ fun j => (y j : ℂ)) i‖^2 := by
  have n0 : (0:ℝ) < n := by positivity
  have dt : Q.det = (∏ i, h i) * ‖B.det‖^2 := by
    have := congrArg det e
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul, det_mul, det_conjTranspose, det_diagonal, mul_right_comm,
      Complex.star_def, Complex.mul_conj', mul_comm] at this
    apply Complex.ofReal_injective; simpa using this
  have mv : ∀ y : Fin n → ℝ, (fun i => ((Q *ᵥ y) i : ℂ)) = B *ᵥ fun i => h i * (Bᴴ *ᵥ fun j => (y j : ℂ)) i := fun y => by
    have : (fun i => ((Q *ᵥ y) i : ℂ)) = Q.map Complex.ofRealHom *ᵥ fun j => (y j : ℂ) := by ext i; simp [mulVec, dotProduct]
    rw [this, e, ← mulVec_mulVec, ← mulVec_mulVec]; congr 1; ext i; rw [mulVec_diagonal]
  have qf : ∀ y : Fin n → ℝ, y ⬝ᵥ Q *ᵥ y = ∑ i, h i * ‖(Bᴴ *ᵥ fun j => (y j : ℂ)) i‖^2 := fun y => by
    apply Complex.ofReal_injective
    have : ((y ⬝ᵥ Q *ᵥ y : ℝ) : ℂ) = (fun j => (y j : ℂ)) ⬝ᵥ fun i => ((Q *ᵥ y) i : ℂ) := by simp [dotProduct]
    rw [this, mv, dotProduct_mulVec, dotProduct]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.conj_mul', mul_left_comm]; congr 2
    simp [vecMul, mulVec, dotProduct, mul_comm]
  have hp : 0 < ∏ i, h i := Finset.prod_pos fun i _ => h0 i
  have dp : 0 < Q.det := by rw [dt]; positivity
  have psd : Q.PosSemidef := posSemidef_iff_dotProduct_mulVec.2 ⟨by
      ext i j; apply Complex.ofReal_injective
      have a := congrFun (congrFun e i) j
      have b := congrArg (starRingEnd ℂ) (congrFun (congrFun e j) i)
      simp [mul_apply, diagonal] at a b
      exact b.trans ((Finset.sum_congr rfl fun _ _ => by ring).trans a.symm),
    fun y => by rw [star_trivial, qf]; exact Finset.sum_nonneg fun i _ => mul_nonneg (h0 i).le (sq_nonneg _)⟩
  have pd : Q.PosDef := psd.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 dp.ne'.isUnit)
  refine ⟨pd, dt, fun m hm => ?_, qf⟩
  set y := Q⁻¹ *ᵥ re m with hy
  have r : Q *ᵥ y = re m := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ dp.ne'.isUnit, one_mulVec]
  have a := d m _ hm ((mv y).symm.trans (by rw [r]; ext; simp [re]))
  rw [show re m ⬝ᵥ y = y ⬝ᵥ Q *ᵥ y by rw [r, dotProduct_comm], qf, dt]
  generalize (Bᴴ *ᵥ fun j => (y j : ℂ)) = u at *
  have p : ∀ i, 0 ≤ h i * ‖u i‖^2 := fun i => mul_nonneg (h0 i).le (sq_nonneg _)
  have am := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n => (n:ℝ)⁻¹) (fun i => h i * ‖u i‖^2)
    (fun _ _ => by positivity) (by simp [hn]) fun i _ => p i
  rw [Real.finsetProd_rpow _ _ fun i _ => p i, ← Finset.mul_sum, ← div_eq_inv_mul] at am
  have pp := Finset.prod_nonneg (s := Finset.univ) fun i _ => p i
  have am2 := pow_le_pow_left₀ (by positivity) am n
  rw [rpow_inv_natCast_pow pp hn] at am2
  refine a.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right am2 (by positivity)))
  rw [mul_assoc, ← mul_assoc _ (∏ i, h i), ← Finset.prod_mul_distrib]; congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]; ring
end LatticeThetaSums
end

section
open Real Matrix NumberField InfinitePlace Module
namespace LatticeThetaSums
variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
local notation "r" => Fintype.card (InfinitePlace K)
open Classical in
theorem nf (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (h : InfinitePlace K → ℝ) (h0 : ∀ w, 0 < h w) (z : InfinitePlace K → ℂ) :
    ∃ (Q : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ) (c : Fin (2 * r) → ℝ) (e : (Fin (2 * r) → ℤ) ≃ J), Q.PosDef ∧
      √Q.det = (∏ w, h w / 2) * Ideal.absNorm J * √|(discr K : ℝ)| ∧
      (∀ m, m ≠ 0 → 1 ≤ (re m ⬝ᵥ Q⁻¹ *ᵥ re m / (2 * r : ℕ))^(2 * r) * (Q.det * |(discr K : ℝ)|)) ∧
      ∀ v, ∑ w, h w * ‖z w + w.embedding ((e v : 𝓞 K) : K)‖^2 = (re v - c) ⬝ᵥ Q *ᵥ (re v - c) := by
  have cf : ∀ w : InfinitePlace K, (Finset.univ.filter fun φ : K →+* ℂ => mk φ = w).card = 2 := fun w => by
    rw [← IsTotallyComplex.mult_eq w]; convert card_filter_mk_eq w
  have cd : Fintype.card (K →+* ℂ) = 2 * r := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := InfinitePlace.mk) (t := Finset.univ) (by simp)]; simp [cf, mul_comm]
  let σ : Fin (2 * r) ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq cd).symm
  have sm : ∀ F : InfinitePlace K → ℝ, ∑ i, F (mk (σ i)) = ∑ w, 2 * F w := fun F => by
    rw [σ.sum_comp fun φ => F (mk φ), ← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk]; simp [cf]
  have pr : ∀ F : InfinitePlace K → ℝ, ∏ i, F (mk (σ i)) = (∏ w, F w)^2 := fun F => by
    rw [σ.prod_comp fun φ => F (mk φ), ← Finset.prod_fiberwise' Finset.univ InfinitePlace.mk]; simp [cf, Finset.prod_pow]
  let ω : Basis (Fin (2 * r)) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex (σ.trans (equivReindex K)).symm
  let b : Basis (Fin (2 * r)) ℤ J := Ideal.selfBasis ω J hJ
  let W : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := of fun i j => σ j (ω i : K)
  let B : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := of fun i j => σ j ((b i : 𝓞 K) : K)
  have dW : ‖W.det‖^2 = |(discr K : ℝ)| := by
    have : W = (basisMatrix K).submatrix σ σ := by ext i j; simp [W, ω, integralBasis_apply]
    rw [this, det_submatrix_equiv_self, ← norm_pow, ← discr_eq_basisMatrix_det_sq]; simp
  have dB : ‖B.det‖ = Ideal.absNorm J * ‖W.det‖ := by
    have : B = (Int.castRingHom ℂ).mapMatrix (ω.toMatrix ((↑) ∘ b))ᵀ * W := by
      ext i j
      have := congrArg (fun a : 𝓞 K => σ j (a : K)) (ω.sum_repr (b i : 𝓞 K)).symm
      simpa [B, W, mul_apply, Basis.toMatrix_apply] using this
    rw [this, det_mul, ← RingHom.map_det, det_transpose, norm_mul, ← Ideal.natAbs_det_basis_change ω J b, Basis.det_apply]; simp
  have D0 : 0 < |(discr K : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have N0 : (Ideal.absNorm J : ℝ) ≠ 0 := by exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hJ
  have hB : B.det ≠ 0 := by
    rw [← norm_ne_zero_iff, dB]; refine mul_ne_zero N0 fun c => ?_
    rw [c] at dW; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at dW; linarith
  have ex : ∀ (φ : K →+* ℂ) (a : J), φ ((a : 𝓞 K) : K) = ∑ i, (b.repr a i : ℂ) * φ ((b i : 𝓞 K) : K) := fun φ a => by
    conv_lhs => rw [← b.sum_repr a]
    simp [-Basis.sum_repr, -zsmul_eq_mul]; simp
  obtain ⟨pd, dt, du, qf⟩ := herm (by have := Fintype.card_pos (α := InfinitePlace K); omega)
    ((B * diagonal (fun i => ((h (mk (σ i)) / 2 : ℝ) : ℂ)) * Bᴴ).map Complex.re) B (fun i => h (mk (σ i)) / 2) (fun i => half_pos (h0 _)) hB
    (by
      ext i j
      refine Complex.conj_eq_iff_re.1 ?_
      simp only [mul_apply (N := Bᴴ), mul_diagonal, conjTranspose_apply, map_sum]; simp only [B, of_apply]
      refine Fintype.sum_equiv (σ.trans ((ComplexEmbedding.involutive_conjugate K).toPerm.trans σ.symm)) _ _ fun k => ?_
      simp [mk_conjugate_eq, map_ofNat]) _ D0.le
    (fun m x hm hx => by
      let l : J →ₗ[ℤ] ℤ := b.constr ℤ m
      have la : ∀ a : J, ∑ k, σ k ((a : 𝓞 K) : K) * x k = l a := fun a => by
        simp only [fun k => ex (σ k) a, Finset.sum_mul, l, Basis.constr_apply_fintype, Basis.equivFun_apply, smul_eq_mul]
        rw [Finset.sum_comm]; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← congrFun hx i]; simp only [mul_assoc, ← Finset.mul_sum]; rfl
      let N : Matrix (Fin (2 * r)) (Fin (2 * r)) ℤ := of fun i j => l (ω j • b i)
      have e : (Int.castRingHom ℂ).mapMatrix N = B * diagonal x * Wᵀ := by
        ext i j
        simp only [mul_apply (N := Wᵀ), mul_diagonal, transpose_apply]; simp only [B, W, of_apply]
        refine (la _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
        simp; ring
      have nz : N.det ≠ 0 := fun c => by
        obtain ⟨u, u0, hu⟩ := exists_mulVec_eq_zero_iff.2 c
        have β0 : ∑ j, u j • ω j ≠ 0 := fun c => u0 (funext (Fintype.linearIndependent_iff.1 ω.linearIndependent u c))
        have k1 : ∀ i, l ((∑ j, u j • ω j) • b i) = 0 := fun i => by
          rw [← show _ = (0:ℤ) from congrFun hu i]
          simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, mulVec, dotProduct, N, of_apply, smul_eq_mul, mul_comm]
        generalize ∑ j, u j • ω j = β at *
        have k2 : ∀ a, l (β • a) = 0 := fun a => by
          rw [← b.sum_repr a]; simp only [Finset.smul_sum, smul_comm β, map_sum, map_zsmul, k1, smul_zero, Finset.sum_const_zero]
        obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {β}))
        refine hm (funext fun i => ?_)
        have := k2 (γ • b i)
        rw [smul_smul, ← hγ, Nat.cast_smul_eq_nsmul, map_nsmul] at this
        simpa [l, β0] using this
      have := congrArg (fun M => ‖det M‖^2) e
      simp only [← RingHom.map_det, det_mul, det_transpose, det_diagonal, norm_mul, mul_pow, dW, norm_prod, ← Finset.prod_pow] at this
      rw [mul_left_comm, ← mul_assoc, ← this]
      refine one_le_pow₀ ?_
      simp only [eq_intCast, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs nz)
  generalize (B * diagonal (fun i => ((h (mk (σ i)) / 2 : ℝ) : ℂ)) * Bᴴ).map Complex.re = Q at *
  let Λ : (Fin (2 * r) → ℝ) →ₗ[ℝ] (InfinitePlace K → ℂ) := Fintype.linearCombination ℝ fun i w => w.embedding ((b i : 𝓞 K) : K)
  have q2 : ∀ y, y ⬝ᵥ Q *ᵥ y = ∑ w, h w * ‖Λ y w‖^2 := fun y => by
    rw [qf, ← (sm fun w => h w / 2 * ‖Λ y w‖^2).trans (Finset.sum_congr rfl fun _ _ => by ring)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rcases embedding_mk_eq (σ i) with c | c
    · rw [← Complex.norm_conj]; simp [Λ, Fintype.linearCombination_apply, c, mulVec, dotProduct, B, mul_comm]
    · simp [Λ, Fintype.linearCombination_apply, c, mulVec, dotProduct, B, mul_comm]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Λ) (by simp [finrank_pi_fintype, mul_comm])).1
    ((injective_iff_map_eq_zero _).2 fun y hy => by
      by_contra c
      have := pd.dotProduct_mulVec_pos c
      rw [star_trivial, q2, hy] at this; simp at this) (-z)
  refine ⟨Q, c, b.equivFun.symm.toEquiv, pd, ?_, du, fun v => ?_⟩
  · rw [dt, pr fun w => h w / 2, ← mul_pow, sqrt_sq (mul_nonneg (Finset.prod_nonneg fun w _ => (half_pos (h0 w)).le) (norm_nonneg _)), dB, ← dW,
      sqrt_sq (norm_nonneg _), mul_assoc]
  · rw [q2, map_sub, hc]
    simp [Λ, Fintype.linearCombination_apply, re, add_comm]

/-- (κ/2π)^r √|disc K|: covolume of O_K in units of the Gaussian width -/
noncomputable def vol (K : Type*) [Field K] [NumberField K] (κ : ℝ) : ℝ := (κ / (2 * π))^Fintype.card (InfinitePlace K) * √|(discr K : ℝ)|
/-- width condition: γ^(2r) (vol N0)² |disc| ≤ 1 and Banaszczyk's factor at λ₁² = 2rγ is ≤ β -/
def Wide (K : Type*) [Field K] [NumberField K] (κ N0 β : ℝ) : Prop := ∃ γ t : ℝ, 0 < γ ∧ 0 < t ∧ t ≤ 1 ∧
  γ^(2 * Fintype.card (InfinitePlace K)) * ((vol K κ * N0)^2 * |(discr K : ℝ)|) ≤ 1 ∧
  exp (-π * (1 - t) * ((2 * Fintype.card (InfinitePlace K) : ℕ) * γ)) / √(t^(2 * Fintype.card (InfinitePlace K))) ≤ β
theorem vol_pos (κ : ℝ) (κ0 : 0 < κ) : 0 < vol K κ := by
  have D0 : 0 < |(discr K : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have := pi_pos
  unfold vol; positivity
open Classical in
/-- **Coset mass bound with weights**: any ideal, any positive weights, any centre; upper bound with cap N0, lower bound below the cap. -/
theorem coset_mass_bound (κ N0 β : ℝ) (κ0 : 0 < κ) (n0 : 0 < N0) (β1 : β < 1) (hw : Wide K κ N0 β)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (h : InfinitePlace K → ℝ) (h0 : ∀ w, 0 < h w) (z : InfinitePlace K → ℂ) :
    ∃ S : ℝ, ∑' c : 𝓞 K, (if c ∈ J then ENNReal.ofReal (exp (-κ * ∑ w, h w * ‖z w + w.embedding (c : K)‖^2)) else 0) = ENNReal.ofReal S ∧
      S ≤ 1 / (1 - β) / vol K κ / min (Ideal.absNorm J * ∏ w, h w) N0 ∧
      (Ideal.absNorm J * ∏ w, h w ≤ N0 → 1 - β / (1 - β) ≤ vol K κ * (Ideal.absNorm J * ∏ w, h w) * S) := by
  have := pi_pos
  obtain ⟨γ, t, γ0, t0, t1, h1, h2⟩ := hw
  have v0 := vol_pos (K := K) κ κ0
  obtain ⟨Q, c, e, pd, dt, du, qf⟩ := nf J hJ (fun w => κ / π * h w) (fun w => by have := h0 w; positivity) z
  have dt' : √Q.det = vol K κ * (Ideal.absNorm J * ∏ w, h w) := by
    rw [dt, Finset.prod_congr rfl fun w _ => show κ / π * h w / 2 = κ / (2 * π) * h w by ring, Finset.prod_mul_distrib, Finset.prod_const, vol, Finset.card_univ]; ring
  obtain ⟨u, l⟩ := capped (by have := Fintype.card_pos (α := InfinitePlace K); omega) Q pd _ γ _ t β
    (abs_pos.2 (by exact_mod_cast discr_ne_zero K)) γ0 (mul_pos v0 n0) h1 du t0 t1 h2 β1 c
  rw [dt'] at u l
  refine ⟨th Q c, ?_, by rwa [div_div _ (vol K κ), mul_min_of_nonneg _ _ v0.le], fun a => l (by gcongr)⟩
  rw [th, ENNReal.ofReal_tsum_of_nonneg (fun _ => (gs_pos _ _).le) (sumN Q pd c)]
  refine Eq.trans ?_ ((tsum_subtype (J : Set (𝓞 K)) fun c => ENNReal.ofReal (exp (-κ * ∑ w, h w * ‖z w + w.embedding (c : K)‖^2))).symm.trans
    ((e.tsum_eq _).symm.trans ?_))
  · congr
  · congr; funext v
    rw [gs, ← qf]; congr 2
    simp only [mul_assoc (κ / π), ← Finset.mul_sum]; field_simp

noncomputable def gw (κ : ℝ) (z : InfinitePlace K → ℂ) (c : 𝓞 K) : ENNReal := ENNReal.ofReal (exp (-κ * ∑ w, ‖z w + w.embedding (c : K)‖^2))
theorem normaliser (κ N0 β : ℝ) (κ0 : 0 < κ) (n1 : 1 ≤ N0) (β1 : β < 1) (hw : Wide K κ N0 β) (z : InfinitePlace K → ℂ) :
    ENNReal.ofReal ((1 - β / (1 - β)) / vol K κ) ≤ ∑' c, gw κ z c := by
  obtain ⟨S, e, -, l⟩ := coset_mass_bound κ N0 β κ0 (by linarith) β1 hw ⊤ top_ne_bot (fun _ => 1) (fun _ => one_pos) z
  simp only [Submodule.mem_top, ite_true, one_mul, Ideal.absNorm_top, Finset.prod_const_one, Nat.cast_one, mul_one] at e l
  refine le_of_le_of_eq (ENNReal.ofReal_le_ofReal ?_) e.symm
  rw [div_le_iff₀ (vol_pos κ κ0), mul_comm]; exact l n1
open Classical in
/-- **Mass of a residue class.** Under the width condition, with N0 ≥ 1 and β < 1/2, the discrete Gaussian on O_K with any center gives a residue class modulo a nonzero ideal J probability at most 1/((1-2β) min(N(J), N0)). -/
theorem class_mass (κ N0 β : ℝ) (κ0 : 0 < κ) (n1 : 1 ≤ N0) (β1 : β < 1/2) (hw : Wide K κ N0 β) (z : InfinitePlace K → ℂ)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (a : 𝓞 K) :
    ∑' c, (if c - a ∈ J then gw κ z c else 0) ≤ ENNReal.ofReal (1 / (1 - 2 * β) / min (Ideal.absNorm J : ℝ) N0) * ∑' c, gw κ z c := by
  obtain ⟨S, e, u, -⟩ := coset_mass_bound κ N0 β κ0 (by linarith) (by linarith) hw J hJ (fun _ => 1) (fun _ => one_pos) fun w => z w + w.embedding (a : K)
  simp only [one_mul, Finset.prod_const_one, mul_one] at e u
  have p : 0 < 1 - 2 * β := by linarith
  have p' : 0 < 1 - β := by linarith
  have m : 0 ≤ min (Ideal.absNorm J : ℝ) N0 := le_min (by positivity) (by linarith)
  refine le_trans ?_ (mul_le_mul_right (normaliser κ N0 β κ0 n1 (by linarith) hw z) _)
  rw [← (Equiv.addLeft a).tsum_eq, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq_of_le (Eq.trans ?_ e) (ENNReal.ofReal_le_ofReal (u.trans (le_of_eq ?_)))
  · congr; funext c; simp [gw, add_assoc]
  · rw [show 1 - β / (1 - β) = (1 - 2 * β) * (1 / (1 - β)) by field_simp; ring, div_mul_eq_mul_div]; congr 1
    generalize 1 - 2 * β = x at *; field_simp

/-- parameters: d = 2r, |disc| ≤ d^d, κ = 2π/(d s²) and (γ d)^d N0² ≤ (s²)^d, i.e. s ≥ c0 √d N0^(1/d) with γ = c0²; at t = 1/(2πγ) the factor is β = (c0 √(2πe) e^(-π c0²))^d. -/
theorem wide_of (d : ℕ) (hd : d = 2 * r) (hΔ : |(discr K : ℝ)| ≤ d^d) (s N0 γ t : ℝ) (s0 : 0 < s) (γ0 : 0 < γ) (t0 : 0 < t) (t1 : t ≤ 1)
    (hs : (γ * d)^d * N0^2 ≤ (s^2)^d) : Wide K (2 * π / (d * s^2)) N0 (exp (-π * (1 - t) * (d * γ)) / √(t^d)) := by
  have := pi_pos
  have d0 : (0:ℝ) < d := by have := Fintype.card_pos (α := InfinitePlace K); exact_mod_cast (by omega : 0 < d)
  refine ⟨γ, t, γ0, t0, t1, ?_, by rw [← hd]⟩
  rw [vol, mul_pow, mul_pow, sq_sqrt (abs_nonneg _), ← pow_mul, mul_comm r, ← hd,
    show 2 * π / (d * s^2) / (2 * π) = 1 / (d * s^2) by field_simp]
  calc _ ≤ γ^d * ((1 / (d * s^2))^d * d^d * N0^2 * d^d) := by gcongr
    _ = (γ * d)^d * N0^2 / (s^2)^d := by rw [div_pow, mul_pow, mul_pow]; field_simp; simp
    _ ≤ 1 := (div_le_one (by positivity)).2 hs
/-- At γ = 1 and t = 1/4: the width s ≥ √d N0^(1/d) meets the condition with error 4^(-d). -/
theorem wide_explicit (d : ℕ) (hd : d = 2 * r) (hΔ : |(discr K : ℝ)| ≤ d^d) (s N0 : ℝ) (s0 : 0 < s)
    (hs : (d:ℝ)^d * N0^2 ≤ (s^2)^d) : Wide K (2 * π / (d * s^2)) N0 ((1/4)^d) := by
  obtain ⟨γ, t, a, b, c, e, f⟩ := id (wide_of d hd hΔ s N0 1 (1/4) s0 one_pos (by norm_num) (by norm_num) (by rwa [one_mul]))
  refine ⟨γ, t, a, b, c, e, f.trans ?_⟩
  have h : exp (-π * (1 - 1/4)) ≤ 1/8 := by
    have l := Real.log_two_lt_d9
    have : exp (-π * (1 - 1/4)) ≤ exp (-(3 * log 2)) := exp_le_exp.2 (by linarith [pi_gt_three])
    rwa [exp_neg, show 3 * log 2 = log (2^3) by rw [log_pow]; norm_num, exp_log (by norm_num), show ((2:ℝ)^3)⁻¹ = 1/8 by norm_num] at this
  rw [show ((1/4:ℝ))^d = ((1/2)^d)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, sqrt_sq (by positivity),
    div_le_iff₀ (by positivity), show -π * (1 - 1/4) * (d * 1) = d * (-π * (1 - 1/4)) by ring, exp_nat_mul,
    ← pow_succ, ← pow_mul, mul_comm d, pow_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (h.trans (by norm_num)) d
end LatticeThetaSums
end
#print axioms LatticeThetaSums.coset_mass_bound
#print axioms LatticeThetaSums.class_mass
#print axioms LatticeThetaSums.normaliser
#print axioms LatticeThetaSums.wide_of
#print axioms LatticeThetaSums.wide_explicit
#print axioms LatticeThetaSums.nf
#print axioms LatticeThetaSums.capped
