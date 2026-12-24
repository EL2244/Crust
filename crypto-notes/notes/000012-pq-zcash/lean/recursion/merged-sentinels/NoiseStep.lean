import Mathlib
import SmoothingPositiveForm
import PointwiseRatioRows
set_option linter.unusedSectionVars false

namespace HintReleaseLaws
open MeasureTheory ENNReal

section UnitPair
open GaussianConvolution IntegerGaussian Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n N : ℕ}
theorem three (ε ep : ℝ) (e0 : 0 ≤ ε) (h1 : ε < 1) (h : (1 + ε)^n ≤ 1 + ep) (h3 : ep ≤ 1/3) : ((1 + ε) / (1 - ε))^n ≤ 1 + 3 * ep := by
  have a := one_add_mul_le_pow (a := ε) (by linarith) n
  have b := one_add_mul_le_pow (a := -ε) (by linarith) n
  have c : 0 ≤ n * ε := by positivity
  rw [← sub_eq_add_neg] at b
  rw [div_pow, div_le_iff₀ (pow_pos (by linarith) _)]
  nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ 1 + 3 * ep by linarith)]

/-- lawC for N independent columns and any test -/
theorem lawCN (s ε : ℝ) (hs : 0 < s) (hε : eps (2 / s^2) ≤ ε) (h1 : ε < 1) (Sg : Matrix ι ι ℝ) (B : Matrix ι (Fin n) ℤ)
    (pd : Sg.PosDef) (ge : (Sg - (2 * s^2) • (B.map (Int.cast : ℤ → ℝ) * (B.map Int.cast)ᵀ)).PosSemidef)
    (μ : Measure (ι → ℤ)) [IsProbabilityMeasure μ] (hμ : DG Sg⁻¹ μ) (χ : Measure (Fin n → ℤ)) [IsProbabilityMeasure χ] (hχ : DG (sph _ s) χ) :
    ∃ ν, IsProbabilityMeasure ν ∧ DG (Sg - s^2 • (B.map (Int.cast : ℤ → ℝ) * (B.map Int.cast)ᵀ))⁻¹ ν ∧
      ∀ F : (Fin N → ι → ℤ) → ℝ≥0∞, (∀ e, F e ≤ 1) → Cl (.ofReal (((1 + ε) / (1 - ε))^(n * N) - 1)) (∫⁻ e, F e ∂iid N μ)
        (∫⁻ x, ∫⁻ e', F (fun c => e' c + B *ᵥ x c) ∂iid N ν ∂iid N χ) := by
  obtain ⟨ν, pν, d, k⟩ := lawC s ε hs hε h1 Sg B _ rfl pd ge μ hμ χ hχ
  have ε0 : 0 ≤ ε := (tsum_nonneg fun n => by positivity : 0 ≤ eps _).trans hε
  have p : 0 < 1 - ε := by linarith
  have hσ : kap ε n ^ N ≤ 1 + .ofReal (((1 + ε) / (1 - ε))^(n * N) - 1) := by
    rw [kap, ← ofReal_pow (by positivity), ← pow_mul, ← ofReal_one]
    exact le_trans (le_of_eq (by congr 1; ring)) ofReal_add_le
  refine ⟨ν, pν, d, fun F hF => ?_⟩
  have a := iid_le _ _ _ _ (fun a => (k {a}).1) hσ F hF
  have b := iid_le _ _ _ _ (fun a => (k {a}).2) hσ F hF
  rw [iid_map] at a b
  exact ⟨a, b⟩

/-- the Gaussian mass of Z^n is a power of that of Z -/
theorem theta_pow (a : ℝ) (ha : 0 < a) (n : ℕ) :
    HasSum (fun z : Fin n → ℤ => Real.exp (-Real.pi / a * ∑ i, (z i : ℝ)^2)) ((1 + eps a)^n) := by
  have one : HasSum (fun k : ℤ => Real.exp (-Real.pi / a * (k:ℝ)^2)) (1 + eps a) := by
    have := (sm a ha).hasSum
    rwa [(sm a ha).tsum_eq_add_tsum_ite 0, show Real.exp (-Real.pi / a * ((0:ℤ):ℝ)^2) = 1 by simp] at this
  induction n with
  | zero => simpa using hasSum_unique (fun _ : Fin 0 → ℤ => (1:ℝ))
  | succ n ih =>
    rw [← (LatticeThetaSums.ce n).hasSum_iff, pow_succ]
    convert ih.mul one (ih.summable.mul_of_nonneg one.summable (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le) using 2 with p
    simp [LatticeThetaSums.ce, Fin.consEquiv, Fin.sum_univ_succ, mul_add, Real.exp_add, mul_comm]
/-- **Lemma 2.** hη says that s ≥ √2 η_ε(Z^n). μ is D_Σ, χ is D_s, and ν is D_Σ'. -/
theorem convolution (s ε : ℝ) (hs : 0 < s) (hn : 1 ≤ n) (h3 : ε ≤ 1/3)
    (hη : ∑' z : Fin n → ℤ, (if z = 0 then 0 else Real.exp (-Real.pi * (s / √2)^2 * ∑ i, (z i : ℝ)^2)) ≤ ε)
    (Sg : Matrix ι ι ℝ) (B : Matrix ι (Fin n) ℤ)
    (pd : Sg.PosDef) (ge : (Sg - (2 * s^2) • (B.map (Int.cast : ℤ → ℝ) * (B.map Int.cast)ᵀ)).PosSemidef)
    (μ : Measure (ι → ℤ)) [IsProbabilityMeasure μ] (hμ : DG Sg⁻¹ μ) (χ : Measure (Fin n → ℤ)) [IsProbabilityMeasure χ] (hχ : DG (sph _ s) χ) :
    ∃ ν, IsProbabilityMeasure ν ∧ DG (Sg - s^2 • (B.map (Int.cast : ℤ → ℝ) * (B.map Int.cast)ᵀ))⁻¹ ν ∧
      ∀ A, Cl (.ofReal (3 * ε)) (μ A) (((χ.prod ν).map fun p => p.2 + B *ᵥ p.1) A) := by
  have a0 : 0 < 2 / s^2 := by positivity
  have e0 : 0 ≤ eps (2 / s^2) := tsum_nonneg fun n => by positivity
  have t := theta_pow _ a0 n
  have k : (1 + eps (2 / s^2))^n ≤ 1 + ε := by
    rw [← t.tsum_eq, t.summable.tsum_eq_add_tsum_ite 0]
    refine add_le_add (by simp) (le_trans (le_of_eq ?_) hη)
    congr 1; ext z; congr 3
    rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp
  have h1 : eps (2 / s^2) < 1 := by
    have := le_self_pow₀ (show 1 ≤ 1 + eps (2 / s^2) by linarith) (show n ≠ 0 by omega); linarith
  have ε0 : 0 ≤ ε := by have := one_le_pow₀ (n := n) (show 1 ≤ 1 + eps (2 / s^2) by linarith); linarith
  obtain ⟨ν, p, d, h⟩ := lawC s _ hs le_rfl h1 Sg B _ rfl pd ge μ hμ χ hχ
  have kp : kap (eps (2 / s^2)) n ≤ 1 + .ofReal (3 * ε) := by
    rw [kap, ← ofReal_one, ← ofReal_add (by norm_num) (by positivity)]
    exact ofReal_le_ofReal (three _ ε e0 h1 k h3)
  have : IsProbabilityMeasure ((χ.prod ν).map fun p => p.2 + B *ᵥ p.1) := inferInstance
  have c : ∀ x y : ℝ≥0∞, y ≤ 1 → x ≤ kap (eps (2 / s^2)) n * y → x ≤ y + .ofReal (3 * ε) := fun x y y1 h =>
    h.trans ((mul_le_mul_left kp y).trans (by rw [add_mul, one_mul]; exact add_le_add le_rfl (mul_le_of_le_one_right' y1)))
  exact ⟨ν, p, d, fun A => ⟨c _ _ prob_le_one (h A).1, c _ _ prob_le_one (h A).2⟩⟩
def cast (K : Type) [CommRing K] (e : ι → ℤ) : ι → K := fun i => e i
/-- **Noise step**: (Te, Ce) ≈ (Te', Ce' + e''), e'' ~ D_s independent of e' -/
theorem noise_step {K : Type} [CommRing K] (s ε : ℝ) (hs : 0 < s) (hε : eps (2 / s^2) ≤ ε) (h1 : ε < 1) (Sg : Matrix ι ι ℝ)
    (B : Matrix ι (Fin n) ℤ) (T : Matrix κ ι ℤ) (C : Matrix (Fin n) ι K) (TB : T * B = 0) (CB : C * B.map (Int.cast : ℤ → K) = 1)
    (pd : Sg.PosDef) (ge : (Sg - (2 * s^2) • (B.map (Int.cast : ℤ → ℝ) * (B.map Int.cast)ᵀ)).PosSemidef)
    (μ : Measure (ι → ℤ)) [IsProbabilityMeasure μ] (hμ : DG Sg⁻¹ μ) (χ : Measure (Fin n → ℤ)) [IsProbabilityMeasure χ] (hχ : DG (sph _ s) χ) :
    ∃ ν, IsProbabilityMeasure ν ∧ DG (Sg - s^2 • (B.map (Int.cast : ℤ → ℝ) * (B.map Int.cast)ᵀ))⁻¹ ν ∧
      ∀ F : (Fin N → κ → ℤ) → (Fin N → Fin n → K) → ℝ≥0∞, (∀ a b, F a b ≤ 1) → Cl (.ofReal (((1 + ε) / (1 - ε))^(n * N) - 1))
        (∫⁻ e, F (fun c => T *ᵥ e c) (fun c => C *ᵥ cast K (e c)) ∂iid N μ)
        (∫⁻ x, ∫⁻ e', F (fun c => T *ᵥ e' c) (fun c => C *ᵥ cast K (e' c) + cast K (x c)) ∂iid N ν ∂iid N χ) := by
  obtain ⟨ν, pν, d, k⟩ := lawCN (N := N) s ε hs hε h1 Sg B pd ge μ hμ χ hχ
  refine ⟨ν, pν, d, fun F hF => ?_⟩
  have c : ∀ e x, cast K (e + B *ᵥ x) = cast K e + B.map Int.cast *ᵥ cast K x := fun e x => by
    ext i; simp [cast, mulVec, dotProduct]
  simpa only [c, mulVec_add, mulVec_mulVec, TB, CB, zero_mulVec, add_zero, one_mulVec] using
    k (fun e => F (fun c => T *ᵥ e c) fun c => C *ᵥ cast K (e c)) fun _ => hF _ _

/-- Y ↦ (TY, CY) is a bijection: the constraints are equivalent, TY and CY independent uniform -/
theorem basis {K h : Type} [CommRing K] (T : Matrix κ ι K) (V : Matrix ι κ K) (B : Matrix ι (Fin n) K) (C : Matrix (Fin n) ι K)
    (TV : T * V = 1) (TB : T * B = 0) (CB : C * B = 1) (cd : Fintype.card (κ ⊕ Fin n) = Fintype.card ι) :
    Function.Bijective fun Y : Matrix ι h K => fromRows T C * Y := by
  have r : fromRows T C * fromCols (V - B * (C * V)) B = 1 := by
    rw [fromRows_mul_fromCols, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc C B, TB, CB, TV]; simp
  have l := (mul_eq_one_comm_of_card_eq _ _ K cd).1 r
  exact Function.bijective_iff_has_inverse.2 ⟨fun Y => fromCols (V - B * (C * V)) B * Y,
    fun Y => by simp only [← Matrix.mul_assoc _ _ Y, l, Matrix.one_mul], fun Y => by simp only [← Matrix.mul_assoc _ _ Y, r, Matrix.one_mul]⟩

theorem psd_of_entries (s σ b : ℝ) (B : Matrix ι κ ℝ) (hB : ∀ i j, |B i j| ≤ b)
    (h : 2 * s^2 * (Fintype.card κ * (Fintype.card ι * b^2)) ≤ σ^2) : (σ^2 • (1 : Matrix ι ι ℝ) - (2 * s^2) • (B * Bᵀ)).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by simp [IsHermitian], fun v => ?_⟩
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_mulVec, ← mulVec_transpose, smul_eq_mul, smul_eq_mul]
  have nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have k : (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) ≤ Fintype.card κ * (Fintype.card ι * b^2 * (v ⬝ᵥ v)) := by
    refine (Finset.sum_le_sum (g := fun _ => Fintype.card ι * b^2 * (v ⬝ᵥ v)) fun j _ => ?_).trans (by simp)
    rw [← pow_two]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ (le_of_eq (by simp [dotProduct, pow_two])) (by positivity) (by positivity))
    refine (Finset.sum_le_sum (g := fun _ => b^2) fun i _ => ?_).trans (by simp)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2
  nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg s), mul_le_mul_of_nonneg_right h nn]

/-- **Lemma 14** for N independent columns, given C'. First part (b), with the columns sel of I - VP; then part (a). -/
theorem unmasked_sum {K : Type} [CommRing K] {u t' : ℕ} (s s2 ε : ℝ) (hs : 0 < s) (h2 : s ≤ s2) (hε : eps (2 / s^2) ≤ ε) (h1 : ε < 1)
    (hu : 2 ≤ u) (ht : 1 ≤ t') (hn : n ≤ t') (P : Matrix (Fin u) (Fin t') ℤ) (V : Matrix (Fin t') (Fin u) ℤ)
    (hP : ∀ i j, |P i j| ≤ 1) (hV : ∀ i j, |V i j| ≤ 2) (PV : P * V = 1) (sel : Fin n → Fin t') (C : Matrix (Fin n) (Fin t') K)
    (CB : C * ((1 - V * P).submatrix id sel).map (Int.cast : ℤ → K) = (1 : Matrix (Fin n) (Fin n) K))
    (μ : Measure (Fin t' → ℤ)) (χ : Measure (Fin n → ℤ)) (υ : Measure (Fin u → ℤ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure χ]
    [IsProbabilityMeasure υ] (hμ : DG (sph _ (4 * s2 * u * t')) μ) (hχ : DG (sph _ s) χ) (hυ : DG (sph _ s2) υ) :
    (∃ ν : Measure (Fin t' → ℤ), IsProbabilityMeasure ν ∧
      DG ((4 * s2 * u * t')^2 • 1 - s^2 • (((1 - V * P).submatrix id sel).map (Int.cast : ℤ → ℝ) *
        (((1 - V * P).submatrix id sel).map Int.cast)ᵀ))⁻¹ ν ∧
      ∀ F : (Fin N → Fin u → ℤ) → (Fin N → Fin n → K) → ℝ≥0∞, (∀ a b, F a b ≤ 1) → Cl (.ofReal (((1 + ε) / (1 - ε))^(n * N) - 1))
        (∫⁻ e, F (fun c => P *ᵥ e c) (fun c => C *ᵥ cast K (e c)) ∂iid N μ)
        (∫⁻ x, ∫⁻ e', F (fun c => P *ᵥ e' c) (fun c => C *ᵥ cast K (e' c) + cast K (x c)) ∂iid N ν ∂iid N χ)) ∧
    (∃ ν : Measure (Fin t' → ℤ), IsProbabilityMeasure ν ∧
      DG ((4 * s2 * u * t')^2 • 1 - s2^2 • (V.map (Int.cast : ℤ → ℝ) * (V.map Int.cast)ᵀ))⁻¹ ν ∧
      ∀ F : (Fin N → Fin u → ℤ) → ℝ≥0∞, (∀ a, F a ≤ 1) → Cl (.ofReal (((1 + ε) / (1 - ε))^(u * N) - 1))
        (∫⁻ e, F (fun c => P *ᵥ e c) ∂iid N μ) (∫⁻ y, ∫⁻ e', F (fun c => P *ᵥ e' c + y c) ∂iid N ν ∂iid N υ)) := by
  have u2 : (2:ℝ) ≤ u := by exact_mod_cast hu
  have u1 : (1:ℝ) ≤ u := by linarith
  have t1 : (1:ℝ) ≤ t' := by exact_mod_cast ht
  have n1 : (n:ℝ) ≤ t' := by exact_mod_cast hn
  have p2 : 0 < s2 := by linarith
  have σ0 : 0 < 4 * s2 * u * t' := by positivity
  have pd : ((4 * s2 * u * t')^2 • (1 : Matrix (Fin t') (Fin t') ℝ)).PosDef := PosDef.one.smul (by positivity)
  rw [← inv_eq_right_inv (A := (4 * s2 * u * t')^2 • (1 : Matrix (Fin t') (Fin t') ℝ)) (B := sph _ (4 * s2 * u * t')) (by
    rw [smul_mul_smul_comm, mul_one_div_cancel (by positivity), one_smul, mul_one])] at hμ
  constructor
  · obtain ⟨ν, a, d, b⟩ := noise_step (N := N) s ε hs hε h1 _ _ P C (by
      have : P * (1 - V * P) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, PV]; simp
      ext i j; exact congrFun (congrFun this i) (sel j)) CB pd (psd_of_entries s _ (2 * u + 1) _ (fun i j => by
        have : |((1 - V * P).submatrix id sel) i j| ≤ 2 * (u:ℤ) + 1 := by
          have a : |(V * P) i (sel j)| ≤ 2 * (u:ℤ) := by
            rw [Matrix.mul_apply]
            have k : ∑ l, |V i l * P l (sel j)| ≤ ∑ _l : Fin u, (2:ℤ) := Finset.sum_le_sum fun l _ => by
              rw [abs_mul]; nlinarith [hV i l, hP l (sel j), abs_nonneg (V i l), abs_nonneg (P l (sel j))]
            have k2 : ∑ _l : Fin u, (2:ℤ) = 2 * (u:ℤ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (k.trans k2.le)
          have b : |(1 : Matrix (Fin t') (Fin t') ℤ) i (sel j)| ≤ 1 := by rw [one_apply]; split_ifs <;> simp
          exact (abs_sub _ _).trans ((add_le_add b a).trans (by omega))
        rw [map_apply]; exact_mod_cast this) (by
        simp only [Fintype.card_fin]
        calc _ ≤ 2 * s2^2 * (t' * (t' * (8 * u^2))) := by gcongr; nlinarith
          _ ≤ _ := le_of_eq (by ring))) μ hμ χ hχ
    exact ⟨ν, a, d, b⟩
  · obtain ⟨ν, a, d, b⟩ := lawCN (N := N) s2 ε p2 ((eps_mono (by positivity) (by gcongr)).trans hε) h1 _ V pd
      (psd_of_entries s2 _ 2 _ (fun i j => by rw [map_apply]; exact_mod_cast hV i j) (by
        simp only [Fintype.card_fin]
        have : (1:ℝ) ≤ u * t' := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s2) (show (0:ℝ) ≤ u * t' by positivity)) (show (0:ℝ) ≤ 2 * (u * t') - 1 by linarith)])) μ hμ υ hυ
    refine ⟨ν, a, d, fun F hF => ?_⟩
    simpa only [mulVec_add, mulVec_mulVec, PV, one_mulVec] using b (fun e => F fun c => P *ᵥ e c) fun _ => hF _

/-- a message linear in the row's own secret is a public shift of the header (no KDM) -/
theorem shiftLWE {R E : Type} [CommRing R] [MeasurableSpace R] [Countable R] [MeasurableSingletonClass R] [AddCommGroup E]
    [MeasurableSpace E] {m : ℕ} (un : Measure R) [IsProbabilityMeasure un] [un.IsAddRightInvariant] (χ : Measure E) (π : E →+ R)
    (Γ : Fin N → Fin m → R) (D : (Fin N → Fin m → R) → (Fin N → R) → ℝ≥0∞) (a : ℝ≥0∞)
    (h : LWE (iid N (iid m un)) (iid m un) un χ (fun s H c => s ⬝ᵥ H c) π (fun H => D (H - Γ)) a) :
    LWE (iid N (iid m un)) (iid m un) un χ (fun s H c => s ⬝ᵥ H c + s ⬝ᵥ Γ c) π D a := by
  unfold LWE at *
  convert h using 1 <;> symm <;> rw [← lintegral_add_right_eq_self _ Γ] <;> simp
end UnitPair
end HintReleaseLaws
#print axioms HintReleaseLaws.unmasked_sum
#print axioms HintReleaseLaws.convolution
#print axioms HintReleaseLaws.theta_pow
#print axioms HintReleaseLaws.basis
#print axioms HintReleaseLaws.three
#print axioms HintReleaseLaws.lawCN
#print axioms HintReleaseLaws.shiftLWE
