import Mathlib
import DualMinimumDeterminant
import RingModelBounds
set_option linter.unusedSectionVars false

namespace CosetMass
open NumberField InfinitePlace Real MeasureTheory IntegerGaussian GaussianCoinWalk RingWalk LatticeThetaSums
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

theorem sum_embed_gen_pow (pb : PowerBasis ℚ K) (h : pb.gen^pb.dim = -1) (k : ℕ) (k0 : 0 < k) (k1 : k < pb.dim) :
    ∑ φ : K →+* ℂ, φ pb.gen ^ k = 0 := by
  have t : Algebra.trace ℚ K (pb.gen^k) = 0 := by
    rw [Algebra.trace_eq_matrix_trace pb.basis]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, pb.basis_eq_pow, ← pow_add]
    by_cases c : k + i < pb.dim
    · rw [← pb.basis_eq_pow ⟨k + i, c⟩, pb.basis.repr_self_apply, ite_eq_right fun e => by have := congrArg Fin.val e; simp only at this; omega]
    · have := i.2
      rw [show k + i = pb.dim + (k + i - pb.dim) by omega, pow_add, h, ← pb.basis_eq_pow ⟨k + i - pb.dim, by omega⟩, neg_one_mul, map_neg,
        Finsupp.neg_apply, pb.basis.repr_self_apply, ite_eq_right fun e => by have := congrArg Fin.val e; simp only at this; omega, neg_zero]
  have := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := pb.gen^k)
  rw [t, map_zero] at this
  rw [this]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun φ => by simp

theorem two_sum (x : K) : ∑ φ : K →+* ℂ, ‖φ x‖^2 = 2 * ∑ w : InfinitePlace K, ‖w.embedding x‖^2 := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun φ => InfinitePlace.mk φ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => ‖w.embedding x‖^2) fun φ h => by
    rw [norm_embedding_eq, ← (Finset.mem_filter.1 h).2, InfinitePlace.apply], Finset.sum_const, card_filter_mk_eq,
    IsTotallyComplex.mult_eq]
  simp

theorem parseval (pb : PowerBasis ℚ K) (h : pb.gen^pb.dim = -1) (d : ℕ) (hd : pb.dim = d) (ρ : Fin d → ℤ) :
    2 * ∑ w : InfinitePlace K, ‖w.embedding (evd pb.gen ρ)‖^2 = d * ∑ i, (ρ i : ℝ)^2 := by
  subst hd
  have n1 : ∀ (φ : K →+* ℂ) (j : ℕ), φ pb.gen ^ j * (starRingEnd ℂ) (φ pb.gen ^ j) = 1 := fun φ j => by
    have : ‖φ pb.gen‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) pb.dim_ne_zero).1 (by rw [← norm_pow, ← map_pow, h]; simp)
    rw [Complex.mul_conj', norm_pow, this]; simp
  have lt : ∀ i j : Fin pb.dim, j < i → ∑ φ : K →+* ℂ, φ pb.gen ^ (i:ℕ) * (starRingEnd ℂ) (φ pb.gen ^ (j:ℕ)) = 0 := fun i j l => by
    have l' : (j:ℕ) < i := l
    rw [← sum_embed_gen_pow pb h (i - j) (by omega) (by have := i.2; omega)]
    refine Finset.sum_congr rfl fun φ _ => ?_
    conv_lhs => rw [show (i:ℕ) = (i - j) + j by omega, pow_add, mul_assoc, n1, mul_one]
  have o : ∀ i j : Fin pb.dim, ∑ φ : K →+* ℂ, φ pb.gen ^ (i:ℕ) * (starRingEnd ℂ) (φ pb.gen ^ (j:ℕ)) = if i = j then (pb.dim : ℂ) else 0 := fun i j => by
    split_ifs with c
    · simp only [c, n1]; simp [Embeddings.card, pb.finrank]
    · rcases lt_or_gt_of_ne c with l | l
      · have := congrArg (starRingEnd ℂ) (lt j i l)
        simpa only [map_sum, map_mul, Complex.conj_conj, map_zero, mul_comm] using this
      · exact lt i j l
  rw [← two_sum, ← Complex.ofReal_inj]
  push_cast
  have e : ∀ φ : K →+* ℂ, ((‖φ (evd pb.gen ρ)‖ : ℂ))^2 = ∑ i, ∑ j, (ρ i * ρ j : ℂ) * (φ pb.gen ^ (i:ℕ) * (starRingEnd ℂ) (φ pb.gen ^ (j:ℕ))) := fun φ => by
    rw [← Complex.mul_conj']
    simp only [evd, map_sum, map_mul, map_intCast, map_pow φ, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, o]; simp; ring

open Classical in
theorem bridge {a : ℝ} {μ : Measure ℤ} [IsProbabilityMeasure μ] (hμ : IsDG a μ) (d : ℕ) (d0 : 0 < d) (θ : 𝓞 K)
    (bij : Function.Bijective (evd (d := d) θ))
    (par : ∀ ρ : Fin d → ℤ, 2 * ∑ w : InfinitePlace K, ‖w.embedding ((evd θ ρ : 𝓞 K) : K)‖^2 = d * ∑ i, (ρ i : ℝ)^2)
    (P : 𝓞 K → Prop) (b : ℝ) (b0 : 0 ≤ b)
    (h : ∑' c, (if P c then gw (2 * π * a / d) 0 c else 0) ≤ ENNReal.ofReal b * ∑' c : 𝓞 K, gw (2 * π * a / d) 0 c) :
    ∫ ρ, (if P (evd θ ρ) then (1:ℝ) else 0) ∂Pt μ d ≤ b := by
  have dp : (0:ℝ) < d := by exact_mod_cast d0
  have s : ∀ ρ, Pt μ d {ρ} = gw (2 * π * a / d) 0 (evd θ ρ) * ENNReal.ofReal (∏ _i : Fin d, Z a 0)⁻¹ := fun ρ => by
    rw [Measure.pi_singleton, gw, ← ENNReal.ofReal_mul (exp_pos _).le]
    simp only [hμ _]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => D_nn _ _ _]
    simp only [D, Finset.prod_div_distrib, w, ← exp_sum, Pi.zero_apply, zero_add, sub_zero, ← Finset.mul_sum]
    rw [div_eq_mul_inv]; congr 3
    have := par ρ
    rw [show ∑ w : InfinitePlace K, ‖w.embedding ((evd θ ρ : 𝓞 K) : K)‖^2 = d * (∑ i, (ρ i : ℝ)^2) / 2 by linarith]
    field_simp
  have k : ∀ f : 𝓞 K → ENNReal, ∫⁻ ρ, f (evd θ ρ) ∂Pt μ d = (∑' c, f c * gw (2 * π * a / d) 0 c) * ENNReal.ofReal (∏ _i : Fin d, Z a 0)⁻¹ := fun f => by
    rw [lintegral_countable', ← (Equiv.ofBijective _ bij).tsum_eq, ← ENNReal.tsum_mul_right]
    simp only [s, mul_assoc, Equiv.ofBijective_apply]
  have k1 := k fun _ => 1
  simp only [lintegral_const, measure_univ, one_mul] at k1
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity) Measurable.of_discrete.aestronglyMeasurable,
    k fun c => ENNReal.ofReal (if P c then 1 else 0)]
  refine ENNReal.toReal_le_of_le_ofReal b0 ?_
  refine le_trans (mul_le_mul_left (le_of_eq_of_le (tsum_congr fun c => by split_ifs <;> simp) h) _) ?_
  rw [mul_assoc, ← k1, mul_one]

open Classical in
theorem dg_embed_point {a : ℝ} {μ : Measure ℤ} [IsProbabilityMeasure μ] (hμ : IsDG a μ) (ha : 0 < a) (d : ℕ) (d0 : 0 < d) (θ : 𝓞 K)
    (bij : Function.Bijective (evd (d := d) θ))
    (par : ∀ ρ : Fin d → ℤ, 2 * ∑ w : InfinitePlace K, ‖w.embedding ((evd θ ρ : 𝓞 K) : K)‖^2 = d * ∑ i, (ρ i : ℝ)^2)
    (N0 : ℕ) (β : ℝ) (β1 : β < 1/2) (hw : Wide K (2 * π * a / d) N0 β)
    (I : Ideal (𝓞 K)) (c : 𝓞 K) (N : ℕ) (hN : N ≤ N0) (n0 : 0 < N) (hI : Finite (𝓞 K ⧸ I) → N ≤ Nat.card (𝓞 K ⧸ I)) :
    ∫ ρ, (if evd θ ρ - c ∈ I then (1:ℝ) else 0) ∂Pt μ d ≤ 1 / (1 - 2 * β) / N := by
  have := pi_pos
  have p : 0 < 1 - 2 * β := by linarith
  obtain ⟨J, J0, le, nJ⟩ : ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ I ≤ J ∧ N ≤ Ideal.absNorm J := by
    by_cases z : I = ⊥
    · refine ⟨Ideal.span {(N : 𝓞 K)}, by simp [n0.ne'], z ▸ bot_le, ?_⟩
      rw [Ideal.absNorm_span_natCast]
      exact Nat.le_self_pow Module.finrank_pos.ne' N
    · exact ⟨I, z, le_rfl, hI (Ideal.finiteQuotientOfFreeOfNeBot I z)⟩
  refine bridge hμ d d0 θ bij par (fun x => x - c ∈ I) _ (by positivity) ?_
  refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) ((class_mass _ N0 β (by positivity) (by exact_mod_cast n0.trans_le hN) β1 hw 0 J J0 c).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  · by_cases m : x - c ∈ I
    · simp [m, le m]
    · simp [m]
  · exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast n0) (le_min (by exact_mod_cast nJ) (by exact_mod_cast hN))

/-- **The bound on cosets at degree d = 64.** There is a model (O,θ) of Z[X]/(X^64+1) in which the hypothesis `Cls` of `ring_class_bound` and
`ring_coeff_lift` holds for every odd q, if the width has s² ≥ γ d N0^(2/d) and Banaszczyk's tail factor β for γ is below 1/2. -/
theorem cls : ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (θ : O), θ^(32 + 32) = -1 ∧ Function.Bijective (evd (d := 32 + 32) θ) ∧
    ∀ (s γ t β : ℝ) (N0 q n : ℕ) [NeZero q] (μ : Measure ℤ) [IsProbabilityMeasure μ], IsDG (1 / s^2) μ → 0 < s → 0 < γ → 0 < t → t ≤ 1 → 0 < N0 →
      (γ * 64)^64 * (N0:ℝ)^2 ≤ (s^2)^64 → β = exp (-π * (1 - t) * (64 * γ)) / √(t^64) → β < 1/2 → n ≤ 64 → Odd q →
      Cls μ (32 + 32) q n θ (1 / (1 - 2 * β) / (min N0 (min 257 (2^(n+1))) : ℕ)) := by
  let K := CyclotomicField (2^(6+1)) ℚ
  have cy : IsCyclotomicExtension {2^(6+1)} ℚ K := CyclotomicField.isCyclotomicExtension _ _
  have nf : NumberField K := IsCyclotomicExtension.numberField {2^(6+1)} ℚ K
  have tc : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex (n := 2^(6+1)) K (by norm_num)
  have hζ := IsCyclotomicExtension.zeta_spec (2^(6+1)) ℚ K
  generalize IsCyclotomicExtension.zeta (2^(6+1)) ℚ K = ζ at hζ
  have tot : Nat.totient (2^(6+1)) = 32 + 32 := by rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)]; norm_num
  have z : ζ^(32 + 32) = -1 := (hζ.pow (by norm_num) (show 2^(6+1) = (32 + 32) * 2 by norm_num)).eq_neg_one_of_two_right
  have z' : hζ.toInteger^(32 + 32) = -1 := RingOfIntegers.coe_injective (by rw [map_pow, map_neg, map_one]; exact z)
  have fr : Module.finrank ℚ K = 32 + 32 := (IsCyclotomicExtension.Rat.finrank (2^(6+1)) K).trans tot
  have key : ∀ {S : Type} [CommRing S] (pb : PowerBasis ℤ S) (d : ℕ), pb.dim = d → Function.Bijective (evd (d := d) pb.gen) := fun pb d e => by
    subst e
    convert pb.basis.equivFun.symm.bijective using 1
    ext x; rw [Module.Basis.equivFun_symm_apply]
    simp only [evd, PowerBasis.basis_eq_pow, Algebra.smul_def, eq_intCast]
  have bij := key hζ.integralPowerBasisOfPrimePow _ (hζ.integralPowerBasisOfPrimePow_dim.trans tot)
  rw [hζ.integralPowerBasisOfPrimePow_gen] at bij
  have dm : (hζ.powerBasis ℚ).dim = 32 + 32 := (hζ.powerBasis ℚ).finrank.symm.trans fr
  refine ⟨𝓞 K, inferInstance, inferInstance, hζ.toInteger, z', bij, fun s γ t β N0 q n _ μ _ hμ s0 γ0 t0 t1 n0 hs hβ β1 hn hq => ?_⟩
  have r2 : 64 = 2 * Fintype.card (InfinitePlace K) := by
    have := sum_mult_eq (K := K)
    simp only [IsTotallyComplex.mult_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, fr] at this; omega
  have di : |(discr K : ℝ)| ≤ ((64:ℕ):ℝ)^64 := by
    have := IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 6 K
    rw [this, show 2^6 * ((2 - 1) * (6 + 1) - 1) = 6 * 64 from rfl, pow_mul, Int.cast_mul, abs_mul, Int.cast_pow, abs_pow, Int.cast_pow, abs_pow,
      show |((-1:ℤ):ℝ)| = 1 by simp, one_pow, one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (by norm_num) _
  have hw := wide_of (K := K) 64 r2 di s N0 γ t s0 γ0 t0 t1 (by rwa [Nat.cast_ofNat])
  rw [Nat.cast_ofNat, ← hβ, show 2 * π / (64 * s^2) = 2 * π * (1 / s^2) / ((32 + 32 : ℕ) : ℝ) by push_cast; field_simp] at hw
  refine cls_of_coset_bound _ z' _ n hn hq _ N0 (dg_embed_point hμ (by positivity) _ (by norm_num) _ bij (fun ρ => ?_) N0 β β1 hw) n0
  have := parseval (hζ.powerBasis ℚ) (by rw [dm, IsPrimitiveRoot.powerBasis_gen]; exact z) _ dm ρ
  rw [IsPrimitiveRoot.powerBasis_gen] at this
  rw [← this]
  have e : ((evd hζ.toInteger ρ : 𝓞 K) : K) = evd ζ ρ := by
    change algebraMap (𝓞 K) K _ = _
    simp only [evd, map_sum, map_mul, map_intCast, map_pow]; rfl
  rw [e]
end CosetMass
#print axioms CosetMass.cls
#print axioms CosetMass.dg_embed_point
#print axioms CosetMass.parseval
