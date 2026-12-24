import Ml87.Glaze.JointTest.Proof.NonceNormal
import Ml87.Glaze.JointTest.Proof.NonceMix
import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Common.Tools.Given
-- A copy of `JointTest.Proof.NonceLaw`, cut to what is used here, with no constant changed.
/-! # The nonce on the integers: masses, images and the padded score -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory ProbabilityTheory Real Matrix Finset Classical Glaze
open Common hiding Vec
open Common.Lattice (form gaussMat wt lattice)
open scoped ENNReal
variable {d n m : ℕ} {W : Type} {I : Images d W} {S : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}

/-- The sum of `φ_S` around `u` over the integer vectors with an image in `G`. -/
def sumOver (I : Images d W) (S : Matrix (Fin d) (Fin d) ℝ) (G : Finset W) (u : Fin d → ℝ) : ℝ≥0∞ :=
  ∑' y, if I.image y ∈ G then .ofReal (normal S fun i => y i - u i) else 0

theorem over_eq (G : Finset W) (u : Fin d → ℝ) :
    sumOver I S G u = ∑ w ∈ G, ∑' y, if I.image y = w then .ofReal (normal S fun i => y i - u i) else 0 := by
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact tsum_congr fun y => by rw [sum_ite_eq]

theorem over_mem (h : I.Smooth S η) (G : Finset W) (u : Fin d → ℝ) :
    .ofReal ((1 - η) * (I.share * #G)) ≤ sumOver I S G u ∧ sumOver I S G u ≤ .ofReal ((1 + η) * (I.share * #G)) := by
  have e : ∀ a : ℝ, ENNReal.ofReal (a * (I.share * #G)) = ∑ _w ∈ G, .ofReal (a * I.share) := fun a => by
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
  rw [over_eq, e, e]
  exact ⟨sum_le_sum fun w _ => (h.2.2 u w).1, sum_le_sum fun w _ => (h.2.2 u w).2⟩

theorem smooth_nonneg (h : I.Smooth S η) (h1 : η < 1) : 0 ≤ η := by
  obtain ⟨w, -⟩ := h.2.1
  have a := (h.2.2 0 w).1.trans (h.2.2 0 w).2
  have p : 0 < (1 - η) * I.share := mul_pos (by linarith) h.1
  rw [ENNReal.ofReal_le_ofReal_iff'] at a
  rcases a with a | a <;> nlinarith [h.1]

theorem size_pos (h : I.Smooth S η) {G : Finset W} (hG : G.Nonempty) : 0 < I.share * #G :=
  mul_pos h.1 (Nat.cast_pos.2 hG.card_pos)

theorem over_ne (h : I.Smooth S η) (h1 : η < 1) {G : Finset W} (hG : G.Nonempty) (u : Fin d → ℝ) :
    sumOver I S G u ≠ 0 ∧ sumOver I S G u ≠ ⊤ :=
  ⟨((ENNReal.ofReal_pos.2 (mul_pos (by linarith) (size_pos h hG))).trans_le (over_mem h G u).1).ne',
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (over_mem h G u).2⟩

/-- The discrete Gaussian, given that the image lies in `G`. -/
theorem given_apply' [Finite W] (hS : S.PosDef) (h : I.Smooth S η) (h1 : η < 1) {G : Finset W} (hG : G.Nonempty)
    (u : Fin d → ℝ) (y : Fin d → ℤ) : given (gaussMat S⁻¹ u) (fun y => I.image y ∈ G) y =
      (if I.image y ∈ G then .ofReal (normal S fun i => y i - u i) else 0) * (sumOver I S G u)⁻¹ := by
  haveI := Fintype.ofFinite W
  have c := scale_pos hS
  set k := ENNReal.ofReal √((2 * π) ^ d * S.det)
  have k0 : k ≠ 0 := by simpa [k] using c
  have w : ∀ y, wt S⁻¹ u y = .ofReal (normal S fun i => y i - u i) * k := fun y => by
    rw [← ENNReal.ofReal_mul (normal_nonneg _ _), normal, div_mul_cancel₀ _ c.ne']; rfl
  have l : lattice S⁻¹ u = sumOver I S univ u * k := by
    rw [Lattice.lattice_eq, sumOver, ← ENNReal.tsum_mul_right]; simp only [w, mem_univ, if_true]
  obtain ⟨t0, t1⟩ := over_ne h h1 (hG.mono (subset_univ G)) u
  have g : ∀ y, gaussMat S⁻¹ u y = .ofReal (normal S fun i => y i - u i) * (sumOver I S univ u)⁻¹ := fun y => by
    rw [Lattice.gaussMat_apply (by rw [l]; exact ENNReal.mul_ne_top t1 ENNReal.ofReal_ne_top), w, l,
      ENNReal.mul_div_mul_right _ _ k0 ENNReal.ofReal_ne_top, div_eq_mul_inv]
  have e : (gaussMat S⁻¹ u).toOuterMeasure {y | I.image y ∈ G} = sumOver I S G u * (sumOver I S univ u)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, sumOver, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, g, ite_mul, zero_mul]
  obtain ⟨s0, s1⟩ := over_ne h h1 hG u
  rw [given_apply (by rw [e]; exact mul_ne_zero s0 (ENNReal.inv_ne_zero.2 t1)), e, g,
    ENNReal.mul_inv (.inl s0) (.inl s1), inv_inv]
  split_ifs
  · rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel t0 t1, mul_one]
  · simp

theorem inv_over_mem (h : I.Smooth S η) (h1 : η < 1) {G : Finset W} (hG : G.Nonempty) (u : Fin d → ℝ) :
    .ofReal ((1 + η) * (I.share * #G))⁻¹ ≤ (sumOver I S G u)⁻¹ ∧ (sumOver I S G u)⁻¹ ≤ .ofReal ((1 - η) * (I.share * #G))⁻¹ := by
  have := smooth_nonneg h h1
  have := size_pos h hG
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (mul_pos (by linarith) this)]
  exact ⟨ENNReal.inv_le_inv.2 (over_mem h G u).2, ENNReal.inv_le_inv.2 (over_mem h G u).1⟩

variable [Finite W] {P : Party d m}

theorem nonceLaw_apply (hn : (noise P).PosDef) (h : I.Smooth (noise P) η) (h1 : η < 1) (g : Vec (m + 1)) (y : Fin d → ℤ) :
    nonceLaw I P g y = (if I.image y ∈ I.good then .ofReal (normal (noise P) ((fun i => (y i : ℝ)) - wide P *ᵥ g.ofLp)) else 0) *
      (sumOver I (noise P) I.good (wide P *ᵥ g.ofLp))⁻¹ := by
  rw [nonceLaw, given_apply' hn h h1 h.2.1, wide_mulVec]; rfl

theorem measurable_nonceLaw (hn : (noise P).PosDef) (h : I.Smooth (noise P) η) (h1 : η < 1) (y : Fin d → ℤ) :
    Measurable fun g => nonceLaw I P g y := by
  simp only [nonceLaw_apply hn h h1]
  refine Measurable.mul ?_ (Measurable.inv (Measurable.tsum fun z => ?_)) <;> split_ifs
  exacts [measurable_density P _, measurable_const, measurable_density P _, measurable_const]

theorem nonceLaw_zero (hn : (noise P).PosDef) (h : I.Smooth (noise P) η) (h1 : η < 1) (g : Vec (m + 1)) {y : Fin d → ℤ}
    (hy : I.image y ∉ I.good) : nonceLaw I P g y = 0 := by rw [nonceLaw_apply hn h h1, if_neg hy, zero_mul]

/-- A mean over the latent, with the normaliser of the nonce at its two ends. -/
theorem lintegral_nonceLaw_mem (hn : (noise P).PosDef) (h : I.Smooth (noise P) η) (h1 : η < 1) (μ : Measure (Vec (m + 1)))
    (F : Vec (m + 1) → ℝ≥0∞) {y : Fin d → ℤ} (hy : I.image y ∈ I.good) :
    let x := ∫⁻ g, .ofReal (normal (noise P) ((fun i => (y i : ℝ)) - wide P *ᵥ g.ofLp)) * F g ∂μ
    .ofReal ((1 + η) * (I.share * #I.good))⁻¹ * x ≤ ∫⁻ g, nonceLaw I P g y * F g ∂μ ∧
      ∫⁻ g, nonceLaw I P g y * F g ∂μ ≤ .ofReal ((1 - η) * (I.share * #I.good))⁻¹ * x := by
  intro x
  simp only [x, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, nonceLaw_apply hn h h1, if_pos hy]
  constructor <;> refine lintegral_mono fun g => ?_
  · rw [← mul_assoc, mul_comm (ENNReal.ofReal _)]
    exact mul_le_mul_left (mul_le_mul_right (inv_over_mem h h1 h.2.1 _).1 _) _
  · rw [← mul_assoc, mul_comm (ENNReal.ofReal ((1 - η) * _)⁻¹)]
    exact mul_le_mul_left (mul_le_mul_right (inv_over_mem h h1 h.2.1 _).2 _) _

theorem paddedNonce : PaddedNonce := by
  intro d m W _ I η P h1 ⟨ok, hn, h⟩
  refine ⟨gap_nonneg P ok, measurable_nonceLaw hn h h1, fun ψ hψ y hy => ?_⟩
  have a := lintegral_nonceLaw_mem hn h h1 (stdGaussian _) (fun g => ψ (P.padded g)) hy
  have := smooth_nonneg h h1
  have e : ∀ b : ℝ, 0 < b → ENNReal.ofReal b⁻¹ * .ofReal (normal P.cov (fun i => y i) / (I.share * #I.good)) =
      .ofReal (b * (I.share * #I.good))⁻¹ * .ofReal (normal P.cov fun i => y i) := fun b hb => by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hb).le, ← ENNReal.ofReal_mul' (normal_nonneg _ _)]
    congr 1; rw [mul_inv]; ring
  simp only [lintegral_padded P ok hn _ hψ] at a
  simp only [← mul_assoc, e _ (show 0 < 1 + η by linarith), e _ (show 0 < 1 - η by linarith)] at a ⊢
  exact a

/-- The mass of an image, given the latent. -/
theorem image_apply (hn : (noise P).PosDef) (h : I.Smooth (noise P) η) (h1 : η < 1) (g : Vec (m + 1)) (w : W) :
    (nonceLaw I P g).map I.image w = if w ∈ I.good then
      sumOver I (noise P) {w} (wide P *ᵥ g.ofLp) * (sumOver I (noise P) I.good (wide P *ᵥ g.ofLp))⁻¹ else 0 := by
  rw [PMF.map_apply]
  split_ifs with hw
  · rw [sumOver, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    by_cases e : w = I.image y
    · rw [if_pos e, nonceLaw_apply hn h h1, if_pos (e ▸ hw), if_pos (mem_singleton.2 e.symm)]; rfl
    · rw [if_neg e, if_neg fun c => e (mem_singleton.1 c).symm, zero_mul]
  · exact ENNReal.tsum_eq_zero.2 fun y => by
      split_ifs with e
      exacts [nonceLaw_zero hn h h1 g (e ▸ hw), rfl]

theorem image_le (hn : (noise P).PosDef) (h : I.Smooth (noise P) η) (h1 : η < 1) (g : Vec (m + 1)) (w : W) :
    (nonceLaw I P g).map I.image w ≤ .ofReal (smoothFactor η / #I.good) := by
  rw [image_apply hn h h1]
  split_ifs
  · have := smooth_nonneg h h1; have := h.1
    have c : (0 : ℝ) < #I.good := Nat.cast_pos.2 h.2.1.card_pos
    refine (mul_le_mul' (over_mem h {w} _).2 (inv_over_mem h h1 h.2.1 _).2).trans_eq ?_
    have : 0 < 1 - η := by linarith
    rw [← ENNReal.ofReal_mul (by positivity), smoothFactor, card_singleton, Nat.cast_one]
    congr 1; field_simp
  · exact zero_le

theorem imageFlat : ImageFlat := by
  intro d m W _ I η P g some h1 hn h
  have e0 := smooth_nonneg h h1; have s0 := h.1
  have c : (0 : ℝ) < #I.good := Nat.cast_pos.2 some.card_pos
  have e1 : 0 < 1 - η := by linarith
  have f : 0 < smoothFactor η := div_pos (by linarith) e1
  have u : ((#I.good : ℝ≥0∞))⁻¹ = .ofReal ((#I.good : ℝ))⁻¹ := by rw [ENNReal.ofReal_inv_of_pos c, ENNReal.ofReal_natCast]
  constructor <;> intro w <;> rw [PMF.uniformOfFinset_apply] <;> split_ifs with hw
  · rw [u, ← ENNReal.ofReal_mul f.le]; exact image_le hn h h1 g w
  · rw [image_apply hn h h1, if_neg hw]; exact zero_le
  · rw [image_apply hn h h1, if_pos hw]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul' (over_mem h {w} _).1 (inv_over_mem h h1 some _).1) _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul f.le, u, smoothFactor, card_singleton, Nat.cast_one]
    congr 1; field_simp
  · exact zero_le

omit [Finite W] in
/-- Smoothing passes to each larger covariance. -/
theorem smooth_add (hS : S.PosDef) (h : I.Smooth S η) (L : Matrix (Fin d) (Fin n) ℝ) : I.Smooth (S + L * Lᵀ) η := by
  refine ⟨h.1, h.2.1, fun u w => ?_⟩
  have e : (∑' y, if I.image y = w then ENNReal.ofReal (normal (S + L * Lᵀ) fun i => y i - u i) else 0) =
      ∫⁻ g, (∑' y, if I.image y = w then .ofReal (normal S fun i => y i - (u + L *ᵥ g.ofLp) i) else 0) ∂stdGaussian (Vec n) := by
    have k : ∀ (y : Fin d → ℤ) (g : Vec n), (fun i => y i - (u + L *ᵥ g.ofLp) i) = (fun i => y i - u i) - L *ᵥ g.ofLp :=
      fun y g => funext fun i => by simp only [Pi.add_apply, Pi.sub_apply]; ring
    simp only [k]
    rw [lintegral_tsum fun y => ?_]
    · refine tsum_congr fun y => ?_
      split_ifs
      exacts [(normal_mix hS L _).symm, lintegral_zero.symm]
    · split_ifs
      exacts [((measurable_normal_sub S L).comp (f := fun g : Vec n => (fun i => y i - u i, g)) (by fun_prop)).aemeasurable,
        aemeasurable_const]
  simp only [e]
  constructor
  · exact le_trans (by simp) (lintegral_mono fun g => (h.2.2 _ w).1)
  · exact (lintegral_mono fun g => (h.2.2 _ w).2).trans (by simp)

theorem cosetMass : CosetMass := by
  intro d m W _ I η P h1 ⟨ok, hn, h⟩
  have s : I.Smooth P.cov η := noise_add P ▸ smooth_add hn h (wide P)
  refine ⟨s, fun w => ?_⟩
  have b := over_mem s {w} (-P.shift.ofLp)
  obtain ⟨n0, n1⟩ := over_ne s h1 (singleton_nonempty w) (-P.shift.ofLp)
  have e0 := smooth_nonneg h h1; have s0 := h.1
  rw [card_singleton, Nat.cast_one, mul_one] at b
  refine ⟨(sumOver I P.cov {w} (-P.shift.ofLp)).toReal, (ENNReal.ofReal_le_iff_le_toReal n1).1 b.1,
    ENNReal.toReal_le_of_le_ofReal (by positivity) b.2, fun y => ?_⟩
  have g := given_apply' ok.1 s h1 (singleton_nonempty w) (-P.shift.ofLp) y
  simp only [mem_singleton, Pi.neg_apply, sub_neg_eq_add] at g
  rw [onCoset, g]
  split_ifs
  · rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos n0 n1), ENNReal.ofReal_toReal n1, div_eq_mul_inv]
  · exact zero_mul _

end JointTest.Proof
