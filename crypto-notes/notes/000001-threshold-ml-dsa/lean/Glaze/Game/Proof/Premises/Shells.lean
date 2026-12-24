import Glaze.Game.Proof.Premises.Chi
import Common.HintMlwe.Proof.Kernel
/-! # The shells of the radius -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal
open Pingo.Scores (tail)
open Pingo.Scores.Proof (tail_lt tail_sub tail_anti exists_radius chi_Iic_zero spread_le)
open scoped RealInnerProductSpace

instance : IsProbabilityMeasure (chiLaw 257) := chiLaw_prob (by norm_num)
instance : IsProbabilityMeasure (sphereLaw 257) := sphereLaw_prob (by norm_num)

/-! ## Levels and ends -/
theorem levelAt_step {s : ℕ} (h : s < 63) : levelAt (s + 1) - levelAt s =
    if s = 0 then 1 / 32 - 2⁻¹ ^ 78 else if s < 31 then 1 / 32 else if s < 62 then 1 / 1024 else 1 / 1024 - 2⁻¹ ^ 78 := by
  rcases (by omega : s = 0 ∨ s = 31 ∨ s = 62 ∨ (s ≠ 0 ∧ s ≠ 31 ∧ s ≠ 62)) with rfl | rfl | rfl | h
  iterate 3 norm_num [levelAt]
  unfold levelAt
  split_ifs <;> first | contradiction | omega | (push_cast; ring1)
theorem levelAt_pos {s : ℕ} (h : s < 63) : 0 < levelAt (s + 1) - levelAt s := by
  rw [levelAt_step h]; split_ifs <;> norm_num
theorem levelAt_mem (s : ℕ) : 0 < levelAt s ∧ levelAt s < 1 := by
  unfold levelAt
  split_ifs with a b c
  · norm_num
  · have : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero a
    have : (s : ℝ) ≤ 31 := by exact_mod_cast b
    constructor <;> linarith
  · have : (31 : ℝ) < s := by exact_mod_cast not_le.1 b
    have : (s : ℝ) ≤ 62 := by exact_mod_cast c
    constructor <;> linarith
  · norm_num

theorem chi_Iic (r : ℝ) : (chiLaw 257).real (Set.Iic r) = 1 - tail 257 r := by
  rw [tail, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; ring

/-- The end of a shell has the tail chance that its level leaves. -/
theorem end_spec (s : ℕ) : 0 ≤ endAt s ∧ tail 257 (endAt s) = 1 - levelAt s := by
  have l := levelAt_mem s
  obtain ⟨r, r0, e⟩ := exists_radius (n := 257) (by norm_num) (t := 1 - levelAt s) (by linarith) (by linarith)
  have : endAt s = r := IsLeast.csInf_eq ⟨by rw [Set.mem_setOf_eq, chi_Iic, e]; linarith, fun x hx => not_lt.1 fun h => by
    rw [Set.mem_setOf_eq, chi_Iic] at hx
    rcases le_total 0 x with x0 | x0
    · linarith [tail_lt (n := 257) (by norm_num) x0 h]
    · linarith [tail_anti (n := 257) (by norm_num) x0, Pingo.Scores.Proof.tail_zero (n := 257) (by norm_num)]⟩
  rw [this]; exact ⟨r0, e⟩

theorem endAt_lt {s : ℕ} (h : s < 63) : endAt s < endAt (s + 1) := not_le.1 fun c => by
  linarith [tail_anti (n := 257) (by norm_num) c, (end_spec s).2, (end_spec (s + 1)).2, levelAt_pos h]

/-- The chi distribution gives each shell the difference of its levels. -/
theorem chi_shell {s : ℕ} (h : s < 63) : chiLaw 257 (Set.Ico (endAt s) (endAt (s + 1))) = .ofReal (levelAt (s + 1) - levelAt s) := by
  haveI := chi_nullSingleton 257
  rw [measure_congr Ico_ae_eq_Ioc, ← ofReal_measureReal, ← tail_sub (by norm_num) (endAt_lt h).le, (end_spec _).2, (end_spec _).2]
  congr 1; ring
theorem shell_lt (j j' : ZMod 32) : shell j j' < 63 := by
  have := j'.val_lt
  unfold shell; split_ifs <;> omega
theorem within_prob {s : ℕ} (h : s < 63) : IsProbabilityMeasure (within s) :=
  cond_isProbabilityMeasure (by rw [chi_shell h]; exact (ENNReal.ofReal_pos.2 (levelAt_pos h)).ne')
theorem shells_prob : IsProbabilityMeasure shells := ⟨by
  have (j : ZMod 32 × ZMod 32) : within (shell j.1 j.2) Set.univ = 1 := (within_prob (shell_lt _ _)).measure_univ
  simp only [shells, Measure.finset_sum_apply, Measure.smul_apply, this, smul_eq_mul, mul_one, sum_const, card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  exact_mod_cast ENNReal.mul_inv_cancel (a := 1024) (by norm_num) (by norm_num)⟩

/-! ## The true radius -/
/-- The chi distribution on one shell. -/
def piece (s : ℕ) : Measure ℝ := (chiLaw 257).restrict (Set.Ico (endAt s) (endAt (s + 1)))

theorem sum_piece {k : ℕ} (h : k ≤ 63) : endAt 0 ≤ endAt k ∧
    ∑ s ∈ range k, piece s = (chiLaw 257).restrict (Set.Ico (endAt 0) (endAt k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have c := (endAt_lt (s := k) h).le
    refine ⟨a.trans c, ?_⟩
    rw [sum_range_succ, b, piece, ← Measure.restrict_union (Set.Ico_disjoint_Ico_same) measurableSet_Ico, Set.Ico_union_Ico_eq_Ico a c]

/-- Each of the first 31 shells has 32 pairs of indices, and each of the others has one. -/
theorem sum_shell {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j : ZMod 32 × ZMod 32, f (shell j.1 j.2) = ∑ s ∈ range 63, (if s < 31 then 32 else 1) • f s := by
  have : ∀ s ∈ range 63, #{j : ZMod 32 × ZMod 32 | shell j.1 j.2 = s} = if s < 31 then 32 else 1 := by decide +kernel
  rw [← sum_fiberwise_of_maps_to (g := fun j : ZMod 32 × ZMod 32 => shell j.1 j.2) fun j _ => mem_range.2 (shell_lt _ _)]
  refine sum_congr rfl fun s hs => ?_
  rw [← this s hs, ← sum_const]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]

theorem smul_within {s : ℕ} (h : s < 63) : (if s < 31 then 32 else 1) • (1024 : ℝ≥0∞)⁻¹ • within s = piece s +
    ((if s = 0 then ENNReal.ofReal (2⁻¹ ^ 78 / (1 / 32 - 2⁻¹ ^ 78)) • piece s else 0) +
      if s = 62 then ENNReal.ofReal (2⁻¹ ^ 78 / (1 / 1024 - 2⁻¹ ^ 78)) • piece s else 0) := by
  have key (k : ℕ) (d x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) (e : k * (1024⁻¹ * d⁻¹) = 1 + x) :
      k • (1024 : ℝ≥0∞)⁻¹ • (ENNReal.ofReal d)⁻¹ • piece s = piece s + ENNReal.ofReal x • piece s := by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, smul_smul, ← ENNReal.ofReal_inv_of_pos hd, ← ENNReal.ofReal_ofNat 1024,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc, e, ENNReal.ofReal_add zero_le_one hx, add_smul, ENNReal.ofReal_one, one_smul]
  rw [within, ProbabilityTheory.cond, chi_shell h, levelAt_step h]
  split_ifs <;> first | omega | skip
  · rw [add_zero]; exact key 32 _ _ (by norm_num) (by norm_num) (by norm_num)
  · simpa [piece] using key 32 (1 / 32) 0 (by norm_num) (by norm_num) (by norm_num)
  · simpa [piece] using key 1 (1 / 1024) 0 (by norm_num) (by norm_num) (by norm_num)
  · rw [zero_add]; exact key 1 _ _ (by norm_num) (by norm_num) (by norm_num)

/-- The true radius: the chi distribution between the ends, and a little more on the two outer shells. -/
theorem shells_eq : shells = inner + extra := by
  rw [shells, sum_shell fun s => (1024 : ℝ≥0∞)⁻¹ • within s, sum_congr rfl fun s hs => smul_within (mem_range.1 hs),
    sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', (sum_piece le_rfl).2, if_pos (by simp), if_pos (by simp)]
  rfl
theorem inner_le : inner ≤ chiLaw 257 := Measure.restrict_le_self
theorem extra_le : extra ≤ ENNReal.ofReal (2 ^ (-67.9 : ℝ)) • chiLaw 257 := by
  have a : (1.04 : ℝ) ≤ 2 ^ (0.1 : ℝ) := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
    rw [← rpow_natCast (2 ^ _), ← rpow_mul (by norm_num)]; norm_num)
  have b : (2 : ℝ) ^ (-67.9 : ℝ) = 2 ^ (0.1 : ℝ) * 2⁻¹ ^ 68 := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg (by norm_num), ← rpow_add (by norm_num)]; norm_num
  refine Measure.le_iff'.2 fun s => ?_
  simp only [extra, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  refine (add_le_add (mul_le_mul_right (Measure.restrict_le_self s) _) (mul_le_mul_right (Measure.restrict_le_self s) _)).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num), b]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_trans (by norm_num) (mul_le_mul_of_nonneg_right a (by norm_num)))) _
theorem extra_univ : extra Set.univ = 2⁻¹ ^ 77 := by
  simp only [extra, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  rw [chi_shell (s := 0) (by norm_num), chi_shell (s := 62) (by norm_num), levelAt_step (by norm_num), levelAt_step (by norm_num),
    if_pos rfl, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
  congr 1; norm_num

/-! ## Tails -/
theorem exp_nat_le (k : ℕ) : exp k ≤ 2.72 ^ k := by
  rw [← exp_one_pow]; exact pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) _
theorem exp_neg_nat_le (k : ℕ) : exp (-k) ≤ 0.4 ^ k := by
  rw [exp_neg, ← exp_one_pow, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le)) _

set_option exponentiation.threshold 300 in
/-- Crude bounds on the outer ends, by Chernoff's inequality. -/
theorem ends_mem : 8 ≤ endAt 0 ∧ endAt 63 ≤ 25 := by
  constructor <;> refine not_lt.1 fun c => ?_
  · have a := chi_tail 256 (a := 2) (c := -(96 : ℕ)) (by norm_num) (measurableSet_Iic (a := 8)) fun r hr r0 => by
      have : r ≤ 8 := hr
      push_cast; nlinarith
    have b : (chiLaw 257).real (Set.Iic 8) ≤ 2.72 ^ 96 * 2⁻¹ ^ 257 := ENNReal.toReal_le_of_le_ofReal (by positivity)
      (a.trans (ENNReal.ofReal_le_ofReal (by rw [neg_neg]; exact mul_le_mul_of_nonneg_right (exp_nat_le 96) (by positivity))))
    have d : (2.72 : ℝ) ^ 96 * 2⁻¹ ^ 257 < levelAt 0 := by rw [levelAt, if_pos rfl]; norm_num
    rw [chi_Iic] at b
    linarith [tail_anti (n := 257) (by norm_num) c.le, (end_spec 0).2]
  · have a := chi_tail 256 (a := 2 / 3) (c := (173 : ℕ)) (by norm_num) (measurableSet_Ioi (a := 25)) fun r hr r0 => by
      have : 25 < r := hr
      push_cast; nlinarith
    have b : tail 257 25 ≤ 0.4 ^ 173 * (2 / 3)⁻¹ ^ 257 := ENNReal.toReal_le_of_le_ofReal (by positivity)
      (a.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (exp_neg_nat_le 173) (by positivity))))
    have d : (0.4 : ℝ) ^ 173 * (2 / 3)⁻¹ ^ 257 < 1 - levelAt 63 := by norm_num [levelAt]
    linarith [tail_anti (n := 257) (by norm_num) c.le, (end_spec 63).2]
set_option exponentiation.threshold 300 in
/-- The radius is rarely short. -/
theorem chi_short : chiLaw 257 (Set.Iic 10) ≤ 2⁻¹ ^ 40 := by
  refine (chi_tail 256 (a := 2) (c := -(150 : ℕ)) (by norm_num) measurableSet_Iic fun r hr r0 => ?_).trans ?_
  · have : r ≤ 10 := hr
    push_cast; nlinarith
  · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_pow (by norm_num), neg_neg]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (exp_nat_le 150) (by positivity)).trans (by norm_num))

/-! ## Spherical latents -/
theorem spherical_chi : spherical (chiLaw 257) = stdGaussian (Vec 257) := polar 257 (by norm_num)
theorem spherical_add (ν ν' : Measure ℝ) [SFinite ν] [SFinite ν'] : spherical (ν + ν') = spherical ν + spherical ν' := by
  rw [spherical, Measure.add_prod, Measure.map_add _ _ (by fun_prop)]; rfl
theorem spherical_le {ν ν' : Measure ℝ} [SFinite ν] [SFinite ν'] {k : ℝ≥0∞} (h : ν ≤ k • ν') : spherical ν ≤ k • spherical ν' :=
  spread_le (by norm_num) (.refl ℝ _) h
theorem lintegral_spherical (ν : Measure ℝ) {G : Vec 257 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ g, G g ∂spherical ν = ∫⁻ r, ∫⁻ u, G (r • u) ∂sphereLaw 257 ∂ν := by
  rw [spherical, lintegral_map hG (by fun_prop), lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
/-- For every twist the latent is spherical with the true radius. -/
theorem mean_source {R : Rotation} (w : Twist R) {G : Vec 257 → ℝ≥0∞} (hG : Measurable G) :
    mean (Common.unif (ZMod 32 × ZMod 32)) (fun j => ∫⁻ z, G (latentOf w z) ∂source w j) = ∫⁻ g, G g ∂spherical shells := by
  have one (j : ZMod 32 × ZMod 32) : ∫⁻ z, G (latentOf w z) ∂source w j =
      ∫⁻ r, ∫⁻ u, G (r • u) ∂sphereLaw 257 ∂within (shell (j + (w.shift, w.shift')).1 (j + (w.shift, w.shift')).2) := by
    haveI := within_prob (shell_lt (j.1 + w.shift) (j.2 + w.shift'))
    rw [source, lintegral_prod_symm _ (Measurable.aemeasurable (by unfold latentOf; fun_prop))]
    refine lintegral_congr fun r => ?_
    conv_rhs => rw [← sphereInvariant 257 (R.exact w.word)]
    rw [lintegral_map (by fun_prop) (by fun_prop)]; rfl
  simp only [one]
  rw [lintegral_spherical _ hG, shells, lintegral_finset_sum_measure]
  refine (mean_unif_equiv (Equiv.addRight (w.shift, w.shift'))
    fun j => ∫⁻ r, ∫⁻ u, G (r • u) ∂sphereLaw 257 ∂within (shell j.1 j.2)).trans ?_
  simp only [mean_unif, lintegral_smul_measure, smul_eq_mul, ← mul_sum, Fintype.card_prod, ZMod.card]
  rw [div_eq_mul_inv, mul_comm]; norm_num
theorem norm_key {d m : ℕ} (P : Glaze.Party d m) (h : ‖P.kc‖ ≤ P.len) : ‖P.key‖ = P.len := by
  rw [← pow_left_inj₀ (norm_nonneg _) ((norm_nonneg _).trans h) two_ne_zero, ← real_inner_self_eq_norm_sq, inner_vec]
  simp only [Party.key, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hkc : ‖P.kc‖ ^ 2 = ∑ i, WithLp.ofLp P.kc i * WithLp.ofLp P.kc i := by
    rw [← real_inner_self_eq_norm_sq, inner_vec]; rfl
  rw [Party.pad, mul_self_sqrt (by nlinarith [norm_nonneg P.kc]), ← hkc]; ring
/-- The padded score of a spherical latent reads `B` alone. -/
theorem lintegral_padded_spherical (P : Glaze.Party (11 * 256) 256) (h : ‖P.kc‖ ≤ P.len) (ν : Measure ℝ) [SFinite ν]
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) : ∫⁻ g, ψ (P.padded g) ∂spherical ν =
      ∫⁻ p, ψ (-(p.1 * P.len * p.2 0) - P.len ^ 2 / 2) ∂ν.prod (sphereLaw 257) := by
  have B0 := (norm_nonneg _).trans h
  have k : ‖-P.key‖ = P.len := by rw [norm_neg, norm_key P h]
  rw [lintegral_spherical _ (by unfold Party.padded; fun_prop), lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_congr fun r => ?_
  have m : Measurable fun t : ℝ => ψ (-(r * t) - P.len ^ 2 / 2) := by fun_prop
  have e := congrArg (∫⁻ t, ψ (-(r * t) - P.len ^ 2 / 2) ∂·) (sphereLaw_map_inner 256 _ _ k B0)
  rw [projLaw, lintegral_map m (by fun_prop), lintegral_map m (by fun_prop)] at e
  simpa only [Party.padded, inner_neg_left, neg_neg, real_inner_smul_right, mul_assoc] using e
/-- With an uncut radius the score is normal. -/
theorem freeMass_chi {B : ℝ} (n : ℤ) :
    freeMass B (chiLaw 257) n = ∫⁻ t, dithered t n ∂gaussianReal (-B ^ 2 / 2) (B ^ 2).toNNReal := by
  have m : Measurable fun θ => dithered θ n := (HintMlwe.measurable_gauss _ n).comp (by fun_prop)
  have e : gaussianReal (-B ^ 2 / 2) (B ^ 2).toNNReal = ((chiLaw 257).prod (sphereLaw 257)).map
      fun p => -(p.1 * B * p.2 0) - B ^ 2 / 2 := by
    have a : (fun p : ℝ × Vec 257 => -(p.1 * B * p.2 0) - B ^ 2 / 2) =
        (· - B ^ 2 / 2) ∘ (-B * ·) ∘ (fun g : Vec 257 => g 0) ∘ fun p => p.1 • p.2 := by
      funext p; simp; ring
    have b : (stdGaussian (Vec 257)).map (fun g => g 0) = gaussianReal 0 1 := by
      rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
      exact (measurePreserving_eval _ 0).map_eq
    rw [a, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), polar 257 (by norm_num), b, gaussianReal_map_const_mul,
      gaussianReal_map_sub_const]
    congr 1
    · ring
    · ext; simp [sq_nonneg]
  rw [e, lintegral_map m (by fun_prop)]; rfl

end Glaze.Game.Prem
