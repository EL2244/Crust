import Pingo.Scores.Proof.Fixed.Threshold
import Pingo.Scores.Proof.Product

/-! # The radius, and the real behind it -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory ProbabilityTheory Finset Classical Real Glaze Pingo.Scores.Proof
open Pingo.Squares (lowEnd highEnd)
open Common hiding Vec
open scoped ENNReal

theorem mean_given {β : Type} {p : PMF β} {E : β → Prop} (h : mean p (fun x => ind (E x)) ≠ 0) (φ : β → ℝ≥0∞) :
    mean (given p E) φ = (mean p fun x => ind (E x))⁻¹ * mean p fun x => ind (E x) * φ x := by
  rw [mean_ind] at h ⊢
  rw [mean, mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [given_apply h]
  by_cases c : E x <;> simp [c, ind, mul_comm, mul_left_comm, mul_assoc]

/-- The value of a real under a measure, and the real given its value. -/
theorem behind_of_radius {ν : Measure ℝ} {X : ℝ → ℤ} (mX : Measurable X) {P : PMF ℤ} (h : ∀ x, P x = ν (X ⁻¹' {x})) :
    ∃ behind : ℤ → Measure ℝ, (∀ x, IsProbabilityMeasure (behind x)) ∧ (∀ t, MeasurableSet t → mean P (fun x => behind x t) = ν t) ∧
      ∀ x ∈ P.support, ∀ Q : ℝ → Prop, (∀ᵐ ϱ ∂ν, Q ϱ) → ∀ᵐ ϱ ∂(behind x), X ϱ = x ∧ Q ϱ := by
  have ms := fun x => mX (measurableSet_singleton x)
  refine ⟨fun x => if P x = 0 then .dirac 0 else ν[|X ⁻¹' {x}], fun x => ?_, fun t ht => ?_, fun x hx Q hQ => ?_⟩
  · dsimp only
    split_ifs with c
    exacts [inferInstance, cond_isProbabilityMeasure_of_finite (h x ▸ c) (h x ▸ P.apply_ne_top x)]
  · have u : t = ⋃ x, X ⁻¹' {x} ∩ t := by ext ϱ; simp
    rw [u, measure_iUnion (fun x y n => Set.disjoint_left.2 fun ϱ a b => n (a.1.symm.trans b.1)) fun x => (ms x).inter ht, ← u, mean]
    refine tsum_congr fun x => ?_
    dsimp only
    split_ifs with c
    · rw [c, zero_mul]; exact (measure_mono_null Set.inter_subset_left (h x ▸ c)).symm
    · rw [cond_apply (ms x), ← h, ← mul_assoc, ENNReal.mul_inv_cancel c (P.apply_ne_top x), one_mul]
  · simp only [if_neg hx]
    exact Filter.Eventually.and (ae_cond_mem (ms x)) (cond_absolutelyContinuous.ae_le hQ)

theorem lintegral_cells {a w : ℝ} (hw : 0 < w) (n : ℕ) (G : ℤ → ℝ≥0∞) :
    ∫⁻ ϱ in Set.Ico a (a + w), G ⌊(n + 1 : ℕ) * ((ϱ - a) / w)⌋ = .ofReal w * mean (interval 0 n) G := by
  have N : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  let J (ϱ : ℝ) : ℤ := ⌊(n + 1 : ℕ) * ((ϱ - a) / w)⌋
  have mJ : Measurable J := Measurable.floor (by fun_prop)
  have cell : ∀ j : ℤ, J ⁻¹' {j} = Set.Ico (a + j * (w / (n + 1 : ℕ))) (a + (j + 1) * (w / (n + 1 : ℕ))) := fun j => by
    ext ϱ
    simp only [J, Set.mem_preimage, Set.mem_singleton_iff, Int.floor_eq_iff, Set.mem_Ico, ← mul_div_assoc, le_div_iff₀ hw,
      div_lt_iff₀ hw, ← le_sub_iff_add_le', ← sub_lt_iff_lt_add', div_le_iff₀ N, lt_div_iff₀ N, mul_comm (ϱ - a)]
  have u : Set.Ico a (a + w) = ⋃ j ∈ Ico (0 : ℤ) (n + 1), J ⁻¹' {j} := by
    ext ϱ
    simp only [J, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop, exists_eq_right', mem_Ico, Set.mem_Ico,
      Int.floor_nonneg, Int.floor_lt, mul_nonneg_iff_of_pos_left N, le_div_iff₀ hw, zero_mul, sub_nonneg]
    rw [show ((n + 1 : ℤ) : ℝ) = (n + 1 : ℕ) by push_cast; rfl, mul_lt_iff_lt_one_right N, div_lt_one hw, sub_lt_iff_lt_add']
  rw [u, lintegral_biUnion_finset (fun x _ y _ c => Set.disjoint_left.2 fun ϱ a b => c (a.symm.trans b))
    fun j _ => mJ (measurableSet_singleton j), mean_interval, ← mul_div_assoc, mul_comm, mul_div_assoc, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [setLIntegral_congr_fun (mJ (measurableSet_singleton j)) (g := fun _ => G j) fun ϱ h => congrArg G h, setLIntegral_const, cell,
    Real.volume_Ico, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos N]
  congr 2; ring

theorem mean_bits (k : ℕ) (G : ℤ → ℝ≥0∞) {a w : ℝ} (hw : 0 < w) :
    ∫⁻ ϱ in Set.Ico a (a + w), G ⌊2 ^ k * ((ϱ - a) / w)⌋ = .ofReal w * mean (bits k) G := by
  have := lintegral_cells (a := a) hw (2 ^ k - 1) G
  rwa [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat] at this

theorem bits_lt (k : ℕ) {h : ℤ} (h0 : 0 ≤ h) (h1 : h ≤ 2 ^ k) : mean (bits k) (fun x => ind (x < h)) = .ofReal (h / 2 ^ k) := by
  have e := mean_bits k (fun x => ind (x < h)) (a := 0) one_pos
  have p : (0 : ℝ) < 2 ^ k := by positivity
  rw [ENNReal.ofReal_one, one_mul] at e
  rw [← e, setLIntegral_congr_fun measurableSet_Ico (g := (Set.Iio (h / 2 ^ k : ℝ)).indicator 1) fun ϱ _ => by
    simp only [ind, Set.indicator_apply, Set.mem_Iio, Int.floor_lt, sub_zero, div_one, lt_div_iff₀' p, Pi.one_apply],
    lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ico_inter_Iio,
    Real.volume_Ico, sub_zero, zero_add, min_eq_right ((div_le_one p).2 (by exact_mod_cast h1))]

theorem density_near {ρ ϱ : ℝ} (h8 : 8 ≤ ρ) (h : ρ ≤ ϱ) (h' : ϱ ≤ ρ + 2⁻¹ ^ 111) (h25 : ϱ ≤ 25) :
    chiDensity 257 ρ ≤ (1 + 2⁻¹ ^ 105) * chiDensity 257 ϱ ∧ (1 - 2⁻¹ ^ 105) * chiDensity 257 ϱ ≤ chiDensity 257 ρ := by
  have r0 : 0 < ϱ := by linarith
  have e1 : (2⁻¹ : ℝ) ^ 105 = 64 * 2⁻¹ ^ 111 := by norm_num
  have e2 : (2⁻¹ : ℝ) ^ 111 ≤ 1 / 100 := by norm_num
  have e3 : (0 : ℝ) < 2⁻¹ ^ 111 := by positivity
  rw [chiDensity, chiDensity, e1]
  generalize (2⁻¹ : ℝ) ^ 111 = δ at *
  constructor
  · have a : exp (-ρ ^ 2 / 2) ≤ (1 + 64 * δ) * exp (-ϱ ^ 2 / 2) := by
      have b : exp (25 * δ) ≤ 1 + 64 * δ := (exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans (by
        rw [div_le_iff₀ (by linarith)]; nlinarith)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right b (exp_pos _).le)
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
    rw [mul_left_comm]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) h _) a (exp_pos _).le (by positivity)
  · have a := one_add_mul_le_pow (a := -(δ / 8)) (by linarith) 256
    have b : (1 + -(δ / 8)) * ϱ ≤ ρ := by nlinarith
    have c := pow_le_pow_left₀ (mul_nonneg (by linarith) r0.le) b 256
    rw [mul_pow] at c
    rw [← mul_assoc]
    refine mul_le_mul ((mul_le_mul_of_nonneg_right (le_trans ?_ a) (by positivity)).trans c) (exp_le_exp.2 (by nlinarith))
      (exp_pos _).le (by positivity)
    push_cast; linarith

theorem chi_eq {s : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ Set.Ioi 0) :
    ∫⁻ x in s, .ofReal (chiDensity 257 x) = .ofReal (chiTotal 257) * chiLaw 257 s := by
  have p := polar_norms (n := 257) (by norm_num)
  rw [chiLaw, Measure.smul_apply, withDensity_apply _ hs, Measure.restrict_restrict hs, Set.inter_eq_left.2 h, chiTotal,
    ENNReal.ofReal_toReal p.2.2.2, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel p.2.2.1 p.2.2.2, one_mul]

variable {l : ℕ} (h : l < 16)
include h

/-- The interval of proposed radii holds nearly all of the shell. -/
theorem inner_mass : (chiLaw 257).real (Set.Ioc (floorOf l) (reach 257 l)) ≤ massOf l ∧ (1 - 2⁻¹ ^ 102) * massOf l ≤
    (chiLaw 257).real (Set.Ioc (lowEnd (reach 257) l / 2 ^ 112) (highEnd (reach 257) l / 2 ^ 112)) := by
  haveI := chiLaw_prob (n := 257) (by norm_num)
  obtain ⟨a1, a2, b1, b2⟩ := ends_mem h
  obtain ⟨f1, f2⟩ := shell_facts h
  have m0 := massOf_pos h
  have c0 := chiTotal_pos (n := 257) (by norm_num)
  have l8 : 8 ≤ floorOf l := le_max_left _ _
  have whole : (chiLaw 257).real (Set.Ioc (edge 257 l) (reach 257 l)) = massOf l := by
    rw [measureReal_def, reach, chi_edges (by norm_num) l.le_succ]; exact ENNReal.toReal_ofReal m0.le
  have thin : ∀ u, floorOf l ≤ u → (chiLaw 257).real (Set.Ioc u (u + 2⁻¹ ^ 112)) ≤ 2⁻¹ ^ 104 * massOf l := fun u hu => by
    have le : u ≤ u + 2⁻¹ ^ 112 := le_add_of_nonneg_right (by positivity)
    have i := intervalIntegral.integral_mono_on (μ := volume) le ((continuous_chiDensity 257).intervalIntegrable _ _)
      (intervalIntegrable_const (c := 256 * (massOf l * chiTotal 257))) fun x hx => by
        have d : 0 ≤ chiDensity 257 x := mul_nonneg (pow_nonneg (by linarith [hx.1]) _) (exp_pos _).le
        have := f2 x (hu.trans hx.1)
        have := mul_le_mul_of_nonneg_left (show 0.22 ≤ reach 257 l - floorOf l by linarith) d
        have := mul_pos m0 c0
        linarith
    rw [chi_Ioc (by norm_num) (by linarith) le, div_le_iff₀ c0]
    refine i.trans_eq ?_
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, show (2⁻¹ : ℝ) ^ 104 = 2⁻¹ ^ 112 * 256 by norm_num]; ring
  have low : (chiLaw 257).real (Set.Ioc (edge 257 l) (floorOf l)) ≤ 2⁻¹ ^ 104 * massOf l := by
    rcases l with _ | l
    · have c1 : chance 1 = 3 / 4 := by norm_num [chance, start, ranks]
      rw [floorOf, edge_zero (by norm_num), max_eq_left (by norm_num), massOf, chance_zero, c1, cut]
      exact below_eight.trans (by norm_num)
    · rw [floorOf, max_eq_right (eight_lt.le.trans (edge_mono (by norm_num) (Nat.le_add_left 1 l))), Set.Ioc_self, measureReal_empty]
      positivity
  refine ⟨(measureReal_mono (Set.Ioc_subset_Ioc_left (le_max_right _ _))).trans_eq whole, ?_⟩
  have sub : Set.Ioc (edge 257 l) (reach 257 l) ⊆ (Set.Ioc (edge 257 l) (floorOf l) ∪ Set.Ioc (floorOf l) (floorOf l + 2⁻¹ ^ 112)) ∪
      (Set.Ioc (lowEnd (reach 257) l / 2 ^ 112) (highEnd (reach 257) l / 2 ^ 112) ∪
        Set.Ioc (reach 257 l - 2⁻¹ ^ 112) (reach 257 l - 2⁻¹ ^ 112 + 2⁻¹ ^ 112)) := fun x hx => by
    simp only [Set.mem_union, Set.mem_Ioc, sub_add_cancel]
    by_contra n
    push Not at n
    have k1 : floorOf l < x := n.1.1 hx.1
    have k2 := n.1.2 k1
    have k3 := n.2.1 (by linarith)
    linarith [n.2.2 (by linarith), hx.2]
  have s := (measureReal_mono (μ := chiLaw 257) sub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  have t1 := thin _ le_rfl
  have t2 := thin (reach 257 l - 2⁻¹ ^ 112) (by linarith [show (2⁻¹ : ℝ) ^ 112 ≤ 0.01 by norm_num])
  rw [whole] at s
  rw [show (2⁻¹ : ℝ) ^ 102 = 4 * 2⁻¹ ^ 104 by norm_num]
  have := mul_pos (pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) 104) m0
  linarith

theorem proposed_mem {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ico (lowEnd (reach 257) l / 2 ^ 112 : ℝ) (lowEnd (reach 257) l / 2 ^ 112 + widthOf l)) :
    let ρ : ℝ := proposed l ⌊2 ^ 128 * ((ϱ - lowEnd (reach 257) l / 2 ^ 112) / widthOf l)⌋ / 2 ^ 112
    floorOf l ≤ ρ ∧ ρ ≤ ϱ ∧ ϱ ≤ ρ + 2⁻¹ ^ 111 ∧ ϱ ≤ 24.018 := by
  obtain ⟨a1, -, -, b2⟩ := ends_mem h
  obtain ⟨w0, w1⟩ := width_mem h
  have l8 : 8 ≤ floorOf l := le_max_left _ _
  have r := reach_le l
  have wp : 0 < widthOf l := by linarith
  have ew : ((highEnd (reach 257) l - lowEnd (reach 257) l : ℤ) : ℝ) = 2 ^ 112 * widthOf l := by
    rw [widthOf]; push_cast; field_simp
  have top : lowEnd (reach 257) l / 2 ^ 112 + widthOf l ≤ reach 257 l := by rw [widthOf, sub_div]; linarith
  intro ρ
  obtain ⟨u, hu⟩ : ∃ u, u = (ϱ - lowEnd (reach 257) l / 2 ^ 112) / widthOf l := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ div_nonneg (sub_nonneg.2 hϱ.1) wp.le
  have e : ϱ = lowEnd (reach 257) l / 2 ^ 112 + widthOf l * u := by rw [hu]; field_simp; ring
  obtain ⟨f1, f2⟩ := floor_mem ((highEnd (reach 257) l - lowEnd (reach 257) l) * ⌊2 ^ 128 * u⌋) 128
  have f0 : (0 : ℝ) ≤ ((highEnd (reach 257) l - lowEnd (reach 257) l) * ⌊2 ^ 128 * u⌋ / 2 ^ 128 : ℤ) := Int.cast_nonneg
    (Int.ediv_nonneg (mul_nonneg (Int.cast_nonneg_iff.1 ((mul_nonneg (pow_nonneg zero_le_two _) wp.le).trans_eq ew.symm))
      (Int.floor_nonneg.2 (mul_nonneg (pow_nonneg zero_le_two _) u0))) (pow_nonneg zero_le_two _))
  have eρ : ρ = lowEnd (reach 257) l / 2 ^ 112 +
      ((highEnd (reach 257) l - lowEnd (reach 257) l) * ⌊2 ^ 128 * u⌋ / 2 ^ 128 : ℤ) / 2 ^ 112 := by
    simp only [ρ, proposed, ← hu, Int.cast_add, add_div]
  rw [Int.cast_mul, ew] at f1 f2
  have j1 := mul_le_mul_of_nonneg_left (Int.floor_le (2 ^ 128 * u)) wp.le
  have j2 := mul_le_mul_of_nonneg_left (Int.sub_one_lt_floor (2 ^ 128 * u)).le wp.le
  generalize (((highEnd (reach 257) l - lowEnd (reach 257) l) * ⌊2 ^ 128 * u⌋ / 2 ^ 128 : ℤ) : ℝ) = F at *
  generalize ((⌊2 ^ 128 * u⌋ : ℤ) : ℝ) = j at *
  rw [eρ]
  refine ⟨by linarith [show 0 ≤ F / 2 ^ 112 by positivity], ?_, ?_, by linarith [hϱ.2]⟩
  · rw [e]; refine add_le_add_right ((div_le_iff₀ (by positivity)).2 ?_) _
    linarith
  · rw [e, add_assoc]; refine add_le_add_right ?_ _
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity), sub_mul, show (2⁻¹ : ℝ) ^ 111 * 2 ^ 112 = 2 by norm_num]
    linarith

omit h in
theorem radiusPart : RadiusPart := fun l h => by
  haveI := chiLaw_prob (n := 257) (by norm_num)
  obtain ⟨a1, -, -, b2⟩ := ends_mem h
  obtain ⟨w0, -⟩ := width_mem h
  obtain ⟨m1, m2⟩ := inner_mass h
  have m0 := massOf_pos h
  have c0 := chiTotal_pos (n := 257) (by norm_num)
  have l8 : 8 ≤ floorOf l := le_max_left _ _
  have wp : 0 < widthOf l := by linarith
  have pm := fun ϱ => proposed_mem h (ϱ := ϱ)
  set a : ℝ := lowEnd (reach 257) l / 2 ^ 112 with ha
  have top : a + widthOf l = highEnd (reach 257) l / 2 ^ 112 := by rw [widthOf, sub_div]; ring
  set w := widthOf l with hw
  let X (ϱ : ℝ) : ℤ := proposed l ⌊2 ^ 128 * ((ϱ - a) / w)⌋
  have mX : Measurable X := (Measurable.of_discrete (f := proposed l)).comp (Measurable.floor (by fun_prop))
  let κ (x : ℤ) : ℝ≥0∞ := mean (bits 120) fun y => ind (y < threshold l x)
  set K := w / (32 * massOf l * chiTotal 257) with hK
  have K0 : 0 < K := by positivity
  have keep : ∀ ϱ ∈ Set.Ico a (a + w), κ (X ϱ) ≤ .ofReal ((1 + 2⁻¹ ^ 105) * K) * .ofReal (chiDensity 257 ϱ) ∧
      .ofReal ((1 - 2⁻¹ ^ 105) * K) * .ofReal (chiDensity 257 ϱ) ≤ κ (X ϱ) + .ofReal (2⁻¹ ^ 103) := fun ϱ hϱ => by
    obtain ⟨p1, p2, p3, p4⟩ := pm ϱ hϱ
    obtain ⟨t0, t1, t2⟩ := threshold_mem h p1 (p2.trans p4)
    obtain ⟨d1, d2⟩ := density_near (l8.trans p1) p2 p3 (by linarith)
    have p : (0 : ℝ) < 2 ^ 120 := by positivity
    have e : κ (X ϱ) = .ofReal (threshold l (X ϱ) / 2 ^ 120) := bits_lt 120 t0 ((Int.cast_le (R := ℝ)).1
      ((t1.trans (mul_le_of_le_one_right p.le (alpha_mem h p1).2)).trans_eq (by rw [Int.cast_pow, Int.cast_ofNat])))
    rw [e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) K0.le),
      ← ENNReal.ofReal_add (div_nonneg (Int.cast_nonneg t0) p.le) (by positivity)]
    refine ⟨ENNReal.ofReal_le_ofReal (((div_le_iff₀' p).2 t1).trans ?_), ENNReal.ofReal_le_ofReal ?_⟩
    · exact (mul_le_mul_of_nonneg_right d1 K0.le).trans_eq (by ring)
    · rw [← sub_le_iff_le_add, le_div_iff₀' p, mul_sub, show (2 : ℝ) ^ 120 * 2⁻¹ ^ 103 = 2 ^ 17 by norm_num]
      refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ p.le) _) t2
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right d2 K0.le)
  set Z := mean (bits 128) fun j => κ (proposed l j) with hZ
  have pos : Set.Ico a (a + w) ⊆ Set.Ioi 0 := fun x hx => show 0 < x by linarith [hx.1]
  have md : Measurable fun x => ENNReal.ofReal (chiDensity 257 x) := (continuous_chiDensity 257).measurable.ennreal_ofReal
  have same : ∀ t, chiLaw 257 (t ∩ Set.Ico a (a + w)) = chiLaw 257 (t ∩ Set.Ioc a (a + w)) := fun t =>
    measure_congr ((withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict |>.smul_left _ |>.ae_eq
      (ae_eq_set_inter (ae_eq_refl t) Ico_ae_eq_Ioc))
  have zlo : ENNReal.ofReal ((1 - 2⁻¹ ^ 95) / 32) ≤ Z := by
    have i := setLIntegral_mono' (μ := volume) measurableSet_Ico fun ϱ hϱ => (keep ϱ hϱ).2
    rw [lintegral_const_mul _ md, lintegral_add_right _ measurable_const, mean_bits 128 (fun j => κ (proposed l j)) wp,
      setLIntegral_const, Real.volume_Ico, add_sub_cancel_left, chi_eq measurableSet_Ico pos, ← Set.univ_inter (Set.Ico a _), same,
      Set.univ_inter, ← ofReal_measureReal, ← hZ, mul_comm (ENNReal.ofReal (2⁻¹ ^ 103)), ← mul_add, top] at i
    have j : ENNReal.ofReal w * .ofReal ((1 - 2⁻¹ ^ 95) / 32 + 2⁻¹ ^ 103) ≤ .ofReal w * (Z + .ofReal (2⁻¹ ^ 103)) := by
      refine le_trans ?_ i
      rw [← ENNReal.ofReal_mul wp.le, ← ENNReal.ofReal_mul c0.le, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) K0.le)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m2 c0.le)
        (mul_nonneg (by norm_num) K0.le)))
      rw [show (1 - 2⁻¹ ^ 105) * K * (chiTotal 257 * ((1 - 2⁻¹ ^ 102) * massOf l)) = w * ((1 - 2⁻¹ ^ 105) * (1 - 2⁻¹ ^ 102) / 32) by
        rw [hK]; field_simp]
      exact mul_le_mul_of_nonneg_left (by norm_num) wp.le
    rw [ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 wp).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_add (by norm_num) (by positivity)] at j
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 j
  have z0 : Z ≠ 0 := ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le zlo).ne'
  let ν : Measure ℝ := (Z⁻¹ * (ENNReal.ofReal w)⁻¹) • (volume.restrict (Set.Ico a (a + w))).withDensity fun ϱ => κ (X ϱ)
  have law : ∀ x, radiusProgram l x = ν (X ⁻¹' {x}) := fun x => by
    have e : mean (do pure (proposed l (← bits 128), ← bits 120) : PMF (ℤ × ℤ)) (fun x => ind (x.2 < threshold l x.1)) = Z := by
      simp only [mean_bind', mean_pure']; rfl
    rw [← mean_ind_eq, radiusProgram, mean_map, mean_given (e ▸ z0), e, Measure.smul_apply, smul_eq_mul, mul_assoc,
      withDensity_apply _ (mX (measurableSet_singleton x)), ← lintegral_indicator (mX (measurableSet_singleton x)),
      show (X ⁻¹' {x}).indicator (fun ϱ => κ (X ϱ)) = fun ϱ => (fun j => ind (proposed l j = x) * κ (proposed l j))
        ⌊2 ^ 128 * ((ϱ - a) / w)⌋ from funext fun ϱ => by
          by_cases c : X ϱ = x
          · rw [Set.indicator_of_mem (show ϱ ∈ X ⁻¹' {x} from c)]; exact ((congrArg (· * _) (if_pos c)).trans (one_mul _)).symm
          · rw [Set.indicator_of_notMem (show ϱ ∉ X ⁻¹' {x} from c)]; exact ((congrArg (· * _) (if_neg c)).trans (zero_mul _)).symm,
      mean_bits 128 _ wp, ← mul_assoc (ENNReal.ofReal w)⁻¹,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 wp).ne' ENNReal.ofReal_ne_top, one_mul]
    simp only [mean_bind', mean_pure', κ, ← mean_mul, mul_comm]
  obtain ⟨behind, b1, b3, b4⟩ := behind_of_radius mX law
  refine ⟨behind, b1, fun t ht => (b3 t ht).trans_le ?_, fun x hx => (b4 x hx (· ∈ Set.Ico a (a + w)) ?_).mono fun ϱ ⟨e, hϱ⟩ => ?_⟩
  · have sub : t ∩ Set.Ioc a (a + w) ⊆ Set.Ioc (floorOf l) (reach 257 l) ∩ t := fun x hx =>
      ⟨⟨a1.trans_lt hx.2.1, hx.2.2.trans (top.trans_le b2)⟩, hx.1⟩
    have i := setLIntegral_mono' (μ := volume) (ht.inter measurableSet_Ico) fun ϱ hϱ => (keep ϱ hϱ.2).1
    rw [lintegral_const_mul _ md, chi_eq (ht.inter measurableSet_Ico) (Set.inter_subset_right.trans pos), same] at i
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ ht, Measure.restrict_restrict ht, within',
      cond_apply measurableSet_Ioc, ← mul_assoc]
    refine (mul_le_mul' (mul_le_mul_left (ENNReal.inv_le_inv.2 zlo) _) i).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul' (le_trans ?_ (mul_le_mul_right (ENNReal.inv_le_inv.2
      ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal m1))) _)) (measure_mono sub)
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos wp, ← ENNReal.ofReal_inv_of_pos m0,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show ((1 - 2⁻¹ ^ 95) / 32)⁻¹ * w⁻¹ * ((1 + 2⁻¹ ^ 105) * K) * chiTotal 257 =
      (1 - 2⁻¹ ^ 95)⁻¹ * (1 + 2⁻¹ ^ 105) * (massOf l)⁻¹ by rw [hK]; field_simp]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_le (ae_restrict_mem measurableSet_Ico)
  · obtain ⟨p1, p2, p3, p4⟩ := pm ϱ hϱ
    rw [← e]
    simp only [X]
    exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith [show (0 : ℝ) < 2⁻¹ ^ 111 by positivity]⟩⟩

end Pingo.Scores.Fixed
