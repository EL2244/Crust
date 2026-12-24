import Pingo.Scores.Proof.Fixed.Gaps
import Pingo.Scores.Proof.Product

/-! # A direction from gaps and angles -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze Pingo.Scores.Twist
open scoped ENNReal

/-- The first 257 places of the point with the squared radii `e` and the unit pairs `c`. -/
def point (e : Fin 129 → ℝ) (c : Fin 129 → ℝ × ℝ) : Vec 257 := WithLp.toLp 2 fun i =>
  √(e ⟨i / 2, by omega⟩) * if i.val % 2 = 0 then (c ⟨i / 2, by omega⟩).1 else (c ⟨i / 2, by omega⟩).2
def dirOf (e : Fin 129 → ℝ) (c : Fin 129 → ℝ × ℝ) : Vec 257 := ‖point e c‖⁻¹ • point e c
def circ (u : ℝ) : ℝ × ℝ := (cos (2 * π * u), sin (2 * π * u))
def unitDir (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / √(p.1 ^ 2 + p.2 ^ 2), p.2 / √(p.1 ^ 2 + p.2 ^ 2))
def ring (a b : ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ b}
abbrev one : Measure ℝ := volume.restrict (Set.Ico 0 1)

theorem measurable_circ : Measurable circ := by unfold circ; fun_prop
theorem measurable_unitDir : Measurable unitDir := by unfold unitDir; fun_prop
theorem measurableSet_ring (a b : ℝ) : MeasurableSet (ring a b) :=
  (show Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 by fun_prop) (measurableSet_Icc (a := a) (b := b))

theorem measurable_point : Measurable fun p : (Fin 129 → ℝ) × (Fin 129 → ℝ × ℝ) => point p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => by split_ifs <;> fun_prop)
theorem measurable_dirOf : Measurable fun p : (Fin 129 → ℝ) × (Fin 129 → ℝ × ℝ) => dirOf p.1 p.2 :=
  measurable_point.norm.inv.smul measurable_point

theorem measurable_dir {X : Type} [MeasurableSpace X] {e : X → Fin 129 → ℝ} {c : X → Fin 129 → ℝ × ℝ} (he : Measurable e)
    (hc : Measurable c) : Measurable fun x => dirOf (e x) (c x) := by
  have := measurable_dirOf.comp (he.prodMk hc)
  exact this

theorem normalize_smul {n : ℕ} {s : ℝ} (h : 0 < s) (x : Vec n) : ‖s • x‖⁻¹ • s • x = ‖x‖⁻¹ • x := by
  rw [norm_smul, Real.norm_of_nonneg h.le, smul_smul, mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ h.ne', mul_one]

theorem point_smul {s : ℝ} (h : 0 < s) (e c) : point (s • e) c = √s • point e c := by
  ext i; simp only [point, Pi.smul_apply, smul_eq_mul, sqrt_mul h.le, PiLp.smul_apply, mul_assoc]

theorem dirOf_smul {s : ℝ} (h : 0 < s) (e c) : dirOf (s • e) c = dirOf e c := by
  rw [dirOf, point_smul h, normalize_smul (sqrt_pos.2 h), dirOf]

theorem lintegral_sphere {g : Vec 257 → ℝ≥0∞} (hg : Measurable g) : ∫⁻ a, g a ∂sphereLaw 257 =
    ∫⁻ θ, ∫⁻ w, g (dirOf (fun j => -log (w j)) fun j => circ (θ j)) ∂(Measure.pi fun _ => one) ∂Measure.pi fun _ => one := by
  have m : Measurable fun w : Reals => (WithLp.toLp 2 fun k : Fin 257 => coord w k : Vec 257) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun k => measurable_coord _)
  have b : base 0 = Measure.pi fun _ => one.prod one :=
    congrArg Measure.pi (funext fun j => if_pos (show 2 * j.val < 257 by omega))
  have law : (base 0).map (fun w => (WithLp.toLp 2 fun k : Fin 257 => coord w k : Vec 257)) = stdGaussian _ := by
    have mc : (base 0).map (fun w (k : Fin 257) => coord w k) = Measure.pi fun _ => gaussianReal 0 1 := map_coords 0
    rw [← map_pi_eq_stdGaussian, ← mc,
      Measure.map_map (PiLp.continuous_toLp 2 _).measurable (Measurable.of_eval fun k => measurable_coord _)]
    rfl
  have mn : Measurable fun x : Vec 257 => ‖x‖⁻¹ • x := by fun_prop
  have mF : Measurable fun p : (Fin 129 → ℝ) × (Fin 129 → ℝ) => g (dirOf (fun j => -log (p.1 j)) fun j => circ (p.2 j)) :=
    hg.comp (measurable_dir (by fun_prop) (Measurable.of_eval fun j => measurable_circ.comp (by fun_prop)))
  rw [sphereLaw_eq_map (by norm_num), ← law, lintegral_map hg mn, lintegral_map (f := fun x => g (‖x‖⁻¹ • x)) (hg.comp mn) m, b,
    ← lintegral_prod_symm _ mF.aemeasurable,
    ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 129) (fun _ => one) fun _ => one).lintegral_comp mF]
  refine lintegral_congr fun w => congrArg g ?_
  have e : (WithLp.toLp 2 fun k : Fin 257 => coord w k : Vec 257) = √2 • point (fun j => -log (w j).1) fun j => circ (w j).2 := by
    ext i
    simp only [coord, dif_pos (show i.val / 2 < 129 by omega), normals, ray, point, circ, PiLp.smul_apply, smul_eq_mul,
      ← mul_assoc, ← sqrt_mul zero_le_two, mul_neg, neg_mul]
    split_ifs <;> rfl
  rw [e, normalize_smul (by positivity)]; rfl

theorem lintegral_ring {a b : ℝ} (ha : 0 < a) (h : a ≤ b) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in ring a b, g (unitDir p) = .ofReal (π * (b - a)) * ∫⁻ u, g (circ u) ∂one := by
  have mF : Measurable ((ring a b).indicator fun p => g (unitDir p)) :=
    (hg.comp measurable_unitDir).indicator (measurableSet_ring a b)
  have sa := sqrt_pos.2 ha
  have rad : ∫⁻ r in Set.Ioi (0 : ℝ), (Set.Icc √a √b).indicator (fun r => ENNReal.ofReal r) r = .ofReal ((b - a) / 2) := by
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.2 (show Set.Icc √a √b ⊆ Set.Ioi 0 from fun x hx => sa.trans_le hx.1), ← ofReal_integral_eq_lintegral_ofReal continuous_id'.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => (sa.trans_le hx.1).le), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sqrt_le_sqrt h), integral_id, sq_sqrt (ha.le.trans h), sq_sqrt ha.le]
  rw [← lintegral_indicator (measurableSet_ring a b), ← lintegral_neg_eq_self (μ := volume), ← lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod _ (Measurable.aemeasurable (by
      simp only [polarCoord_symm_apply, smul_eq_mul]
      exact Measurable.mul (by fun_prop) (mF.comp (by fun_prop)))),
    show π * (b - a) = (b - a) / 2 * (2 * π) by ring, ENNReal.ofReal_mul (by linarith), ← rad, mul_assoc,
    ← lintegral_mul_const _ (ENNReal.measurable_ofReal.indicator measurableSet_Icc)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have r0 : 0 < r := hr
  simp only
  rw [lintegral_angle, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (by rw [Set.indicator_apply]; split_ifs <;> simp)]
  refine lintegral_congr fun u => ?_
  have q : (r * cos (2 * π * u)) ^ 2 + (r * sin (2 * π * u)) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * cos_sq_add_sin_sq (2 * π * u)
  have mem : (r * cos (2 * π * u), r * sin (2 * π * u)) ∈ ring a b ↔ r ∈ Set.Icc √a √b := by
    simp only [ring, Set.mem_setOf_eq, q, Set.mem_Icc, sqrt_le_left r0.le, le_sqrt r0.le (ha.le.trans h)]
  simp only [polarCoord_symm_apply, smul_eq_mul, cos_sub_pi, sin_sub_pi, mul_neg, Prod.neg_mk, neg_neg, Set.indicator_apply, mem]
  split_ifs
  · rw [unitDir, q, sqrt_sq r0.le, mul_div_cancel_left₀ _ r0.ne', mul_div_cancel_left₀ _ r0.ne', mul_left_comm]; rfl
  · simp

theorem volume_ring {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : volume (ring a b) = .ofReal (π * (b - a)) := by
  simpa using lintegral_ring ha h (g := fun _ => 1) measurable_const

/-- A set between two rings gives a nearly uniform direction. -/
theorem map_unitDir_le {K : Set (ℝ × ℝ)} (lo : ring (1 / 16 + 2⁻¹ ^ 100) (1 - 2⁻¹ ^ 100) ⊆ K)
    (hi : K ⊆ ring (1 / 16 - 2⁻¹ ^ 100) (1 + 2⁻¹ ^ 100)) :
    (volume[|K]).map unitDir ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 97) • one.map circ := by
  refine Measure.le_iff.2 fun s hs => ?_
  have mi := measurable_one.indicator (β := ℝ≥0∞) hs
  have p := pi_pos
  rw [Measure.smul_apply, ← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map mi measurable_unitDir,
    lintegral_map mi measurable_circ, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  refine (mul_le_mul' (ENNReal.inv_le_inv.2 (measure_mono lo)) (lintegral_mono_set hi)).trans ?_
  rw [lintegral_ring (by norm_num) (by norm_num) mi, volume_ring (by norm_num) (by norm_num), ← mul_assoc,
    ← ENNReal.ofReal_inv_of_pos (mul_pos p (by norm_num)), ← ENNReal.ofReal_mul (inv_pos.2 (mul_pos p (by norm_num))).le]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [inv_mul_eq_div, mul_div_mul_left _ _ p.ne']
  norm_num

/-- Gaps of sorted uniform reals and nearly uniform angles give a nearly uniform direction. -/
theorem lintegral_dirOf_le {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] {k : ℝ}
    (hν : ν.map unitDir ≤ ENNReal.ofReal k • one.map circ) {g : Vec 257 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, (∫⁻ u in cube 128, g (dirOf (gaps (sorted u)) fun j => unitDir (p j))) ∂(Measure.pi fun _ => ν) ≤
      .ofReal k ^ 129 * ∫⁻ a, g a ∂sphereLaw 257 := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin 129 → ℝ × ℝ) → ℝ≥0∞, ∀ c, Φ c = ∫⁻ w, g (dirOf (fun j => -log (w j)) c) ∂Measure.pi fun _ => one :=
    ⟨_, fun _ => rfl⟩
  have m0 : Measurable fun p : (Fin 129 → ℝ × ℝ) × (Fin 129 → ℝ) => dirOf (fun j => -log (p.2 j)) p.1 :=
    measurable_dir (by fun_prop) measurable_fst
  have mΦ : Measurable Φ := by rw [funext hΦ]; exact (hg.comp m0).lintegral_prod_right'
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := ν) measurable_unitDir.aemeasurable).2 inferInstance
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := one) measurable_circ.aemeasurable).2 inferInstance
  have s1 : ∀ c, ∫⁻ u in cube 128, g (dirOf (gaps (sorted u)) c) ≤ Φ c := fun c => by
    have m1 : Measurable fun e => dirOf e c := measurable_dir measurable_id measurable_const
    rw [hΦ]
    exact gaps_le (n := 128) (F := fun e => g (dirOf e c)) (hg.comp m1) fun s hs x => by rw [dirOf_smul hs]
  have p1 : MeasurePreserving (fun (p : Fin 129 → ℝ × ℝ) j => unitDir (p j)) (Measure.pi fun _ => ν)
    (Measure.pi fun _ => ν.map unitDir) := measurePreserving_pi _ _ fun _ => ⟨measurable_unitDir, rfl⟩
  have p2 : MeasurePreserving (fun (p : Fin 129 → ℝ) j => circ (p j)) (Measure.pi fun _ => one)
    (Measure.pi fun _ => one.map circ) := measurePreserving_pi _ _ fun _ => ⟨measurable_circ, rfl⟩
  refine (lintegral_mono fun p => s1 _).trans ?_
  rw [p1.lintegral_comp mΦ]
  refine (lintegral_mono' (Proof.pi_le fun _ => hν) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, Fintype.card_fin, smul_eq_mul, lintegral_sphere hg, ← p2.lintegral_comp mΦ]
  simp only [hΦ]

end Pingo.Scores.Fixed
