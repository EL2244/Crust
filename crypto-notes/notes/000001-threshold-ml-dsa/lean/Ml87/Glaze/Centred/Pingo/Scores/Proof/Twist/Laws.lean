import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Plan
import Glaze.Proof.Sphere
import Glaze.Proof.LatentAlgebra
import Ml87.Glaze.Common.Tools.Given
-- A copy of `Glaze.Centred.Pingo.Scores.Proof.Twist.Laws` at the constants of ML-DSA-87.
/-! # Lemma R: the distributions of words, normal values and exact vectors -/
noncomputable section
namespace Pingo.Scores.Twist
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze Glaze.Game.Spec
open Common hiding Vec
open scoped ENNReal RealInnerProductSpace

instance : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
instance : IsProbabilityMeasure unit := by unfold unit; infer_instance

/-! ## Words -/
section Digits
variable (N : ℕ) [NeZero N] {c : ℝ} (hc : c = N)

omit [NeZero N] in
theorem measurable_floor (c : ℝ) : Measurable fun x : ℝ => ⌊c * x⌋₊ := (measurable_const.mul measurable_id).nat_floor
theorem measurable_digits (c : ℝ) : Measurable fun x : ℝ => Fin.ofNat N ⌊c * x⌋₊ :=
  (Measurable.of_discrete (f := Fin.ofNat N)).comp (measurable_floor c)

include hc
theorem digits_val {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : (Fin.ofNat N ⌊c * x⌋₊).val = ⌊c * x⌋₊ := by
  have p : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine Nat.mod_eq_of_lt ((Nat.floor_lt (hc ▸ mul_nonneg p.le hx.1)).2 ?_)
  rw [hc]; exact mul_lt_of_lt_one_right p hx.2

theorem digits_below {k : ℕ} (hk : k ≤ N) :
    volume.restrict (Set.Ico (0 : ℝ) 1) {x | (Fin.ofNat N ⌊c * x⌋₊).val < k} = .ofReal (k / N) := by
  have p : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have e : {x | (Fin.ofNat N ⌊c * x⌋₊).val < k} ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (k / N) := by
    ext x
    constructor
    · rintro ⟨a, b⟩
      rw [Set.mem_setOf_eq, digits_val N hc b, Nat.floor_lt (hc ▸ mul_nonneg p.le b.1), hc] at a
      exact ⟨b.1, (lt_div_iff₀' p).2 a⟩
    · rintro ⟨a, b⟩
      have h : x ∈ Set.Ico (0 : ℝ) 1 := ⟨a, b.trans_le ((div_le_one p).2 (Nat.cast_le.2 hk))⟩
      refine ⟨?_, h⟩
      rw [Set.mem_setOf_eq, digits_val N hc h, Nat.floor_lt (hc ▸ mul_nonneg p.le a), hc]
      exact (lt_div_iff₀' p).1 b
  rw [Measure.restrict_apply' measurableSet_Ico, e, Real.volume_Ico, sub_zero]

theorem digits_eq (k : Fin N) : volume.restrict (Set.Ico (0 : ℝ) 1) ((fun x => Fin.ofNat N ⌊c * x⌋₊) ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹ := by
  have p : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have e : (fun x => Fin.ofNat N ⌊c * x⌋₊) ⁻¹' {k} ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (k / N : ℝ) ((k + 1) / N) := by
    ext x
    constructor
    · rintro ⟨a, b⟩
      have := congrArg Fin.val (show Fin.ofNat N ⌊c * x⌋₊ = k from a)
      rw [digits_val N hc b, Nat.floor_eq_iff (hc ▸ mul_nonneg p.le b.1), hc] at this
      exact ⟨(div_le_iff₀' p).2 this.1, (lt_div_iff₀' p).2 this.2⟩
    · rintro ⟨a, b⟩
      have h : x ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans (by positivity) a, b.trans_le ((div_le_one p).2 (by exact_mod_cast k.2))⟩
      refine ⟨Fin.ext ?_, h⟩
      rw [digits_val N hc h, Nat.floor_eq_iff (hc ▸ mul_nonneg p.le h.1), hc]
      exact ⟨(div_le_iff₀' p).1 a, (lt_div_iff₀' p).1 b⟩
  rw [Measure.restrict_apply' measurableSet_Ico, e, Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div,
    ENNReal.ofReal_inv_of_pos p, ENNReal.ofReal_natCast]

theorem digits_pair : ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))).map
    (fun u => (Fin.ofNat N ⌊c * u.1⌋₊, Fin.ofNat N ⌊c * u.2⌋₊)) = (Common.unif (Fin N × Fin N)).toMeasure := by
  have m := measurable_digits N c
  refine Measure.ext_of_singleton fun k => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), unif_apply]
  refine (Measure.map_apply (m.prodMap m) (measurableSet_singleton k)).trans ?_
  rw [← Set.singleton_prod_singleton, Set.preimage_prod_map_prod]
  refine (Measure.prod_prod _ _).trans ?_
  rw [digits_eq N hc, digits_eq N hc, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
end Digits

theorem two_pow_cast : (2 : ℝ) ^ 64 = (2 ^ 64 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]

theorem measurable_word : Measurable word := (measurable_digits _ _).prodMap (measurable_digits _ _)
theorem map_word : unit.map word = (Common.unif Words).toMeasure := digits_pair _ two_pow_cast
theorem measurableSet_big : MeasurableSet big :=
  measurable_word (t := {x | 2 ^ 28 ≤ x.1.val}) (MeasurableSet.of_discrete)

theorem unit_small : unit bigᶜ = 2⁻¹ ^ 36 := by
  have e : bigᶜ = {x : ℝ | (Fin.ofNat (2 ^ 64) ⌊2 ^ 64 * x⌋₊).val < 2 ^ 28} ×ˢ Set.univ :=
    Set.ext fun u => ⟨fun h => ⟨Nat.lt_of_not_le (a := 2 ^ 28) (b := (word u).1.val) h, trivial⟩,
      fun h => Nat.not_le_of_lt (a := (word u).1.val) (b := 2 ^ 28) h.1⟩
  rw [e, unit, Measure.prod_prod, measure_univ, mul_one, digits_below _ two_pow_cast (by norm_num),
    show ((2 ^ 28 : ℕ) : ℝ) / (2 ^ 64 : ℕ) = 2⁻¹ ^ 36 by norm_num, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem unit_big_ne : unit big ≠ 0 := fun h => by
  have := prob_compl_eq_one_iff (μ := unit) measurableSet_big |>.2 h
  rw [unit_small] at this
  exact absurd this (pow_lt_one₀ zero_le ENNReal.one_half_lt_one (by norm_num)).ne

/-- The law of pair `j` of vector `t`. -/
def part (t : Fin 257) (j : Fin 129) : Measure (ℝ × ℝ) := if 2 * j.val < len t then unit else unit[|big]
instance (t : Fin 257) (j : Fin 129) : IsProbabilityMeasure (part t j) := by
  unfold part; split_ifs
  exacts [inferInstance, cond_isProbabilityMeasure unit_big_ne]
theorem base_eq (t : Fin 257) : base t = Measure.pi (part t) := rfl
instance (t : Fin 257) : IsProbabilityMeasure (base t) := by rw [base_eq]; infer_instance

theorem ae_unit : ∀ᵐ u ∂unit, u ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  rw [unit, Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)

theorem ae_inUnit (t : Fin 257) : ∀ᵐ w ∂base t, InUnit w := by
  refine ae_all_iff.2 fun j => (measurePreserving_eval (part t) j).quasiMeasurePreserving.ae ?_
  unfold part; split_ifs
  exacts [ae_unit, cond_absolutelyContinuous.ae_le ae_unit]

theorem wordLaw : WordLaw :=
  ⟨inferInstance, measurable_word, map_word, unit_small, fun t => ⟨inferInstance, ae_inUnit t⟩⟩

/-! ## The method of Box and Muller -/
theorem measurable_ray : Measurable ray := by unfold ray; fun_prop
theorem measurable_normals : Measurable normals := by have := measurable_ray; unfold normals; fun_prop

theorem lintegral_angle (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Ioo (-π) π, g x = ∫⁻ u in Set.Ico (0 : ℝ) 1, .ofReal (2 * π) * g (2 * π * u - π) := by
  have p := pi_pos
  have e : Set.Ioo (-π) π = (fun u => 2 * π * u - π) '' Set.Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨a, b⟩
      refine ⟨(x + π) / (2 * π), ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
      field_simp; ring
    · rintro ⟨u, ⟨a, b⟩, rfl⟩
      constructor <;> nlinarith
  rw [e, lintegral_image_eq_lintegral_abs_deriv_mul (f := fun u => 2 * π * u - π) (f' := fun _ => 2 * π) measurableSet_Ioo
    (fun x _ => (((hasDerivAt_id x).const_mul (2 * π)).sub_const π |>.congr_deriv (mul_one _)).hasDerivWithinAt)
    (fun a _ b _ h => mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (sub_left_injective h)),
    setLIntegral_congr Ioo_ae_eq_Ico, abs_of_pos (by positivity)]

theorem lintegral_radius (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Ico (0 : ℝ) 1, g √(-2 * log u) = ∫⁻ r in Set.Ioi (0 : ℝ), .ofReal (r * exp (-r ^ 2 / 2)) * g r := by
  have e : Set.Ioo (0 : ℝ) 1 = (fun r => exp (-r ^ 2 / 2)) '' Set.Ioi 0 := by
    ext x
    constructor
    · rintro ⟨a, b⟩
      have l := log_neg a b
      refine ⟨√(-2 * log x), sqrt_pos.2 (by linarith), ?_⟩
      simp only
      rw [sq_sqrt (by linarith), show -(-2 * log x) / 2 = log x by ring, exp_log a]
    · rintro ⟨r, a, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.2 (by have : 0 < r := a; nlinarith)⟩
  rw [← setLIntegral_congr Ioo_ae_eq_Ico, e, lintegral_image_eq_lintegral_abs_deriv_mul
    (f' := fun r => -(r * exp (-r ^ 2 / 2))) measurableSet_Ioi
    (fun x _ => ((((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp).congr_deriv (by push_cast; ring)).hasDerivWithinAt)
    (fun a ha b hb h => by
      have := exp_injective h
      exact (pow_left_inj₀ (le_of_lt ha) (le_of_lt hb) two_ne_zero).1 (by linarith))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have : 0 < r := hr
  rw [abs_neg, abs_of_pos (by positivity), log_exp, show -2 * (-r ^ 2 / 2) = r ^ 2 by ring, sqrt_sq this.le]

theorem map_normals : unit.map normals = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mp : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have mq : Measurable fun p : ℝ × ℝ => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 := by fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity mp mp, lintegral_withDensity_eq_lintegral_mul _ mq hF,
    ← Measure.volume_eq_prod, ← lintegral_neg_eq_self (μ := volume), ← lintegral_comp_polarCoord_symm,
    lintegral_map hF measurable_normals, unit,
    lintegral_prod (fun u => F (normals u)) (hF.comp measurable_normals).aemeasurable]
  refine (lintegral_radius fun r => ∫⁻ u in Set.Ico (0 : ℝ) 1, F (r * cos (2 * π * u), r * sin (2 * π * u))).trans ?_
  rw [polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod _ (Measurable.aemeasurable (by
    simp only [polarCoord_symm_apply, Pi.mul_apply, smul_eq_mul]
    exact Measurable.mul (by fun_prop) ((mq.mul hF).comp (by fun_prop))))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have r0 : 0 < r := hr
  have p := pi_pos
  simp only
  rw [lintegral_angle, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  have key : ∀ a b : ℝ, a ^ 2 + b ^ 2 = r ^ 2 → ENNReal.ofReal (r * exp (-r ^ 2 / 2)) =
      .ofReal (2 * π) * (.ofReal r * (gaussianPDF 0 1 a * gaussianPDF 0 1 b)) := fun a b h => by
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul r0.le, ← ENNReal.ofReal_mul (by positivity),
      mul_mul_mul_comm (√(2 * π))⁻¹, ← mul_inv, mul_self_sqrt (by positivity), ← exp_add, show -a ^ 2 / 2 + -b ^ 2 / 2 = -r ^ 2 / 2 by linarith]
    congr 1; field_simp
  simp only [polarCoord_symm_apply, Pi.mul_apply, smul_eq_mul, cos_sub_pi, sin_sub_pi, mul_neg, Prod.neg_mk, neg_neg]
  rw [key (r * cos (2 * π * u)) (r * sin (2 * π * u)) (by linear_combination r ^ 2 * cos_sq_add_sin_sq (2 * π * u))]
  simp only [mul_assoc]

/-! ## The exact vector -/
/-- Normal value number `k` of a list of pairs. -/
def coord (w : Reals) (k : ℕ) : ℝ :=
  if h : k / 2 < 129 then (if k % 2 = 0 then (normals (w ⟨k / 2, h⟩)).1 else (normals (w ⟨k / 2, h⟩)).2) else 0

theorem measurable_coord (k : ℕ) : Measurable fun w => coord w k := by
  unfold coord; split_ifs
  exacts [(measurable_normals.comp (measurable_pi_apply _)).fst, (measurable_normals.comp (measurable_pi_apply _)).snd,
    measurable_const]

theorem prod_pairs {M : Type} [CommMonoid M] (a : ℕ → M) (n : ℕ) : ∏ j ∈ range n, a (2 * j) * a (2 * j + 1) = ∏ k ∈ range (2 * n), a k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ih, Nat.mul_succ, prod_range_succ, prod_range_succ, mul_assoc]

theorem len_le (t : Fin 257) : len t ≤ 257 := Nat.sub_le _ _
theorem len_pos (t : Fin 257) : 0 < len t := Nat.sub_pos_of_lt t.2

theorem map_coords (t : Fin 257) :
    (base t).map (fun w (k : Fin (len t)) => coord w k) = Measure.pi fun _ => gaussianReal 0 1 := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have l := len_le t
  let S (k : ℕ) : Set ℝ := if h : k < len t then s ⟨k, h⟩ else Set.univ
  have mS : ∀ k, MeasurableSet (S k) := fun k => by unfold S; split_ifs; exacts [hs _, .univ]
  have e : (fun w (k : Fin (len t)) => coord w k) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j : Fin 129 => normals ⁻¹' S (2 * j) ×ˢ S (2 * j + 1) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h j
      have a : (2 * j.val) / 2 = j := by omega
      have b : (2 * j.val + 1) / 2 = j := by omega
      constructor <;> unfold S <;> split_ifs with c
      · simpa [coord, a] using h ⟨_, c⟩
      · trivial
      · simpa [coord, b, Nat.add_mod] using h ⟨_, c⟩
      · trivial
    · intro h k
      have k2 : k.val / 2 < 129 := by omega
      obtain ⟨a, b⟩ := h ⟨_, k2⟩
      rw [coord, dif_pos k2]
      split_ifs with c
      · have : 2 * (k.val / 2) = k := by omega
        simpa only [S, this, dif_pos k.2] using a
      · have : 2 * (k.val / 2) + 1 = k := by omega
        simpa only [S, this, dif_pos k.2] using b
  have f : ∀ j : Fin 129, part t j (normals ⁻¹' S (2 * j) ×ˢ S (2 * j + 1)) =
      gaussianReal 0 1 (S (2 * j)) * gaussianReal 0 1 (S (2 * j + 1)) := fun j => by
    by_cases c : 2 * j.val < len t
    · rw [part, if_pos c, ← Measure.map_apply measurable_normals ((mS _).prod (mS _)), map_normals, Measure.prod_prod]
    · simp only [S, dif_neg c, dif_neg (show ¬ 2 * j.val + 1 < len t by omega), Set.univ_prod_univ, Set.preimage_univ,
        measure_univ, mul_one]
  rw [Measure.map_apply (Measurable.of_eval fun k => measurable_coord _) (.univ_pi hs), e, base_eq, Measure.pi_pi]
  simp only [f]
  rw [Fin.prod_univ_eq_prod_range fun j => gaussianReal 0 1 (S (2 * j)) * gaussianReal 0 1 (S (2 * j + 1)),
    prod_pairs fun k => gaussianReal 0 1 (S k), ← prod_subset (range_subset_range.2 (show len t ≤ 2 * 129 by omega))
      fun k _ hk => by simp only [S, dif_neg (mt mem_range.2 hk), measure_univ],
    ← Fin.prod_univ_eq_prod_range fun k => gaussianReal 0 1 (S k)]
  exact prod_congr rfl fun k _ => by simp only [S, dif_pos k.2]

theorem sum_split {a b n : ℕ} (h : a + b = n) (f : Fin n → ℝ) :
    ∑ i, f i = ∑ i : Fin a, f ⟨i, by omega⟩ + ∑ i : Fin b, f ⟨a + i, by omega⟩ := by
  subst h; exact Fin.sum_univ_add f

theorem add_len (t : Fin 257) : t + len t = 257 := Nat.add_sub_cancel' t.2.le

/-- A vector of the length `len t`, put on the places from `t` on. -/
def put (t : Fin 257) (g : Vec (len t)) : Vec 257 :=
  WithLp.toLp 2 fun i => if h : t ≤ i then g ⟨i - t, by have := add_len t; omega⟩ else 0
/-- The places from `t` on. -/
def take (t : Fin 257) (y : Vec 257) : Vec (len t) := WithLp.toLp 2 fun k => y ⟨t + k, by have := add_len t; omega⟩

theorem inner_put (t : Fin 257) (g : Vec (len t)) (y : Vec 257) : ⟪put t g, y⟫ = ⟪g, take t y⟫ := by
  rw [inner_vec, inner_vec, dotProduct, dotProduct, sum_split (add_len t), sum_eq_zero fun i _ => ?_, zero_add]
  · refine sum_congr rfl fun k _ => ?_
    simp only [put, take]
    rw [dif_pos (show t ≤ ⟨t + k, _⟩ from Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  · simp only [put]
    rw [dif_neg (not_le.2 (show (⟨i, _⟩ : Fin 257) < t from i.2)), zero_mul]

theorem take_put (t : Fin 257) (g : Vec (len t)) : take t (put t g) = g := by
  ext k
  simp only [put, take]
  rw [dif_pos (show t ≤ ⟨t + k, _⟩ from Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

theorem norm_put (t : Fin 257) (g : Vec (len t)) : ‖put t g‖ = ‖g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_put, take_put, real_inner_self_eq_norm_sq]

theorem measurable_put (t : Fin 257) : Measurable (put t) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => by split_ifs <;> fun_prop)

theorem norm_take (t : Fin 257) (y : Vec 257) : ‖take t y‖ ^ 2 = ‖y‖ ^ 2 - ∑ i : Fin t, y ⟨i, by omega⟩ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sum_split (add_len t) fun i => y i ^ 2, add_sub_cancel_left]
  rfl

theorem ideal_eq (t : Fin 257) (w : Reals) : ideal t w = put t (WithLp.toLp 2 fun k : Fin (len t) => coord w k) := by
  ext i
  simp only [ideal, put]
  by_cases h : t ≤ i
  · rw [if_pos h, dif_pos h, coord, dif_pos (by omega)]
  · rw [if_neg h, dif_neg h]

theorem map_norm_std {n : ℕ} (hn : 0 < n) : (stdGaussian (Vec n)).map norm = chiLaw n := by
  haveI := chiLaw_prob hn; haveI := sphereLaw_prob hn
  have pos : ∀ᵐ r ∂chiLaw n, 0 < r := by
    rw [chiLaw]
    exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)) _
  rw [← polar n hn, Measure.map_map measurable_norm (by fun_prop)]
  refine (Measure.map_congr ?_).trans (measurePreserving_fst (μ := chiLaw n) (ν := sphereLaw n)).map_eq
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae pos,
    measurePreserving_snd.quasiMeasurePreserving.ae (sphereLaw_ae_norm n)] with x h1 h2
  simp [norm_smul, h2, abs_of_pos h1]

theorem idealLaw : IdealLaw := fun t => by
  have m : Measurable fun w : Reals => (WithLp.toLp 2 fun k : Fin (len t) => coord w k : Vec (len t)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun k => measurable_coord _)
  have law : (base t).map (fun w => (WithLp.toLp 2 fun k : Fin (len t) => coord w k : Vec (len t))) = stdGaussian _ := by
    rw [← map_pi_eq_stdGaussian, ← map_coords, Measure.map_map (PiLp.continuous_toLp 2 _).measurable
      (Measurable.of_eval fun k => measurable_coord _)]
    rfl
  have e : ideal t = put t ∘ fun w => WithLp.toLp 2 fun k : Fin (len t) => coord w k := funext (ideal_eq t)
  refine ⟨e ▸ (measurable_put t).comp m, ?_, fun Q hQ => ?_⟩
  · rw [← map_norm_std (len_pos t), ← law, Measure.map_map measurable_norm m]
    exact congrArg (Measure.map · _) (funext fun w => by rw [ideal_eq, norm_put]; rfl)
  · rw [e, ← Measure.map_map (measurable_put t) m, law]
    haveI := (Measure.isProbabilityMeasure_map_iff (μ := stdGaussian (Vec (len t))) (measurable_put t).aemeasurable).2 inferInstance
    haveI := (Measure.isProbabilityMeasure_map_iff (μ := (stdGaussian (Vec (len t))).map (put t)) Q.continuous.measurable.aemeasurable).2 inferInstance
    have c : ∀ y, charFun ((stdGaussian (Vec (len t))).map (put t)) y = Complex.exp (-(‖take t y‖ ^ 2 : ℝ) / 2) := fun y => by
      rw [charFun_apply, integral_map (measurable_put t).aemeasurable (by fun_prop)]
      simp only [inner_put]
      rw [← charFun_apply, charFun_stdGaussian]; push_cast; rfl
    refine Measure.ext_of_charFun (funext fun y => ?_)
    have q : ∀ x, ⟪Q x, y⟫ = ⟪x, Q.symm y⟫ := fun x => by rw [← Q.inner_map_map x, Q.apply_symm_apply]
    rw [charFun_apply, integral_map Q.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [q]
    rw [← charFun_apply, c, c, norm_take, norm_take, Q.symm.norm_map]
    congr 5
    refine sum_congr rfl fun i _ => ?_
    have := q (EuclideanSpace.single ⟨i, by omega⟩ 1)
    rw [hQ _ i.2] at this
    simpa [EuclideanSpace.inner_single_left] using congrArg (· ^ 2) this.symm

/-! ## The kept words -/
theorem ext_flat {X : Type} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {P : X → Prop} {a b : ℝ≥0∞}
    (hμ : ∀ x, μ {x} = if P x then a else 0) (hν : ∀ x, ν {x} = if P x then b else 0) : μ = ν := by
  have one : ∀ {ρ : Measure X} [IsProbabilityMeasure ρ] {c : ℝ≥0∞}, (∀ x, ρ {x} = if P x then c else 0) →
      c * ∑' x, (if P x then 1 else 0) = 1 := fun {ρ} _ c h => by
    rw [← ENNReal.tsum_mul_left]
    refine Eq.trans ?_ ((lintegral_countable' (μ := ρ) fun _ => 1).symm.trans (by simp))
    exact tsum_congr fun x => by rw [h]; split_ifs <;> simp
  refine Measure.ext_of_singleton fun x => ?_
  rw [hμ, hν, ENNReal.eq_inv_of_mul_eq_one_left (one hμ), ENNReal.eq_inv_of_mul_eq_one_left (one hν)]

theorem measurable_words : Measurable words := Measurable.of_eval fun j => measurable_word.comp (measurable_pi_apply j)

theorem unit_word (x : Words) : unit (word ⁻¹' {x}) = Common.unif Words x := by
  rw [← Measure.map_apply measurable_word (measurableSet_singleton x), map_word,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]

theorem keptLaw : KeptLaw := fun t h => by
  have mK : MeasurableSet (keptSet t) := measurable_words (t := {w | Kept t w}) .of_discrete
  haveI := cond_isProbabilityMeasure h
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := (base t)[|keptSet t]) measurable_words.aemeasurable).2 inferInstance
  obtain ⟨u, hu⟩ : ∃ u : ℝ≥0∞, ∀ x, Common.unif Words x = u := ⟨_, unif_apply⟩
  have u0 : u ≠ 0 := hu default ▸ (PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _)
  obtain ⟨w₀, hw₀⟩ := nonempty_of_measure_ne_zero h
  set one : PMF Words := given (Common.unif Words) fun x => 2 ^ 28 ≤ x.1.val with hone
  have z1 : (Common.unif Words).toOuterMeasure {x | 2 ^ 28 ≤ x.1.val} ≠ 0 :=
    event_ne_zero_iff.2 ⟨_, hw₀.1 0, PMF.mem_support_uniformOfFintype _⟩
  obtain ⟨v, v0, hv⟩ : ∃ v : ℝ≥0∞, v ≠ 0 ∧ ∀ x, one x = if 2 ^ 28 ≤ x.1.val then v else 0 :=
    ⟨_, mul_ne_zero u0 (ENNReal.inv_ne_zero.2 (event_ne_top _ _)), fun x => by
      rw [hone, given_apply z1, hu]; split_ifs; exacts [rfl, zero_mul _]⟩
  have ea : ∀ w : Fin 129 → Words, each 129 (fun _ => one) w = if ∀ j, 2 ^ 28 ≤ (w j).1.val then ∏ _j : Fin 129, v else 0 := fun w => by
    rw [each_apply]
    split_ifs with c
    · exact prod_congr rfl fun j _ => by rw [hv, if_pos (c j)]
    · obtain ⟨j, hj⟩ := not_forall.1 c
      exact prod_eq_zero (mem_univ j) (by rw [hv, if_neg hj])
  have z2 : (each 129 fun _ => one).toOuterMeasure {w | (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t w i ^ 2} ≠ 0 :=
    event_ne_zero_iff.2 ⟨_, hw₀.2, by rw [PMF.mem_support_iff, ea, if_pos hw₀.1]; exact prod_ne_zero_iff.2 fun _ _ => v0⟩
  refine ext_flat (P := Kept t) (a := (base t (keptSet t))⁻¹ * ∏ j : Fin 129, if 2 * j.val < len t then u else (unit big)⁻¹ * u)
    (b := (∏ _j : Fin 129, v) * ((each 129 fun _ => one).toOuterMeasure
      {w | (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t w i ^ 2})⁻¹) (fun w => ?_) fun w => ?_
  · rw [Measure.map_apply measurable_words (measurableSet_singleton w), cond_apply mK]
    split_ifs with c
    · rw [Set.inter_eq_right.2 (show words ⁻¹' {w} ⊆ keptSet t from fun x (hx : words x = w) => show Kept t (words x) from hx ▸ c),
        show words ⁻¹' {w} = Set.univ.pi fun j => word ⁻¹' {w j} from Set.ext fun x => funext_iff.trans (by simp [words]),
        base_eq, Measure.pi_pi]
      refine congrArg _ (prod_congr rfl fun j _ => ?_)
      unfold part; split_ifs
      · rw [unit_word, hu]
      · rw [cond_apply measurableSet_big, Set.inter_eq_right.2 (show word ⁻¹' {w j} ⊆ big from fun x (hx : word x = w j) =>
          show 2 ^ 28 ≤ (word x).1.val from hx ▸ c.1 j), unit_word, hu]
    · rw [Set.eq_empty_of_forall_notMem fun x (hx : x ∈ keptSet t ∩ words ⁻¹' {w}) => c ((show words x = w from hx.2) ▸ hx.1),
        measure_empty, mul_zero]
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w), kept, given_apply z2, ea]
    by_cases c : Kept t w
    · rw [if_pos c, if_pos c.2, if_pos c.1]
    · rw [if_neg c]
      split_ifs with a b
      exacts [absurd ⟨b, a⟩ c, zero_mul _, zero_mul _]

end Pingo.Scores.Twist
