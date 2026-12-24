import Ml87.Glaze.Centred.Game.Proof.Fixed.DirectionSwap
import Glaze.Game.Proof.Fixed.DirectionShrink
-- A copy of `Glaze.Centred.Game.Proof.Fixed.DirectionMove` at the constants of ML-DSA-87.
/-! # Moving a normal vector so that its direction has a given rounding -/
noncomputable section
namespace Glaze.Game.Fixed.Dir
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal RealInnerProductSpace

def rnd (u : Vec 257) (t : Fin 257) : ℤ := round (2 ^ 12 * u t)
@[fun_prop] theorem measurable_rnd : Measurable rnd := by
  refine Measurable.of_eval fun t => ?_
  simp only [rnd, round_eq]
  exact Int.measurable_floor.comp (by fun_prop)
theorem coord_le {u v : Vec 257} {δ : ℝ} (h : ‖v - u‖ ≤ δ) (t) : |v t - u t| ≤ δ := (PiLp.norm_apply_le (v - u) t).trans h
theorem near_rnd {u v : Vec 257} {δ : ℝ} (h : ‖v - u‖ ≤ δ) (t) : |2 ^ 12 * u t - rnd v t| ≤ 1 / 2 + 2 ^ 12 * δ := by
  obtain ⟨_, _⟩ := abs_le.1 (coord_le h t)
  obtain ⟨_, _⟩ := abs_le.1 (abs_sub_round (2 ^ 12 * v t))
  rw [rnd, abs_le]; constructor <;> linarith
theorem rnd_eq {u v : Vec 257} {δ : ℝ} (h : ‖v - u‖ ≤ δ) {a : Fin 257 → ℤ} (ha : ∀ t, |2 ^ 12 * u t - a t| < 1 / 2 - 2 ^ 12 * δ) :
    rnd v = a := funext fun t => by
  obtain ⟨_, _⟩ := abs_le.1 (coord_le h t)
  obtain ⟨_, _⟩ := abs_lt.1 (ha t)
  rw [rnd, round_eq_iff]; constructor <;> linarith

theorem shrink_step {e s : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) {x p : Vec 257} (hx : ‖x‖ ≤ 182) (hp : ‖p‖ = 1) {a : Fin 257 → ℤ}
    (s0 : 1 / 2 ≤ s) (s1 : s ≤ 0.5001) (xa : ∀ t, |2 ^ 12 * dirn x t - a t| ≤ s) (pa : ∀ t, |2 ^ 12 * p t - a t| ≤ 3 / 8) :
    x ≠ 0 ∧ ‖x‖ ^ 2 - ⟪p, x⟫ ^ 2 ≤ 1 ∧ ‖shrinkL e p x‖ ≤ 182 ∧ (∀ t, |2 ^ 12 * dirn (shrinkL e p x) t - a t| ≤ s - e / 10) ∧
      ‖dirn (shrinkL e p x) - dirn x‖ ≤ 14.1 / 2 ^ 12 * e := by
  have x0 : x ≠ 0 := by
    rintro rfl
    have := norm_sq_le (v := p) (b := 1 / 2 ^ 12) fun t => by
      have := xa t
      simp only [dirn, smul_zero, PiLp.zero_apply, mul_zero] at this
      obtain ⟨_, _⟩ := abs_le.1 this; obtain ⟨_, _⟩ := abs_le.1 (pa t)
      rw [abs_le]; constructor <;> linarith
    rw [hp] at this; norm_num at this
  obtain ⟨c, -, b, d⟩ := shrink_unit h0 h1 (norm_dirn x0) hp s0 s1 xa pa
  have e₁ : dirn (shrinkL e p x) = dirn (shrinkL e p (dirn x)) := by
    conv_lhs => rw [← smul_dirn x, map_smul, dirn_smul (norm_pos_iff.2 x0)]
  have e₂ : ‖x‖ ^ 2 - ⟪p, x⟫ ^ 2 = ‖x‖ ^ 2 * (1 - ⟪p, dirn x⟫ ^ 2) := by
    conv_lhs => rw [← smul_dirn x, inner_smul_right, smul_dirn x]
    ring
  have c0 : 0 ≤ 1 - ⟪p, dirn x⟫ ^ 2 := by
    have := abs_real_inner_le_norm p (dirn x)
    rw [hp, norm_dirn x0, one_mul] at this
    linarith [(sq_le_one_iff_abs_le_one _).2 this]
  have n2 : ‖x‖ ^ 2 ≤ 182 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  refine ⟨x0, e₂ ▸ (mul_le_mul n2 c c0 (by norm_num)).trans (by norm_num), ?_, e₁ ▸ b, e₁ ▸ d⟩
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by norm_num))
  rw [norm_shrinkL e hp, e₂]
  linarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ 2 - e)) (mul_nonneg (sq_nonneg ‖x‖) c0)]

/-- The vectors in the ball at which `f` has a deep rounding. -/
def region (f : Vec 257 → Vec 257) : Set (Vec 257) := {x | ‖x‖ ≤ 182 ∧ Deep (rnd (f x))}
theorem measurable_region {f : Vec 257 → Vec 257} (m : Measurable f) : MeasurableSet (region f) :=
  (measurableSet_le measurable_norm measurable_const).inter ((measurable_rnd.comp m) (to_countable {a | Deep a}).measurableSet)
def low : ℝ≥0∞ := .ofReal ((1 - 12 * 2⁻¹ ^ 63) ^ 256)
theorem low_le : low ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ (by norm_num) (by norm_num))

theorem moves (hs : Swaps) {f : Vec 257 → Vec 257} (m : Measurable f) (h : ∀ x, ‖f x - dirn x‖ ≤ 1.001 * 2⁻¹ ^ 75) :
    ∃ Ψ, Measurable Ψ ∧ (∀ x ∈ region f, Ψ x ≠ 0 ∧ rnd (dirn (Ψ x)) = rnd (f x) ∧ ‖dirn (Ψ x) - dirn x‖ ≤ 170 * 2⁻¹ ^ 75) ∧
      Carries (stdGaussian (Vec 257)) low Ψ (region f) (region dirn) := by
  refine glue _ (measurable_rnd.comp m) (measurable_rnd.comp measurable_dirn) (measurable_region m)
    (measurable_region measurable_dirn) (fun a x y => y ≠ 0 ∧ rnd (dirn y) = a ∧ ‖dirn y - dirn x‖ ≤ 170 * 2⁻¹ ^ 75) fun a => ?_
  by_cases ha : Deep a
  swap
  · have (g : Vec 257 → Vec 257) : rnd ∘ g ⁻¹' {a} ∩ region g = ∅ :=
      eq_empty_of_forall_notMem fun x hx => ha ((show rnd (g x) = a from hx.1) ▸ hx.2.2)
    exact ⟨id, measurable_id, by simp [this], fun E _ => by simp [this]⟩
  obtain ⟨p, hp, pa⟩ := id ha
  have h0 : (0 : ℝ) ≤ 12 * 2⁻¹ ^ 63 := by positivity
  have h1 : (12 * 2⁻¹ ^ 63 : ℝ) < 1 := by norm_num
  have same (x : Vec 257) : ‖dirn x - dirn x‖ ≤ 0 := by simp
  have sA (x) (hx : x ∈ rnd ∘ f ⁻¹' {a} ∩ region f) := shrink_step h0 (by norm_num) hx.2.1 hp (by norm_num) (by norm_num)
    (fun t => (show rnd (f x) = a from hx.1) ▸ near_rnd (h x) t) pa
  have sC (x) (hx : x ∈ rnd ∘ dirn ⁻¹' {a} ∩ region dirn) := shrink_step h0 (by norm_num) hx.2.1 hp (by norm_num) (by norm_num)
    (fun t => (show rnd (dirn x) = a from hx.1) ▸ near_rnd (same x) t) pa
  have meas {g : Vec 257 → Vec 257} (m : Measurable g) : MeasurableSet (rnd ∘ g ⁻¹' {a} ∩ region g) :=
    ((measurable_rnd.comp m) (measurableSet_singleton a)).inter (measurable_region m)
  obtain ⟨Φ, mΦ, hΦ, c⟩ := swap (stdGaussian (Vec 257)) hs (shrink h1.ne hp) (meas m) (meas measurable_dirn) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨-, -, b, c, -⟩ := sA x hx
      have : rnd (dirn (shrink h1.ne hp x)) = a := rnd_eq (same _) fun t => (c t).trans_lt (by norm_num)
      exact ⟨this, b, this ▸ ha⟩) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨-, -, b, c, -⟩ := sC x hx
      have : rnd (f (shrink h1.ne hp x)) = a := rnd_eq (h _) fun t => (c t).trans_lt (by norm_num)
      exact ⟨this, b, this ▸ ha⟩) low_le
    fun E hE s => gauss_shrink h0 h1 hp hE fun x hx => (s hx).elim (fun c => (sA x c).2.1) fun c => (sC x c).2.1
  refine ⟨Φ, mΦ, fun x hx => ?_, c⟩
  obtain ⟨y, e | e⟩ := hΦ x hx
  · exact ⟨(sC _ y).1, y.1, e ▸ (sA x hx).2.2.2.2.trans (by norm_num)⟩
  · refine ⟨(sC _ y).1, y.1, ?_⟩
    have : ‖dirn (shrink h1.ne hp (Φ x)) - dirn (Φ x)‖ ≤ _ := (sC _ y).2.2.2.2
    rw [e, norm_sub_rev] at this
    exact this.trans (by norm_num)

/-- The directions whose rounding may fail to be deep. -/
def shallow : Set (Vec 257) := {u | ∃ a, ¬ Deep a ∧ ∀ t, |2 ^ 12 * u t - a t| ≤ 1 / 2 + 2⁻¹ ^ 60}
theorem shallow_rare (hD : DeepRare) : stdGaussian (Vec 257) (dirn ⁻¹' shallow) ≤ .ofReal (2⁻¹ ^ 212) := by
  refine (Measure.le_map_apply measurable_dirn.aemeasurable _).trans (le_of_eq_of_le ?_ (hD.trans_eq ?_))
  · rw [sphereLaw_eq_map (by norm_num)]; rfl
  · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The direction of the moved vector has a density with a small moment. -/
theorem density (hD : DeepRare) (h2 : Second) {U : Set (Vec 257)} {Ψ : Vec 257 → Vec 257} (mU : MeasurableSet U) (mΨ : Measurable Ψ)
    (hU : ∀ x ∈ U, ‖x‖ ≤ 182) (c : Carries (stdGaussian (Vec 257)) low Ψ U (region dirn)) :
    ∃ g : Vec 257 → ℝ≥0∞, Measurable g ∧
      (∀ t, MeasurableSet t → stdGaussian (Vec 257) (U ∩ (dirn ∘ Ψ) ⁻¹' t) ≤ ∫⁻ u in t, g u ∂sphereLaw 257) ∧
      ∫⁻ u, g u ^ (16384 : ℝ) ∂sphereLaw 257 ≤ .ofReal (exp (16383 * (36.4 * 2⁻¹ ^ 95))) := by
  set γ := stdGaussian (Vec 257)
  have mV := measurable_region measurable_dirn
  set V := region dirn
  have := sphereLaw_prob (n := 257) (by norm_num)
  set ν := (γ.restrict U).map (dirn ∘ Ψ) + (γ.restrict Vᶜ).map dirn
  have hν (t) (ht : MeasurableSet t) : ν t = γ (U ∩ Ψ ⁻¹' (dirn ⁻¹' t)) + γ (Vᶜ ∩ dirn ⁻¹' t) := by
    rw [Measure.add_apply, Measure.map_apply (measurable_dirn.comp mΨ) ht, Measure.map_apply measurable_dirn ht,
      Measure.restrict_apply' mU, Measure.restrict_apply' mV.compl, inter_comm, inter_comm _ Vᶜ]; rfl
  have hσ (t) (ht : MeasurableSet t) : sphereLaw 257 t = γ (V ∩ dirn ⁻¹' t) + γ (Vᶜ ∩ dirn ⁻¹' t) := by
    rw [show sphereLaw 257 = γ.map dirn from sphereLaw_eq_map (by norm_num), Measure.map_apply measurable_dirn ht, inter_comm,
      inter_comm Vᶜ]
    exact (measure_inter_add_sdiff _ mV).symm
  have ber : (1 - 256 * (12 * 2⁻¹ ^ 63) : ℝ) ≤ (1 - 12 * 2⁻¹ ^ 63) ^ 256 := by
    have := one_add_mul_le_pow (a := -(12 * 2⁻¹ ^ 63 : ℝ)) (by norm_num) 256
    rwa [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg, Nat.cast_ofNat] at this
  have lo : ENNReal.ofReal (1 - 257 * (12 * 2⁻¹ ^ 63)) ≤ low := ENNReal.ofReal_le_ofReal (le_trans (by norm_num) ber)
  have hi : 1 ≤ ENNReal.ofReal (1 + 257 * (12 * 2⁻¹ ^ 63)) * low := by
    rw [low, ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left ber (by positivity))
  obtain ⟨g, mg, -, hg, moment⟩ := h2 _ (sphereLaw 257) ν (fun _ => 257 * (12 * 2⁻¹ ^ 63)) (2⁻¹ ^ 212) measurable_const
    (fun _ => by norm_num) (by positivity) (by
      have mB : MeasurableSet {x : Vec 257 | ‖x‖ ≤ 182} := measurableSet_le measurable_norm measurable_const
      have s : Vᶜ ⊆ {x : Vec 257 | ‖x‖ ≤ 182}ᶜ ∪ dirn ⁻¹' shallow := fun x hx => (not_and_or.1 hx).imp id fun d =>
        ⟨_, d, fun t => (near_rnd (δ := 0) (by simp) t).trans (by norm_num)⟩
      rw [hν _ .univ, preimage_univ, preimage_univ, inter_univ, inter_univ, ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_one, ← prob_add_prob_compl (μ := γ) mB, add_assoc]
      exact add_le_add (measure_mono hU) ((measure_mono s).trans
        ((measure_union_le _ _).trans (add_le_add_right (shallow_rare hD) _)))) fun t ht => by
      obtain ⟨c₁, c₂⟩ := c _ (measurable_dirn ht)
      rw [setLIntegral_const, setLIntegral_const, hν t ht, hσ t ht, mul_add, mul_add]
      refine ⟨add_le_add ((mul_le_mul_left lo _).trans c₁) (mul_le_of_le_one_left' (lo.trans low_le)), add_le_add ?_
        (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by norm_num)))⟩
      exact (le_mul_of_one_le_left' hi).trans (by rw [mul_assoc]; exact mul_le_mul_right c₂ _)
  refine ⟨g, mg, fun t ht => ?_, moment.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))⟩
  · rw [← hg t ht, hν t ht]; exact le_self_add
  · rw [integral_const, probReal_univ, one_smul]; norm_num

end Glaze.Game.Fixed.Dir
