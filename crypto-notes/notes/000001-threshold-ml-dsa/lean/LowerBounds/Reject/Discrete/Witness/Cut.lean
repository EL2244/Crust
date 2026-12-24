import LowerBounds.Reject.Discrete.Proof.Step
import LowerBounds.Reject.Gauss.Witness.Cut
/-! # Tests that cut the mass, on the integers

In the *local cut* at level `g` each party keeps its state with chance `min 1 (g · ratio)`, where the ratio compares the
key-free mass of its response with the mass under its key part. In the *joint cut* the test multiplies all ratios first.
For key parts with tails no heavier than a Gaussian's, the moments of the ratio are at most those of the continuous
model. -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Finset Function Common Common.Gauss Gauss
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type}

theorem mgf_gvec_zero {ι : Type} [Fintype ι] {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) (t : ι → ℝ) :
    ∫⁻ u, .ofReal (exp (∑ i, t i * u i)) ∂gvec s 0 ≤ .ofReal (exp ((∑ i, t i ^ 2 * s i ^ 2) / 2)) := by
  simp_rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [lintegral_gvec_prod _ _ fun i x => .ofReal (exp (t i * x))]
  refine (prod_le_prod' fun i _ => mgf_le (hs i) (t i)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, sum_div]

theorem mgf_pi {ι : Type} [Fintype ι] (v : ι → ℝ≥0) (t : ι → ℝ) :
    ∫⁻ g, .ofReal (exp (∑ i, t i * g i)) ∂(Measure.pi fun i => gaussianReal 0 (v i)) =
      .ofReal (exp ((∑ i, t i ^ 2 * v i) / 2)) := by
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (exp (1 * t)) := by fun_prop
  have e3 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := (∑ i, t i ^ 2 * (v i : ℝ)).toNNReal)) 1
  rw [mgf] at e3
  have := lintegral_map (μ := Measure.pi fun i => gaussianReal 0 (v i)) hm (g := fun g => ∑ i, t i * g i) (by fun_prop)
  rw [map_linear, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal 1)
    (ae_of_all _ fun t => (exp_pos _).le), e3, Real.coe_toNNReal _ (by positivity)] at this
  simp only [one_mul] at this
  rw [← this]; simp

namespace Model
variable (M : Model T R n D) (ρ : Fin T → Fin R → ℝ) (j : Fin T) (d : D)

/-- The mass of a nonce piece. -/
def mass (y : Vec R n) : ℝ := (gaussVec n (M.piece j)).real {y}

/-- The key-free mass of the response over its mass under the key part. -/
def ratio (s : State R n) : ℝ := M.mass j (s.2 + M.mul d s.1) / M.mass j s.2

/-- The continuous model with the same widths. -/
def same : Gauss.Model T R n D where
  data := M.data
  chal d := fun a b => M.chal d a b
  width := M.width
  share i r := M.piece i r ^ 2 / M.width r ^ 2
  spread := ρ
  acc _ _ := 0

variable {M}

theorem piece_ne (h : M.PiecesOk) (r : Fin R) : M.piece j r ≠ 0 := (show 0 < M.piece j r by linarith [h.2.1 j r]).ne'

theorem mass_pos (h : M.PiecesOk) (y : Vec R n) : 0 < M.mass j y :=
  ENNReal.toReal_pos (gaussVec_ne (piece_ne j h) y) (measure_ne_top _ _)

theorem ofReal_mass (y : Vec R n) : ENNReal.ofReal (M.mass j y) = gaussVec n (M.piece j) {y} :=
  ofReal_measureReal (measure_ne_top _ _)

theorem ratio_nonneg (s : State R n) : 0 ≤ M.ratio j d s := div_nonneg measureReal_nonneg measureReal_nonneg

theorem mass_mul_ratio (h : M.PiecesOk) (z u : Vec R n) :
    M.mass j (z - M.mul d u) * M.ratio j d (u, z - M.mul d u) = M.mass j z := by
  rw [ratio, sub_add_cancel, mul_div_cancel₀ _ (mass_pos j h _).ne']

theorem ratio_mean (h : M.PiecesOk) : ∫⁻ s, ENNReal.ofReal (M.ratio j d s) ∂M.stateDist j = 1 := by
  rw [M.lintegral_stateDist j d]
  simp_rw [← ofReal_mass, ← ENNReal.ofReal_mul (mass_pos j h _).le, mass_mul_ratio j d h, ofReal_mass]
  have := lintegral_countable' (μ := gaussVec n (M.piece j)) fun _ => 1
  simp only [one_mul, lintegral_const, measure_univ] at this
  simp [← this]

theorem ratio_eq (h : M.PiecesOk) (u y : Vec R n) : M.ratio j d (u, y) =
    exp (-(∑ i, M.mul d u i / M.piece j i.1 ^ 2 * y i) - (∑ i, (M.mul d u i : ℝ) ^ 2 / M.piece j i.1 ^ 2) / 2) := by
  rw [ratio, div_eq_iff (mass_pos j h _).ne', sum_div, ← sum_neg_distrib, ← sum_sub_distrib, exp_sum]
  simp only [mass, measureReal_def, gaussVec_eq, gvec_singleton, ENNReal.toReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hv := piece_ne j h i.1
  rw [gauss_apply_real hv, gauss_apply_real hv, rho, rho, ← mul_div_assoc, ← exp_add]
  congr 2; simp only [Pi.add_apply, Pi.zero_apply]; push_cast; field_simp; ring

theorem same_var (h : M.PiecesOk) (r : Fin R) : ((M.same ρ).pieceVar j r : ℝ) = M.piece j r ^ 2 := by
  have := h.1 r
  simp only [Gauss.Model.pieceVar, same]
  rw [Real.coe_toNNReal _ (by positivity)]; field_simp

theorem moment_inner (h : M.PiecesOk) (s : ℕ) (u : Vec R n) :
    ∫⁻ y, ENNReal.ofReal (M.ratio j d (u, y) ^ (s + 1)) ∂gaussVec n (M.piece j) ≤
      ∫⁻ g, .ofReal (exp (∑ i, √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i * u i)) ∂(M.same ρ).pieceDist j := by
  have hv := piece_ne j h
  have ht2 : √((s : ℝ) ^ 2 + s) ^ 2 = s ^ 2 + s := sq_sqrt (by positivity)
  generalize √((s : ℝ) ^ 2 + s) = t at ht2
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ i, (M.mul d u i : ℝ) ^ 2 / M.piece j i.1 ^ 2 := ⟨_, rfl⟩
  let a : Fin R × Fin n → ℝ := fun i => -(s + 1) * (M.mul d u i / M.piece j i.1 ^ 2)
  have e1 : ∀ y, M.ratio j d (u, y) ^ (s + 1) = exp (-((s + 1) * q / 2)) * exp (∑ i, a i * y i) := fun y => by
    rw [ratio_eq j d h, ← hq, ← exp_nat_mul, ← exp_add]
    simp only [a, mul_assoc, ← mul_sum]; push_cast; ring_nf
  have e2 : ∑ i, a i ^ 2 * M.piece j i.1 ^ 2 = (s + 1) ^ 2 * q := by
    rw [hq, mul_sum]; exact sum_congr rfl fun i _ => by have := hv i.1; simp only [a]; field_simp
  have e3 : ∀ g, ∑ i, t * (M.same ρ).coef j d g i * u i = ∑ i, t * M.mul d u i / M.piece j i.1 ^ 2 * g i := fun g => by
    have := (M.same ρ).sum_coef j d g (cast u)
    simp only [mul_assoc, ← mul_sum]
    rw [show ∑ i, (M.same ρ).coef j d g i * (u i : ℝ) = _ from this.symm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [same_var ρ j h, show (M.same ρ).mul d (cast u) i = M.mul d u i by simp [cast, mul, Gauss.Model.mul, same]]
    ring
  have e4 : ∑ i, (t * M.mul d u i / M.piece j i.1 ^ 2) ^ 2 * ((M.same ρ).pieceVar j i.1 : ℝ) = (s ^ 2 + s) * q := by
    rw [hq, mul_sum, ← ht2]
    exact sum_congr rfl fun i _ => by have := hv i.1; rw [same_var ρ j h]; field_simp
  simp_rw [e1, e3, ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Gauss.Model.pieceDist,
    mgf_pi (fun i : Fin R × Fin n => (M.same ρ).pieceVar j i.1), e4, gaussVec_eq]
  refine (mul_le_mul_right (mgf_gvec_zero (s := fun i : Fin R × Fin n => M.piece j i.1) (fun i => hv i.1) a) _).trans
    (le_of_eq ?_)
  rw [e2, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring

/-- The key part's coefficients have tails no heavier than Gaussians of widths `ρ`. -/
def LightTails (M : Model T R n D) (ρ : Fin T → Fin R → ℝ) : Prop :=
  ∀ j r t, mean (M.key j r) (fun u => .ofReal (exp (t * u))) ≤ .ofReal (exp (t ^ 2 * ρ j r ^ 2 / 2))

theorem moment_key (hρ : M.LightTails ρ) (s : ℕ) (g : Gauss.Vec R n) :
    ∫⁻ u, .ofReal (exp (∑ i, √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i * u i)) ∂M.keyDist j ≤
      ∏ r, ENNReal.ofReal (exp ((s ^ 2 + s) / 2 * (M.same ρ).factor j r * seen ((M.same ρ).chal d) fun a => g (r, a))) := by
  have ht2 : √((s : ℝ) ^ 2 + s) ^ 2 = s ^ 2 + s := sq_sqrt (by positivity)
  have hm : ∀ t : Fin R × Fin n → ℝ, ∫⁻ u, .ofReal (exp (∑ i, t i * u i)) ∂M.keyDist j ≤
      .ofReal (exp ((∑ i, t i ^ 2 * ρ j i.1 ^ 2) / 2)) := fun t => by
    simp_rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    rw [keyDist, Discrete.lintegral_pi_prod _ (f := fun i (x : ℤ) => ENNReal.ofReal (exp (t i * x)))
      fun i => measurable_of_countable _]
    simp_rw [lintegral_toMeasure]
    refine (prod_le_prod' fun i _ => hρ j i.1 (t i)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, sum_div]
  refine (hm _).trans (le_of_eq ?_)
  have e5 := (M.same ρ).sum_coef_sq j d g
  simp only [Real.coe_toNNReal _ (sq_nonneg _)] at e5
  rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => (exp_pos _).le, ← exp_sum]
  simp only [mul_pow, mul_assoc, ← mul_sum, ht2]
  rw [show ∑ i, (M.same ρ).coef j d g i ^ 2 * ρ j i.1 ^ 2 = _ from e5, mul_div_right_comm, form]

theorem ratio_moment (h : M.PiecesOk) (hρ : M.LightTails ρ) {τ : ℝ} (hτ : 0 < τ) (hc : M.ChallengesOk τ) (s : ℕ)
    (hs : ∀ r, (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * τ ^ 2 < 1) :
    ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s + 1)) ∂M.stateDist j ≤
      .ofReal (∏ r, (1 - (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * τ ^ 2) ^ (-(n / (2 * τ)) : ℝ)) := by
  have hm : ∀ u : Vec R n, Measurable fun g =>
      ENNReal.ofReal (exp (∑ i, √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i * u i)) := fun u => by
    unfold Gauss.Model.coef; fun_prop
  rw [stateDist, lintegral_prod _ (measurable_of_countable _).aemeasurable]
  refine (lintegral_mono (moment_inner ρ j d h s)).trans ?_
  refine (lintegral_lintegral_swap (μ := M.keyDist j) (ν := (M.same ρ).pieceDist j)
    (f := fun (u : Vec R n) g => ENNReal.ofReal (exp (∑ i, √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i * u i)))
    (measurable_from_prod_countable_right hm).aemeasurable).trans_le ?_
  have hf : ∀ r, Measurable fun y : Fin n → ℝ =>
      ENNReal.ofReal (exp ((s ^ 2 + s) / 2 * (M.same ρ).factor j r * seen ((M.same ρ).chal d) y)) := fun r => by
    unfold seen; fun_prop
  have hc' := Measure.infinitePi_map_curry (fun (r : Fin R) (_ : Fin n) => gaussianReal 0 ((M.same ρ).pieceVar j r))
  simp only [Measure.infinitePi_eq_pi] at hc'
  have := Gauss.lintegral_pi_prod (fun r : Fin R => Measure.pi fun _ : Fin n => gaussianReal 0 ((M.same ρ).pieceVar j r)) hf
  rw [← hc', lintegral_map_equiv] at this
  refine (lintegral_mono (moment_key ρ j d hρ s)).trans (this.trans_le ?_)
  rw [ENNReal.ofReal_prod_of_nonneg fun r _ => rpow_nonneg (sub_pos.2 (hs r)).le _]
  refine prod_le_prod' fun r _ => ?_
  have e : 2 * ((s ^ 2 + s) / 2 * (M.same ρ).factor j r * (M.same ρ).pieceVar j r) * τ ^ 2 =
      (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * τ ^ 2 := by
    have := piece_ne j h r
    rw [Gauss.Model.factor, same_var ρ j h]; simp only [same]; field_simp
  rw [← e]
  exact mgf_block ((M.same ρ).chal d) _ hτ (mul_nonneg (by positivity) ((M.same ρ).factor_nonneg j r)) (e ▸ hs r) (hc d).1.le
    (hc d).2

theorem playDist_honest : M.playDist (fun _ => honest) d = Measure.pi M.stateDist := by simp [playDist, honest]

/-- The error at fixed data and fixed states of the others, when the test cuts party `j`'s ratio. -/
theorem error_at (h : M.PiecesOk) (x : Fin T → State R n) {c g : ℝ} (hc : 0 ≤ c)
    (ha : ∀ a, M.acc d (update x j a) = c * min 1 (g * M.ratio j d a)) :
    ∫⁻ u, ∑' z, ENNReal.ofReal (hell (M.passMass j d x u z) (c * g * M.mass j z)) ∂M.keyDist j = ENNReal.ofReal c *
      ∫⁻ a, ENNReal.ofReal (hell (min 1 (g * M.ratio j d a)) (g * M.ratio j d a)) ∂M.stateDist j := by
  rw [M.lintegral_stateDist j d, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  have hp := (mass_pos j h (z - M.mul d u)).le
  rw [← ofReal_mass, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hc, ← mul_assoc,
    ← hell_mul (mul_nonneg hc hp), passMass, ha, ← mass_mul_ratio j d h z u, mass]
  congr 2 <;> ring

/-- **The local cut** is a test, is key-free under free inputs, and passes often. -/
theorem localCut (h : M.PiecesOk) {g μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hl : ∀ d x, M.acc d x = ∏ j, min 1 (g * M.ratio j d (x j)))
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s + 1)) ∂M.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ)) :
    M.TestOk ∧ M.KeyFree ε ∧ ENNReal.ofReal (g - g ^ (s + 1) * μ) ^ T ≤ M.passHonest := by
  have l0 : ∀ j d a, 0 ≤ min 1 (g * M.ratio j d a) := fun j d a =>
    le_min zero_le_one (mul_nonneg hg (ratio_nonneg j d a))
  have cut := fun j d => cut_bounds (M.stateDist j) (measurable_of_countable (M.ratio j d)) (ratio_nonneg j d) hg hs hμ0
    (ratio_mean j d h) (hμ j d)
  refine ⟨fun d x => ?_, fun j B hB hj => ?_, Gauss.Model.le_mean fun d => ?_⟩
  · rw [hl]; exact ⟨prod_nonneg fun j _ => l0 j d _, prod_le_one₀ (fun j _ => l0 j d _) fun j _ => min_le_left _ _⟩
  · let c : D → (Fin T → State R n) → ℝ := fun d x => ∏ i ∈ univ.erase j, min 1 (g * M.ratio i d (x i))
    have c0 : ∀ d x, 0 ≤ c d x := fun d x => prod_nonneg fun i _ => l0 i d _
    have ha : ∀ d x a, M.acc d (update x j a) = c d x * min 1 (g * M.ratio j d a) := fun d x a => by
      rw [hl]; exact Gauss.Model.prod_update (fun i a => min 1 (g * M.ratio i d a)) x j a
    refine ⟨fun d x z => c d x * g * M.mass j z, le_trans (Gauss.Model.mean_le_mul fun d => ?_)
      (mul_le_mul_right (le_max_right _ _) _)⟩
    have e := pass_update j d hB (M.allowed_honest j)
    rw [← hj, update_eq_self, hj] at e
    simp only [honest, cond_univ, given, ha, ENNReal.ofReal_mul (c0 d _)] at e
    simp_rw [lintegral_mul_const _ (measurable_of_countable _)] at e
    rw [e, lintegral_const_mul _ (measurable_of_countable _)]
    simp_rw [fun x => error_at j d h x (c0 d x) (ha d x)]
    rw [lintegral_mul_const _ (measurable_of_countable _), mul_left_comm]
    refine mul_le_mul_right ((cut j d).2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_)) _
    rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right (cut j d).1 _
  · simp_rw [playDist_honest, hl d, ENNReal.ofReal_prod_of_nonneg fun j _ => l0 j d _]
    rw [Gauss.lintegral_pi_prod M.stateDist (f := fun j a => ENNReal.ofReal (min 1 (g * M.ratio j d a)))
      fun j => measurable_of_countable _]
    simpa using prod_le_prod' (s := univ) fun j _ => (cut j d).1

/-- **The joint cut** is a test, is key-free under checked inputs, and passes more often. -/
theorem jointCut (h : M.PiecesOk) {g μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hl : ∀ d x, M.acc d x = min 1 (g * ∏ j, M.ratio j d (x j)))
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s + 1)) ∂M.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ ^ T / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ ^ T)) :
    M.TestOk ∧ M.KeyFreeChecked ε ∧ ENNReal.ofReal (g - g ^ (s + 1) * μ ^ T) ≤ M.passHonest := by
  have p0 : ∀ d (x : Fin T → State R n), 0 ≤ ∏ j, M.ratio j d (x j) := fun d x =>
    prod_nonneg fun j _ => ratio_nonneg j d _
  have cut := fun d => cut_bounds (Measure.pi M.stateDist) (measurable_of_countable _) (p0 d) (μ := μ ^ T) hg hs
    (by positivity) (by
      simp_rw [ENNReal.ofReal_prod_of_nonneg fun j _ => ratio_nonneg j d _]
      rw [Gauss.lintegral_pi_prod M.stateDist (f := fun j a => ENNReal.ofReal (M.ratio j d a))
        fun j => measurable_of_countable _]
      simp [ratio_mean _ d h]) (by
      simp_rw [← prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (ratio_nonneg j d _) _]
      rw [Gauss.lintegral_pi_prod M.stateDist (f := fun j a => ENNReal.ofReal (M.ratio j d a ^ (s + 1)))
        fun j => measurable_of_countable _, ENNReal.ofReal_pow hμ0]
      simpa using prod_le_prod' (s := univ) fun j _ => hμ j d)
  refine ⟨fun d x => ?_, fun j => ?_,
    Gauss.Model.le_mean fun d => by simpa only [playDist_honest, hl d] using (cut d).1⟩
  · rw [hl]; exact ⟨le_min zero_le_one (mul_nonneg hg (p0 d x)), min_le_left _ _⟩
  let c : D → (Fin T → State R n) → ℝ := fun d x => g * ∏ i ∈ univ.erase j, M.ratio i d (x i)
  have hu : ∀ d x a, g * ∏ i, M.ratio i d (update x j a i) = c d x * M.ratio j d a := fun d x a => by
    rw [Gauss.Model.prod_update (fun i a => M.ratio i d a) x j a, ← mul_assoc]
  refine ⟨fun d x z => 1 * c d x * M.mass j z, Gauss.Model.mean_le_mul fun d => ?_⟩
  have e := lintegral_update M.stateDist j (M.stateDist j) (measurable_of_countable fun x : Fin T → State R n =>
    ENNReal.ofReal (hell (min 1 (g * ∏ j, M.ratio j d (x j))) (g * ∏ j, M.ratio j d (x j))))
  rw [update_eq_self] at e
  replace e := e.trans (lintegral_lintegral_swap (f := fun x a => ENNReal.ofReal
    (hell (min 1 (g * ∏ i, M.ratio i d (update x j a i))) (g * ∏ i, M.ratio i d (update x j a i))))
    (measurable_of_countable _).aemeasurable).symm
  simp only
  simp_rw [fun x => error_at j d h x zero_le_one (g := c d x) fun a => by rw [hl, hu, one_mul], playDist_honest, hl d,
    ENNReal.ofReal_one, one_mul, ← hu]
  refine e.symm.trans_le ((cut d).2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_))
  rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right (cut d).1 _

end Model
end LowerBounds.Reject.Discrete
