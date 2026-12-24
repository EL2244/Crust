import LowerBounds.Reject.Checked.Proof.Tail
import LowerBounds.Reject.Checked.Proof.Variance
import LowerBounds.Reject.Checked.Proof.Inverse
import LowerBounds.Reject.Checked.Proof.Joint
import LowerBounds.Reject.Gauss.Proof.Bound
/-! # The bound for all parties as one -/
noncomputable section
namespace LowerBounds.Reject.Checked
open MeasureTheory ProbabilityTheory Real Set Function Common LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

theorem ofReal_rpow_half (a : ℝ) : ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal √a := by
  rw [← ofReal_sqrt_sq a, ← ENNReal.rpow_mul]; norm_num

/-- The step at one point, for a density that a Gaussian `X` of variance `q` bounds by `φ exp(X)`. -/
theorem gauss_point {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) {q φ : ℝ} (hq : 0 ≤ q) (hφ : 0 < φ) (hmap : P.map X = gaussianReal 0 q.toNNReal) {m : ℕ}
    (hm : 2 ≤ m) {K κ η : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hκm : κ ≤ 2 * m) (hη : 0 < η) {F e : Ω → ℝ≥0∞}
    (hF : Measurable F) (he : Measurable e) (G : ℝ≥0∞)
    (h1 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (h2 : ∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (hb : ∀ u, F u ≤ ENNReal.ofReal (φ * exp (X u))) :
    ∫⁻ u, F u ∂P ≤ ENNReal.ofReal ((1 + η) * (exp (-κ) * (κ / depth m K) ^ κ)) *
        (ENNReal.ofReal φ * (ENNReal.ofReal q)⁻¹ ^ (κ / 2)) +
      ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ u, e u ∂P := by
  have hL := depth_pos m hK
  rcases hq.eq_or_lt with rfl | hq
  · rw [ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hφ).ne', ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    simp
  set χ := √q with hχd
  have hχ : 0 < χ := sqrt_pos.2 hq
  have hχ2 : χ ^ 2 = q := sq_sqrt hq.le
  let Y : Ω → ℝ := fun u => -χ⁻¹ * X u
  have hY : Measurable Y := hX.const_mul _
  have hmapY : P.map Y = gaussianReal 0 1 := by
    rw [show Y = (fun x => -χ⁻¹ * x) ∘ X from rfl, ← Measure.map_map (by fun_prop) hX, hmap,
      gaussianReal_map_const_mul, mul_zero]
    congr 1; ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hq.le, NNReal.coe_one]
    rw [← hχ2]; field_simp
  have tr : ∀ {f : ℝ → ℝ≥0∞}, Measurable f → ∫⁻ u, f (Y u) ∂P = ∫⁻ y, f y ∂gaussianReal 0 1 :=
    fun hf => by rw [← hmapY, lintegral_map hf hY]
  have hw := measurable_weight K
  have hr : 0 ≤ rarity K := by unfold rarity; positivity
  have hp := point P hF he (hw.comp hY) G (S := √(rarity K)) (sqrt_nonneg _) hη ((tr hw).trans (weight_mean hK))
    ((tr (f := fun y => weight K y ^ 2) (hw.pow_const 2)).trans_le (by rw [sq_sqrt hr]; exact weight_sq hK)) h1 h2
  refine hp.trans (add_le_add_left ?_ _)
  have hA : ∫⁻ u, (weight K ∘ Y) u * F u ^ (1 / 2 : ℝ) ∂P ≤ ENNReal.ofReal φ ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (exp (-κ / 2) * (κ / (χ * depth m K)) ^ (κ / 2)) := by
    have hf : Measurable fun y => weight K y * ENNReal.ofReal (exp (-(χ * y) / 2)) := hw.mul (by fun_prop)
    refine le_trans ?_ (mul_le_mul_right (weight_exp_order hm hK hχ hκ hκm) _)
    have hf' : Measurable fun u => weight K (Y u) * ENNReal.ofReal (exp (-(χ * Y u) / 2)) := hf.comp hY
    rw [← tr hf, ← lintegral_const_mul _ hf']
    refine lintegral_mono fun u => ?_
    have e3 : F u ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal φ ^ (1 / 2 : ℝ) * ENNReal.ofReal (exp (-(χ * Y u) / 2)) := by
      rw [show exp (-(χ * Y u) / 2) = exp (X u) ^ (1 / 2 : ℝ) by
          rw [← exp_mul]; congr 1; simp only [Y]; field_simp,
        ← ENNReal.ofReal_rpow_of_pos (exp_pos _), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.ofReal_mul hφ.le]
      exact ENNReal.rpow_le_rpow (hb u) (by norm_num)
    simp only [Function.comp]
    rw [mul_left_comm]; exact mul_le_mul_right e3 _
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hA (by norm_num)) _).trans (le_of_eq ?_)
  have e4 : (exp (-κ / 2) * (κ / (χ * depth m K)) ^ (κ / 2)) ^ (2 : ℝ) =
      exp (-κ) * (κ / depth m K) ^ κ * q⁻¹ ^ (κ / 2) := by
    rw [mul_rpow (by positivity) (by positivity), ← exp_mul, ← rpow_mul (by positivity),
      show κ / (χ * depth m K) = κ / depth m K * χ⁻¹ by field_simp, mul_rpow (by positivity) (by positivity), ← hχ2,
      ← inv_pow, ← rpow_natCast, ← rpow_mul (by positivity), mul_assoc]
    congr 2 <;> congr 1 <;> push_cast <;> ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq, ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by norm_num), e4, ← ENNReal.ofReal_inv_of_pos hq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := 1 + η) (by positivity)]
  ring

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (d : D)

/-- The variance of the joint shift, seen from the responses `z`. -/
def jointForm (z : Fin T → Vec R n) : ℝ := ∑ i, form (M.chal d) (M.factor i) (z i)

theorem jointForm_nonneg (z : Fin T → Vec R n) : 0 ≤ jointForm M d z :=
  Finset.sum_nonneg fun i _ => form_nonneg _ (M.factor_nonneg i) _

theorem measurable_jointForm : Measurable (jointForm M d) :=
  Finset.measurable_sum _ fun i _ => (measurable_form _ _).comp (measurable_pi_apply i)

theorem dens_le (y : Fin T → Vec R n) : dens M y ≤ ∏ i, ∏ rk : Fin R × Fin n, (√(2 * π * M.pieceVar i rk.1))⁻¹ :=
  Finset.prod_le_prod₀ (fun i _ => M.pieceDensity_nonneg i _) fun i _ =>
    Finset.prod_le_prod₀ (fun _ _ => gaussianPDFReal_nonneg _ _ _) fun rk _ =>
      mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))

theorem measurable_section {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {f : A → B → C}
    (hf : Measurable fun p : A × B => f p.1 p.2) (a : A) : Measurable (f a) := hf.comp measurable_prodMk_left

theorem joint_le (ht : M.TestOk) (z u : Fin T → Vec R n) : joint M d z u ≤ dens M fun i => z i - M.mul d (u i) :=
  mul_le_of_le_one_right (dens_nonneg M _) ((ht d).2 _).2

theorem dens_shift (h : M.PiecesOk) (z u : Fin T → Vec R n) :
    (dens M fun i => z i - M.mul d (u i)) ≤ dens M z * exp (∑ i, ∑ k, M.coef i d (z i) k * u i k) := by
  rw [dens, dens, exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => M.pieceDensity_nonneg i _) fun i _ => ?_
  rw [← M.sum_coef]
  exact density_shift (fun rk => M.pieceVar i rk.1) (fun rk => M.pieceVar_ne i h rk.1) (z i) (M.mul d (u i))

theorem map_joint (z : Fin T → Vec R n) :
    (Measure.pi M.keyDist).map (fun u => ∑ i, ∑ k, M.coef i d (z i) k * u i k) =
      gaussianReal 0 (jointForm M d z).toNNReal :=
  map_sum M.keyDist (X := fun i u => ∑ k, M.coef i d (z i) k * u k) (fun i => by fun_prop)
    (v := fun i => form (M.chal d) (M.factor i) (z i)) (fun i => form_nonneg _ (M.factor_nonneg i) _)
    fun i => by rw [Model.keyDist, map_linear, M.sum_coef_sq]

theorem near_constant (ht : M.TestOk) {G : Fin T → (Fin T → State R n) × Vec R n → ℝ} (hG : ∀ j, Measurable (G j))
    (a : Fin T → State R n) (z : Fin T → Vec R n) :
    ∃ c, 0 ≤ c ∧ ∫⁻ u, ENNReal.ofReal ((√(joint M d z u) - c) ^ 2) ∂Measure.pi M.keyDist ≤
      ∑ j, ∫⁻ u, ENNReal.ofReal (hell (joint M d z u) (lifted M d j (G j) (a j) z u)) ∂Measure.pi M.keyDist :=
  efron_stein M.keyDist (f := fun u => √(joint M d z u)) (g := fun j u => √(lifted M d j (G j) (a j) z u))
    (measurable_section (measurable_joint M d ht) z).sqrt
    (fun j => (measurable_section (measurable_lifted M d j (hG j) (a j)) z).sqrt)
    (fun u => ⟨sqrt_nonneg _, sqrt_le_sqrt ((joint_le M d ht z u).trans (dens_le M _))⟩)
    fun j u b => by simp only [lifted_update]

theorem at_responses (ht : M.TestOk) (h : M.PiecesOk) {m : ℕ} (hm : 2 ≤ m) {K κ η : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hκm : κ ≤ 2 * m) (hη : 0 < η) {G : Fin T → (Fin T → State R n) × Vec R n → ℝ} (hG : ∀ j, Measurable (G j))
    (a : Fin T → State R n) (z : Fin T → Vec R n) :
    ∫⁻ u, ENNReal.ofReal (joint M d z u) ∂Measure.pi M.keyDist ≤
      ENNReal.ofReal ((1 + η) * (exp (-κ) * (κ / depth m K) ^ κ)) *
        (ENNReal.ofReal (dens M z) * (ENNReal.ofReal (jointForm M d z))⁻¹ ^ (κ / 2)) +
      ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) *
        ∑ j, ∫⁻ u, ENNReal.ofReal (hell (joint M d z u) (lifted M d j (G j) (a j) z u)) ∂Measure.pi M.keyDist := by
  have hJ := measurable_section (measurable_joint M d ht) z
  obtain ⟨c, hc, hes⟩ := near_constant M d ht hG a z
  have hX : Measurable fun u : Fin T → Vec R n => ∑ i, ∑ k, M.coef i d (z i) k * u i k := by fun_prop
  have he : Measurable fun u => ENNReal.ofReal ((√(joint M d z u) - c) ^ 2) :=
    ((hJ.sqrt.sub_const c).pow_const 2).ennreal_ofReal
  have hφ : 0 < dens M z := Finset.prod_pos fun i _ => pieceDensity_pos M h i (z i)
  refine (gauss_point _ hX (jointForm_nonneg M d z) hφ (map_joint M d z) hm hK hκ hκm hη hJ.ennreal_ofReal he
    (ENNReal.ofReal (c ^ 2)) (fun u => ?_) (fun u => ?_)
    fun u => ENNReal.ofReal_le_ofReal ((joint_le M d ht z u).trans (dens_shift M d h z u))).trans
    (add_le_add_right (mul_le_mul_right hes _) _)
  · simp only [ofReal_rpow_half, sqrt_sq hc, sqrt_sq_eq_abs]
    rw [← ENNReal.ofReal_add hc (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (√(joint M d z u) - c)])
  · simp only [ofReal_rpow_half, sqrt_sq hc, sqrt_sq_eq_abs]
    rw [← ENNReal.ofReal_add (sqrt_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (√(joint M d z u) - c)])

/-- The bound on the inverse moments of the joint shift's variance. -/
def inverse (τ : ℝ) (w : Fin R → ℝ) (m : ℕ) : ℝ := ∏ p : Fin T × Fin R,
  (w p.2 / T / (2 * (M.factor p.1 p.2 * M.pieceVar p.1 p.2) * τ ^ 2 * (n / (2 * τ) - m * (w p.2 / T)))) ^ (w p.2 / T)

variable {M}

theorem pos_of_weights {τ : ℝ} {w : Fin R → ℝ} {m : ℕ} (hτ : 0 < τ) (hw : Weights (n * T) (m * τ) w) :
    (0 : ℝ) < n ∧ (0 : ℝ) < T := by
  obtain ⟨r, -⟩ := Finset.nonempty_of_sum_ne_zero (hw.2.1.trans_ne one_ne_zero)
  have := hw.1 r
  have h : (0 : ℝ) < n * T := lt_of_le_of_lt (by positivity) (hw.2.2 r)
  exact (pos_iff_pos_of_mul_pos h).1 |> fun f => by
    have hn : (0 : ℝ) < n := n.cast_nonneg.lt_of_ne fun e => by rw [← e, zero_mul] at h; exact h.false
    exact ⟨hn, f hn⟩

theorem room {τ : ℝ} {w : Fin R → ℝ} {m : ℕ} (hτ : 0 < τ) (hw : Weights (n * T) (m * τ) w) (r : Fin R) :
    m * (w r / T) < n / (2 * τ) := by
  have hT := (pos_of_weights hτ hw).2
  rw [← mul_div_assoc, div_lt_div_iff₀ hT (by positivity)]; linarith [hw.2.2 r]

theorem sum_pairs {τ : ℝ} {w : Fin R → ℝ} {m : ℕ} (hτ : 0 < τ) (hw : Weights (n * T) (m * τ) w) :
    ∑ p : Fin T × Fin R, w p.2 / T = 1 := by
  have hT := (pos_of_weights hτ hw).2
  simp only [Fintype.sum_prod_type, ← Finset.sum_div, hw.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, div_self hT.ne']

theorem inverse_nonneg {τ : ℝ} {w : Fin R → ℝ} {m : ℕ} (hτ : 0 < τ) (hw : Weights (n * T) (m * τ) w) :
    0 ≤ inverse M τ w m := Finset.prod_nonneg fun p _ => rpow_nonneg (by
  have := M.factor_nonneg p.1 p.2; have := sub_pos.2 (room hτ hw p.2); have := hw.1 p.2; positivity) _

theorem moment_le (h : M.PiecesOk) {τ κ : ℝ} {w : Fin R → ℝ} {m : ℕ} (hτ : 0 < τ) (hc : M.ChallengesOk τ) (hm : 2 ≤ m)
    (hw : Weights (n * T) (m * τ) w) (hs : ∀ j r, 0 < w r → M.spread j r ≠ 0) (hκ : 0 < κ) (hκm : κ ≤ 2 * m) :
    ∫⁻ z, (ENNReal.ofReal (jointForm M d z))⁻¹ ^ (κ / 2) ∂Measure.pi M.pieceDist ≤
      ENNReal.ofReal (inverse M τ w m ^ (κ / 2)) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have hT := (pos_of_weights hτ hw).2
  have hθ : ∀ j r, 0 ≤ M.factor j r * M.pieceVar j r := fun j r => mul_nonneg (M.factor_nonneg j r) (NNReal.coe_nonneg _)
  have inv := inverse_moment (Measure.pi M.pieceDist) (measurable_jointForm M d) (jointForm_nonneg M d)
    (A := fun p : Fin T × Fin R => 2 * (M.factor p.1 p.2 * M.pieceVar p.1 p.2) * τ ^ 2) (w := fun p => w p.2 / T)
    (a := n / (2 * τ)) i (by positivity) (fun p => by have := hθ p.1 p.2; positivity)
    (fun p => div_nonneg (hw.1 _) hT.le) (sum_pairs hτ hw) (fun p => by exact_mod_cast room hτ hw p.2)
    (fun p hp => by
      have h0 : (0 : ℝ) < M.pieceVar p.1 p.2 := by exact_mod_cast pos_iff_ne_zero.2 (M.pieceVar_ne p.1 h p.2)
      have := sq_pos_of_ne_zero (hs p.1 p.2 ((div_pos_iff_of_pos_right hT).1 hp))
      unfold Model.factor; positivity)
    fun t ht => by
      simp_rw [jointForm, Finset.sum_mul, ← Finset.sum_neg_distrib, exp_sum]
      rw [integral_fintype_prod_eq_prod (fun j (y : Vec R n) => exp (-(form (M.chal d) (M.factor j) y * t))),
        Fintype.prod_prod_type]
      exact Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun _ => (exp_pos _).le) fun j _ =>
        laplace_form (M.chal d) (fun r => M.pieceVar j r) (M.factor_nonneg j) hτ ht (hc d).1 (hc d).2
  have hq : Measurable fun z => (ENNReal.ofReal (jointForm M d z))⁻¹ ^ (i + 1) :=
    (measurable_jointForm M d).ennreal_ofReal.inv.pow_const _
  have hp : κ / (2 * (i + 1 : ℕ)) ≤ 1 := (div_le_one (by positivity)).2 hκm
  have jen := ENNReal.lintegral_mul_norm_pow_le (μ := Measure.pi M.pieceDist) hq.aemeasurable (g := fun _ => 1)
    aemeasurable_const (p := κ / (2 * (i + 1 : ℕ))) (q := 1 - κ / (2 * (i + 1 : ℕ))) (by positivity) (by linarith)
    (by ring)
  have e : ((i + 1 : ℕ) : ℝ) * (κ / (2 * (i + 1 : ℕ))) = κ / 2 := by field_simp
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    e] at jen
  have hi := inverse_nonneg (M := M) hτ hw
  refine jen.trans ?_
  rw [← e, rpow_mul hi, rpow_natCast, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  simp only [ENNReal.rpow_natCast]
  refine inv.trans (le_of_eq ?_)
  simp only [inverse]; push_cast; rfl

theorem inverse_le (h : M.PiecesOk) {τ b₀ : ℝ} {w : Fin R → ℝ} {m : ℕ} (hτ : 0 < τ) (hw : Weights (n * T) (m * τ) w)
    (hb : b₀ ≠ 0) (hW : M.Wide τ w b₀) : discount (n * T) (m * τ) w * T ^ 2 * b₀ ^ 2 * inverse M τ w m ≤ 1 := by
  obtain ⟨hn, hT⟩ := pos_of_weights hτ hw
  have hi := inverse_nonneg (M := M) hτ hw
  have hq : ∀ r, 0 < 1 - 2 * (m * τ) * w r / (n * T) := fun r => by
    rw [sub_pos, div_lt_one (by positivity)]; exact hw.2.2 r
  have hβ : ∀ j r, 0 ≤ n * τ * M.spread j r ^ 2 / M.width r ^ 2 / w r := fun j r => by have := hw.1 r; positivity
  have root : ∀ {x : ℝ}, 0 ≤ x → x = ∏ _j : Fin T, x ^ (1 / T : ℝ) := fun hx => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div,
      rpow_inv_natCast_pow hx (by exact_mod_cast hT.ne')]
  have e1 : discount (n * T) (m * τ) w = ∏ p : Fin T × Fin R, (1 - 2 * (m * τ) * w p.2 / (n * T)) ^ (w p.2 / T) := by
    rw [root (x := discount (n * T) (m * τ) w) (Finset.prod_nonneg fun r _ => rpow_nonneg (hq r).le _),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [discount, ← Real.finsetProd_rpow _ _ fun r _ => rpow_nonneg (hq r).le _]
    exact Finset.prod_congr rfl fun r _ => by rw [← rpow_mul (hq r).le, mul_one_div]
  have e2 : b₀ ^ 2 ≤ ∏ p : Fin T × Fin R, (n * τ * M.spread p.1 p.2 ^ 2 / M.width p.2 ^ 2 / w p.2) ^ (w p.2 / T) := by
    rw [root (sq_nonneg b₀), Fintype.prod_prod_type]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    refine (rpow_le_rpow (sq_nonneg _) (hW j) (by positivity)).trans (le_of_eq ?_)
    rw [← Real.finsetProd_rpow _ _ fun r _ => rpow_nonneg (hβ j r) _]
    exact Finset.prod_congr rfl fun r _ => by rw [← rpow_mul (hβ j r), mul_one_div]
  have e3 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun p : Fin T × Fin R => w p.2 / T)
    (fun p => M.share p.1 p.2 / T) (fun p _ => div_nonneg (hw.1 _) hT.le) (sum_pairs hτ hw)
    fun p _ => div_nonneg (h.2.1 _ _).le hT.le
  have e4 : ∑ p : Fin T × Fin R, w p.2 / T * (M.share p.1 p.2 / T) ≤ 1 / T ^ 2 := by
    rw [Fintype.sum_prod_type_right, ← hw.2.1, Finset.sum_div]
    refine Finset.sum_le_sum fun r _ => ?_
    simp only [← Finset.mul_sum, ← Finset.sum_div]
    have := hw.1 r
    calc w r / T * ((∑ j, M.share j r) / T) ≤ w r / T * (1 / T) := by gcongr; exact h.2.2 r
      _ = _ := by ring
  have e5 : discount (n * T) (m * τ) w * (∏ p : Fin T × Fin R,
      (n * τ * M.spread p.1 p.2 ^ 2 / M.width p.2 ^ 2 / w p.2) ^ (w p.2 / T)) * inverse M τ w m =
      ∏ p : Fin T × Fin R, (M.share p.1 p.2 / T) ^ (w p.2 / T) := by
    rw [e1, inverse, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rcases (hw.1 p.2).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have h1 := sub_pos.2 (room hτ hw p.2)
    have h2 := h.1 p.2
    have h3 := h.2.1 p.1 p.2
    have h4 := Model.spread_ne hb hW p.1 p.2 h0
    have h5 : 1 - 2 * (m * τ) * w p.2 / (n * T) = (n / (2 * τ) - m * (w p.2 / T)) * (2 * τ / n) := by field_simp
    rw [Model.factor, M.coe_pieceVar p.1 h, h5, ← mul_rpow (by positivity) (by positivity),
      ← mul_rpow (by positivity) (by positivity)]
    congr 1
    generalize (n : ℝ) / (2 * τ) - m * (w p.2 / T) = s at h1
    field_simp
  have hd : 0 ≤ discount (n * T) (m * τ) w := Finset.prod_nonneg fun r _ => rpow_nonneg (hq r).le _
  have e6 : discount (n * T) (m * τ) w * b₀ ^ 2 * inverse M τ w m ≤ 1 / T ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hd) hi).trans (e5.trans_le (e3.trans e4))
  rw [le_div_iff₀ (by positivity)] at e6
  linarith

theorem lowerBound_holds : LowerBound := by
  intro T R n D M τ ε b₀ K κ w m ht h hτ hc hm hw hW hε hk hK hx hκ0 hκm hκb
  obtain ⟨hn, hT⟩ := pos_of_weights hτ hw
  set x := gain (T * ε) K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 (by positivity)) (by positivity)
  have hx1 : 0 < 1 - x := sub_pos.2 hx
  have hp1 : M.passHonest ≤ 1 := Model.pass_le_one ht M.allowed_honest
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine hp1.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [neg_zero, exp_zero, one_le_div (by positivity)]; nlinarith
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  have hL := depth_pos m hK
  have hη : 0 < x / (1 - x) := by positivity
  have hi := inverse_nonneg (M := M) hτ hw
  have hkept : (κ / depth m K) ^ κ * inverse M τ w m ^ (κ / 2) ≤ 1 := by
    have hd : 0 ≤ discount (n * T) (m * τ) w := Finset.prod_nonneg fun r _ => rpow_nonneg (by
      rw [sub_nonneg, div_le_one (by positivity)]; exact (hw.2.2 r).le) _
    have h1 : (κ / depth m K) ^ 2 ≤ discount (n * T) (m * τ) w * T ^ 2 * b₀ ^ 2 := by
      rw [← sq_sqrt hd, ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_iff₀ hL]; linarith
    rw [show (κ / depth m K) ^ κ = ((κ / depth m K) ^ 2) ^ (κ / 2) by
      rw [← rpow_natCast, ← rpow_mul (by positivity)]; congr 1; push_cast; ring, ← mul_rpow (sq_nonneg _) hi]
    exact rpow_le_one (by positivity) ((mul_le_mul_of_nonneg_right h1 hi).trans (inverse_le h hτ hw hb hW))
      (by positivity)
  choose G hG herr using hk
  set lam := (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 with hlam
  have step : ∀ d, ∫⁻ s, ENNReal.ofReal (M.acc d s) ∂M.playDist (fun _ => honest) d ≤
      ENNReal.ofReal ((1 + x / (1 - x)) * exp (-κ)) + ENNReal.ofReal lam *
        ∑ j, ∫⁻ s, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d s u z) (G j d (s, z)))
          ∂volume ∂M.keyDist j ∂M.playDist (fun _ => honest) d := fun d => by
    choose a ha using fun j => exists_lifted M d ht h j (hG j d)
    have hq : Measurable fun z => (ENNReal.ofReal (jointForm M d z))⁻¹ ^ (κ / 2) :=
      (measurable_jointForm M d).ennreal_ofReal.inv.pow_const _
    have hd : Measurable fun z => ENNReal.ofReal (dens M z) * (ENNReal.ofReal (jointForm M d z))⁻¹ ^ (κ / 2) :=
      (measurable_dens M).ennreal_ofReal.mul hq
    rw [pass_eq M d ht h]
    refine (lintegral_mono fun z => at_responses M d ht h hm hK hκ hκm hη (fun j => hG j d) a z).trans ?_
    rw [lintegral_add_left (hd.const_mul _), lintegral_const_mul _ hd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_pieces M h hq, lintegral_finsetSum _ fun j _ => (measurable_hell (measurable_joint M d ht)
        (measurable_lifted M d j (hG j d) (a j))).lintegral_prod_right']
    refine add_le_add ?_ (mul_le_mul_right (Finset.sum_le_sum fun j _ => ha j) _)
    refine (mul_le_mul_right (moment_le d h hτ hc hm hw (Model.spread_ne hb hW) hκ hκm) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, mul_assoc]
    gcongr
    exact mul_le_of_le_one_right (exp_pos _).le hkept
  have total : M.passHonest ≤ ENNReal.ofReal ((1 + x / (1 - x)) * exp (-κ)) +
      ENNReal.ofReal lam * ∑ j, M.simError j (fun _ => honest) (G j) := by
    refine (ENNReal.tsum_le_tsum fun d => mul_le_mul_right (step d) (M.data d)).trans (le_of_eq ?_)
    simp only [mul_add, mul_left_comm (M.data _), Finset.mul_sum, Model.simError, mean]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, M.data.tsum_coe, one_mul,
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [ENNReal.tsum_mul_left]
  have hsum : ∑ j, M.simError j (fun _ => honest) (G j) ≤ ENNReal.ofReal (T * ε) * M.passHonest := by
    refine (Finset.sum_le_sum fun j _ => herr j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul hT.le,
      ENNReal.ofReal_natCast, mul_assoc]
  have hl : lam * (T * ε) = x := by
    have : (1 + √(rarity K)) ^ 2 * (T * ε) = x ^ 2 := by
      rw [hxd, gain, mul_pow, sq_sqrt (by positivity)]; ring
    rw [hlam, mul_assoc, this]; field_simp; ring
  have fin := total.trans (add_le_add_right (mul_le_mul_right hsum _) _)
  have hp0 := M.passHonest.toReal_nonneg
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hl,
    ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp1), ← ENNReal.ofReal_mul hx0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at fin
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (1 + x / (1 - x)) * exp (-κ) = exp (-κ) / (1 - x) := by field_simp; ring
  rw [e] at fin
  rw [sq, ← div_div, le_div_iff₀ hx1]; linarith

end LowerBounds.Reject.Checked
