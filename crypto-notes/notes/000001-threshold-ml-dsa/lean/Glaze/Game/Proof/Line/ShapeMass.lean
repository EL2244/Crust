import Glaze.Game.Proof.Line.ShapeSeries
/-! # The mass of the tilted shifts and cosine -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg)
open scoped ENNReal
namespace Shape
variable {ρ : Row} {c : Chal} {σ : ℤ} {t : ℕ} {x : Entry}

theorem idiv (v d : ℤ) (hd : 0 < d) : ((v / d : ℤ) : ℝ) ≤ v / d ∧ (v : ℝ) / d - 1 ≤ (v / d : ℤ) := by
  have d0 : (0 : ℝ) < d := Int.cast_pos.2 hd
  have a := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le v hd.ne')
  have b := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self v hd)
  rw [Int.cast_mul] at a b
  rw [Int.cast_add, Int.cast_one] at b
  rw [le_div_iff₀ d0, sub_le_iff_le_add, div_le_iff₀ d0]; exact ⟨a, b.le⟩
theorem isqrt {n : ℤ} {a : ℝ} (a0 : 0 ≤ a) (h : a ^ 2 = n) : (n.sqrt : ℝ) ≤ a ∧ a ≤ n.sqrt + 1 := by
  lift n to ℕ using Int.cast_nonneg_iff.1 (h ▸ sq_nonneg a)
  rw [Int.sqrt_natCast, Int.cast_natCast, ← sqrt_sq a0, h, Int.cast_natCast]
  exact ⟨nat_sqrt_le_real_sqrt, real_sqrt_le_nat_sqrt_succ⟩

/-- The tilt times both norms. -/
def lam (ρ : Row) (c : Chal) (σ : ℤ) (t : ℕ) (x : Entry) : ℝ := t * (‖padded ρ c σ x‖ * ‖dir x‖)
/-- The excess at the cosine. -/
def gain (x : Entry) (y : (ZMod 32 × ZMod 32) × ℝ) : ℝ :=
  excess (Qty.lo (shell (x.j + y.1.1) (x.j' + y.1.2))) (Qty.hi (shell (x.j + y.1.1) (x.j' + y.1.2))) y.2

theorem bound_eq (y) : t * bound ρ c σ x y = lam ρ c σ t x * gain x y + t * margin ρ σ := by
  have l := Qty.shell_lt (x.j + y.1.1) (x.j' + y.1.2)
  obtain ⟨e1, e2⟩ := Qty.tables _ l
  simp only [bound, e1, e2, lam, gain, margin]
  rw [mul_assoc (t : ℝ), ← Qty.excess_mul (Qty.ends l).le (by positivity), Qty.lo, Qty.hi, ← mul_add]
  congr 1
  push_cast
  norm_num
  ring
theorem measurable_gain : Measurable (gain x) :=
  Qty.measurable_excess.comp (f := fun y : (ZMod 32 × ZMod 32) × ℝ => (y.2, (x.j, x.j') + y.1)) (by fun_prop)
instance : IsProbabilityMeasure shape := by
  have := unif_prob (ZMod 32 × ZMod 32)
  have := projLaw_prob 256 1
  unfold shape; infer_instance
theorem gain_law : shape.map (gain x) = Qty.bare := by
  have := unif_prob (ZMod 32 × ZMod 32)
  have := projLaw_prob 256 1
  have s : (Glaze.unif (ZMod 32 × ZMod 32)).map ((x.j, x.j') + ·) = Glaze.unif _ := by
    rw [Glaze.unif, Measure.map_smul _ (measurable_const_add _).aemeasurable, map_add_left_eq_self]
  rw [Qty.bare, excessLaw, ← Measure.prod_swap, ← s, ← Measure.map_id (μ := projLaw 256 1),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_map measurable_swap (by fun_prop),
    Measure.map_map Qty.measurable_excess (by fun_prop)]
  rfl
theorem gain_le (y) : |gain x y| ≤ 23.6 * |y.2| := by
  obtain ⟨a, b, c⟩ := Qty.hi_le (Qty.shell_lt (x.j + y.1.1) (x.j' + y.1.2))
  exact (abs_excess_le a b).trans (mul_le_mul_of_nonneg_right c (abs_nonneg _))
theorem gain_bound : ∀ᵐ y ∂shape, |gain x y| ≤ 23.6 := by
  have := Qty.bare_bound
  rwa [← gain_law (x := x), ae_map_iff measurable_gain.aemeasurable (measurableSet_le (by fun_prop) measurable_const)] at this
theorem integrable_gain (l : ℝ) : Integrable (fun y => exp (l * gain x y)) shape :=
  integrable_comp_bdd (f := fun y => exp (l * y)) (by fun_prop) measurable_gain gain_bound
theorem mgf_eq (l : ℝ) : mgf l = ∫ y, exp (l * gain x y) ∂shape := by
  rw [mgf, ← gain_law (x := x), integral_map measurable_gain.aemeasurable (by fun_prop)]
theorem integral_bound : ∫ y, exp (t * bound ρ c σ x y) ∂shape = exp (t * margin ρ σ) * mgf (lam ρ c σ t x) := by
  simp only [bound_eq, exp_add, integral_mul_const, ← mgf_eq]
  exact mul_comm ..
theorem integrable_bound : Integrable (fun y => exp (t * bound ρ c σ x y)) shape := by
  simp only [bound_eq, exp_add]; exact (integrable_gain _).mul_const _
theorem tilted_eq : (shape.tilted fun y => t * bound ρ c σ x y) =
    shape.withDensity fun y => .ofReal (exp (lam ρ c σ t x * gain x y) / mgf (lam ρ c σ t x)) := by
  rw [Measure.tilted, integral_bound]
  simp only [bound_eq, exp_add, mul_comm (exp (t * margin ρ σ)), mul_div_mul_right _ _ (exp_pos _).ne']

theorem lam_nonneg : 0 ≤ lam ρ c σ t x := by unfold lam; positivity
theorem tilts : ∀ ρ ∈ rows, tilt ρ * ρ.bt * 4101 ≤ 4 * 4096 * 1000 ∧ tilt ρ ≤ 100 := by decide +kernel
theorem tilt_le (h : Cheats ρ c σ t x) : (t : ℝ) ≤ 100 := by exact_mod_cast h.tilt.trans (tilts ρ h.row).2
theorem lam_le (h : Cheats ρ c σ t x) : lam ρ c σ t x ≤ 4 := by
  have n : ‖padded ρ c σ x‖ * ‖dir x‖ ≤ 4101 / 4096 * ρ.B := Qty.norm_mul_le h.row h.side x c h.small.2.2.1 h.small.2.2.2
  have s := (Prem.rowFacts h.row).scale
  have b : ρ.B ≤ ρ.bt / 1000 := by
    rw [Row.B, Row.b, div_le_iff₀ s]; linarith [Int.floor_le (ρ.scale * ρ.bt / 1000)]
  have k : (t : ℝ) * ρ.bt * 4101 ≤ 4 * 4096 * 1000 := by
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.tilt)).trans (tilts ρ h.row).1
  have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
  rw [lam]
  linarith [mul_le_mul_of_nonneg_left n t0, mul_le_mul_of_nonneg_left b t0]
theorem scale_mem (h : ρ ∈ rows) : 1 ≤ ρ.scale ∧ ρ.scale ≤ 2 ^ 23 := by
  obtain ⟨-, -, -, ⟨m1, m2⟩, -⟩ := Prem.rows_nat ρ h
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have m1 : (1 : ℝ) ≤ ρ.m₀ := by exact_mod_cast m1
  have m2 : (ρ.m₀ : ℝ) ≤ 12 := by exact_mod_cast m2
  rw [Row.scale, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith
theorem norms_sq (h : Cheats ρ c σ t x) : (‖padded ρ c σ x‖ * ‖dir x‖ * ρ.scale * 2 ^ 12) ^ 2 =
    ((∑ i, keyOf ρ c x i ^ 2) * ∑ i, x.a i ^ 2 : ℤ) := by
  have s := (Prem.rowFacts h.row).scale
  have σ2 : (σ : ℝ) ^ 2 = 1 := by rcases h.side with rfl | rfl <;> norm_num
  simp only [mul_pow, EuclideanSpace.real_norm_sq_eq, padded, dir, div_pow, neg_sq, σ2, one_mul, ← sum_div, keyOf]
  push_cast
  field_simp
theorem slope_near (h : Cheats ρ c σ t x) :
    (slope ρ c t x : ℝ) ≤ 2 ^ 640 * lam ρ c σ t x ∧ 2 ^ 640 * lam ρ c σ t x - 2 ^ 30 ≤ slope ρ c t x := by
  obtain ⟨s1, s2⟩ := scale_mem h.row
  have n : ‖padded ρ c σ x‖ * ‖dir x‖ ≤ 4101 / 4096 * ρ.B := Qty.norm_mul_le h.row h.side x c h.small.2.2.1 h.small.2.2.2
  have B := (Prem.rowFacts h.row).B.2
  have q := norms_sq h
  have t1 := tilt_le h
  have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have β0 : 0 ≤ ‖padded ρ c σ x‖ * ‖dir x‖ := by positivity
  rw [slope, lam]
  generalize ‖padded ρ c σ x‖ * ‖dir x‖ = β at *
  generalize (∑ i, keyOf ρ c x i ^ 2) * ∑ i, x.a i ^ 2 = K at *
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ 640 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have r := isqrt (n := K * 4 ^ 640) (a := S * (β * ρ.scale * 2 ^ 12)) (by positivity)
    (by rw [mul_pow, q, hS, Int.cast_mul, mul_comm]; norm_num)
  have r0 : 0 ≤ (K * 4 ^ 640).sqrt := Int.sqrt_nonneg _
  have f0 : 0 ≤ fix 640 (1 / ρ.scale) := Int.floor_nonneg.2 (by positivity)
  have f1 : (fix 640 (1 / ρ.scale) : ℝ) ≤ S * (1 / ρ.scale) := hS ▸ Int.floor_le _
  have f2 : S * (1 / ρ.scale) < fix 640 (1 / ρ.scale) + 1 := hS ▸ Int.lt_floor_add_one _
  generalize (K * 4 ^ 640).sqrt = a at *
  generalize fix 640 (1 / ρ.scale) = f at *
  have d := idiv (t * a * f) (2 ^ 652) (by positivity)
  have e : ((t * a * f / 2 ^ 652).toNat : ℝ) = (t * a * f / 2 ^ 652 : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))
  rw [e, ← hS]
  generalize t * a * f / 2 ^ 652 = w at d ⊢
  rw [show ((2 ^ 652 : ℤ) : ℝ) = S * 2 ^ 12 by rw [hS]; norm_num, Int.cast_mul, Int.cast_mul, Int.cast_natCast] at d
  have a0 : (0 : ℝ) ≤ a := Int.cast_nonneg r0
  have f0 : (0 : ℝ) ≤ f := Int.cast_nonneg f0
  have key : S * (β * ρ.scale * 2 ^ 12) * (S * (1 / ρ.scale)) = S * β * (S * 2 ^ 12) := by field_simp
  have g : S * (1 / ρ.scale) ≤ S := mul_le_of_le_one_right S0.le (div_le_one_of_le₀ s1 (by linarith))
  have A : S * (β * ρ.scale * 2 ^ 12) ≤ S * (2 ^ 21 * 2 ^ 12) := by
    gcongr; nlinarith
  have up : (a : ℝ) * f ≤ S * β * (S * 2 ^ 12) := key ▸ mul_le_mul r.1 f1 f0 (by positivity)
  have lo : (S * β - 2 ^ 22) * (S * 2 ^ 12) ≤ (a : ℝ) * f := by
    rw [sub_mul, ← key]
    nlinarith [mul_le_mul_of_nonneg_left f2.le (show 0 ≤ S * (β * ρ.scale * 2 ^ 12) by positivity), mul_le_mul_of_nonneg_right r.2 f0]
  have p : (0 : ℝ) < S * 2 ^ 12 := by positivity
  rw [← div_le_iff₀ p] at up
  rw [← le_div_iff₀ p] at lo
  rw [mul_assoc, mul_div_assoc] at d
  generalize (a : ℝ) * f / (S * 2 ^ 12) = v at *
  constructor <;> linarith [d.1, d.2, mul_le_mul_of_nonneg_left up t0, mul_le_mul_of_nonneg_left lo t0]
theorem slope_le (h : Cheats ρ c σ t x) : slope ρ c t x ≤ 2 ^ 642 := by
  have : (slope ρ c t x : ℝ) ≤ 2 ^ 642 := by linarith [(slope_near h).1, lam_le h]
  exact_mod_cast this
theorem slope_abs (h : Cheats ρ c σ t x) : |(slope ρ c t x : ℝ) / 2 ^ 640 - lam ρ c σ t x| ≤ 2⁻¹ ^ 610 := by
  have := slope_near h
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

end Shape
open Shape

theorem massNear : MassNear := fun ρ c σ t x h => by
  refine ⟨mgf (lam ρ c σ t x), by linarith [one_le_mgf (lam_nonneg (ρ := ρ) (c := c) (σ := σ) (t := t) (x := x))],
    (mgf_le lam_nonneg (lam_le h)).trans (by norm_num), ?_, massBy_near (slope_le h) lam_nonneg (lam_le h) (slope_abs h), slope_le h⟩
  rw [← integral_bound, ofReal_integral_eq_lintegral_ofReal integrable_bound (.of_forall fun _ => (exp_pos _).le), turnedMass]

theorem tiltBounded : TiltBounded := fun ρ c σ t x h => by
  rw [tilted_eq, ← withDensity_const]
  refine withDensity_mono ((gain_bound (x := x)).mono fun y hy => ?_)
  have := (abs_le.1 (mul_le95 lam_nonneg (lam_le h) hy)).2
  refine (ENNReal.ofReal_le_ofReal (show _ ≤ (2 : ℝ) ^ 140 from ?_)).trans_eq (by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat])
  exact (div_le_self (exp_pos _).le (one_le_mgf lam_nonneg)).trans (((exp_le_exp.2 (by linarith)).trans exp96).trans (by norm_num))

end Glaze.Game.Line
