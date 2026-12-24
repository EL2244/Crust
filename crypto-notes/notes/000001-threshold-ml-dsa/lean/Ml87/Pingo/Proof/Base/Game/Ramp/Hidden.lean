import Ml87.Glaze.Common.Tools.Product
import Ml87.Pingo.Proof.Base.Game.Ramp.Fibre
import Ml87.Pingo.Statement.Base.Keys
-- A copy of `Pingo.Game.Ramp.Hidden`, cut to what is used here.
/-! The hidden sum given all estimates. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset Matrix Common Common.Lattice Common.Gauss Pingo.Ramp
open scoped ENNReal
variable {ι κ α β : Type} [Fintype ι] [Fintype κ]

theorem gauss_prod {a : ℝ} (ha : 0 < a) (x : ι → ℤ) :
    ∏ k, gauss √a 0 (x k) = .ofReal (Real.exp (-(∑ k, (x k : ℝ) ^ 2 / a) / 2)) * .ofReal ((theta √a 0)⁻¹ ^ Fintype.card ι) := by
  have h := (Real.sqrt_pos.2 ha).ne'
  simp only [gauss_apply h]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => div_nonneg (rho_pos _ _).le (theta_pos' h _).le,
    prod_div_distrib, prod_const, card_univ, div_eq_mul_inv, ← inv_pow, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [rho, ← Real.exp_sum, Real.sq_sqrt ha.le]
  congr 3
  rw [← sum_neg_distrib, sum_div]
  exact sum_congr rfl fun k _ => by rw [sub_zero]; ring
theorem map_add_apply [AddGroup α] (p : PMF α) (a x : α) : ((a + ·) <$> p) x = p (-a + x) :=
  Subgaussian.map_equiv_apply p (Equiv.addLeft a) x
theorem pair_apply (p : PMF α) (b : β) (x : α × β) : (p.bind fun a => PMF.pure (a, b)) x = p x.1 * ind (b = x.2) := by
  rw [PMF.bind_apply, tsum_eq_single x.1 fun a ha => by simp [PMF.pure_apply, Prod.ext_iff, ha.symm]]
  simp [PMF.pure_apply, Prod.ext_iff, ind, eq_comm]
/-- If the masses over each `y` are those of `g y` within a band, then drawing the second value from `g y` changes them little. -/
theorem ratio_of_band {J : PMF (α × β)} {g : α → PMF β} {k : ℝ≥0∞}
    (h : ∀ y, ∃ lo hi, hi ≤ k * lo ∧ ∀ S, g y S * lo ≤ J (y, S) ∧ J (y, S) ≤ g y S * hi) :
    RatioLe k J (J.bind fun x => (g x.1).bind fun z => PMF.pure (x.1, z)) ∧
    RatioLe k (J.bind fun x => (g x.1).bind fun z => PMF.pure (x.1, z)) J := by
  have e (y S) : (J.bind fun x => (g x.1).bind fun z => PMF.pure (x.1, z)) (y, S) = (∑' S', J (y, S')) * g y S := by
    rw [PMF.bind_apply, ENNReal.tsum_prod', tsum_eq_single y, ← ENNReal.tsum_mul_right]
    · refine tsum_congr fun S' => congrArg _ ?_
      rw [PMF.bind_apply, tsum_eq_single S fun z hz => by simp [PMF.pure_apply, hz.symm]]; simp
    · intro a ha; simp [PMF.pure_apply, ha.symm]
  have total (y) (a : ℝ≥0∞) : ∑' z, g y z * a = a := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine ⟨fun ⟨y, S⟩ => ?_, fun ⟨y, S⟩ => ?_⟩ <;> obtain ⟨lo, hi, band, h⟩ := h y <;> rw [e]
  · calc J (y, S) ≤ g y S * (k * lo) := (h S).2.trans (by gcongr)
      _ = k * (lo * g y S) := by ring
      _ ≤ _ := by gcongr; exact (total y lo).ge.trans (ENNReal.tsum_le_tsum fun z => (h z).1)
  · calc _ ≤ hi * g y S := by gcongr; exact (ENNReal.tsum_le_tsum fun z => (h z).2).trans (total y hi).le
      _ ≤ k * (g y S * lo) := by rw [mul_comm (g y S), ← mul_assoc]; gcongr
      _ ≤ _ := by gcongr; exact (h S).1
theorem band_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 10) : 1 + x ≤ Real.exp (3 * x) * (1 - x) := by
  nlinarith [Real.add_one_le_exp (3 * x), mul_nonneg h0 (sub_nonneg.2 h)]

section Family
variable (holds : κ → ι → Prop) (v w : ℝ)
/-- The matrix of groups against pieces, and the precision of the pieces given the estimates. -/
def incidence : Matrix κ ι ℝ := .of fun G V => if holds G V then 1 else 0
def precision : Matrix ι ι ℝ := v⁻¹ • 1 + w⁻¹ • ((incidence holds)ᵀ * incidence holds)
variable {holds v w} {c r : ℕ}
theorem form_precision (x : ι → ℝ) :
    form (precision holds v w) x = v⁻¹ * (x ⬝ᵥ x) + w⁻¹ * (incidence holds *ᵥ x ⬝ᵥ incidence holds *ᵥ x) := by
  simp only [form, precision, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    dotProduct_mulVec x, vecMul_transpose]
theorem precision_pd (hv : 0 < v) (hw : 0 < w) : PD (precision holds v w) :=
  ⟨(isSymm_one.smul _).add (IsSymm.smul (by rw [IsSymm, transpose_mul, transpose_transpose]) _), fun x hx => by
    rw [form_precision]
    refine add_pos_of_pos_of_nonneg (mul_pos (by positivity) ?_) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_self_nonneg _))
    exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) fun e => hx (dotProduct_self_eq_zero.1 e.symm)⟩
theorem incidence_one (hr : ∀ G, #{V | holds G V} = r) : incidence holds *ᵥ 1 = (r : ℝ) • 1 :=
  funext fun G => by simp [incidence, mulVec, dotProduct, hr]
theorem precision_one (hc : ∀ V, #{G | holds G V} = c) (hr : ∀ G, #{V | holds G V} = r) :
    precision holds v w *ᵥ 1 = (v⁻¹ + w⁻¹ * (r * c)) • 1 := by
  have cols : (incidence holds)ᵀ *ᵥ 1 = (c : ℝ) • 1 := funext fun V => by simp [incidence, mulVec, dotProduct, hc]
  simp only [precision, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, incidence_one hr, mulVec_smul, cols, smul_smul, add_smul]
theorem precision_diag (hc : ∀ V, #{G | holds G V} = c) (i : ι) : precision holds v w i i = 1 / v + c / w := by
  have : ((incidence holds)ᵀ * incidence holds) i i = c := by simp [incidence, mul_apply, ← ite_and, hc]
  simp only [precision, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, this, smul_eq_mul]; ring
theorem precision_nonneg (hv : 0 < v) (hw : 0 < w) (i k : ι) : 0 ≤ precision holds v w i k :=
  add_nonneg (mul_nonneg (by positivity) (by rw [one_apply]; split_ifs <;> norm_num)) (mul_nonneg (by positivity)
    (sum_nonneg fun G _ => by simp only [transpose_apply, incidence, of_apply]; split_ifs <;> norm_num))
theorem count (hc : ∀ V, #{G | holds G V} = c) (hr : ∀ G, #{V | holds G V} = r) :
    (Fintype.card ι : ℝ) * c = Fintype.card κ * r := by
  have := sum_comm (s := univ) (t := univ) (f := fun V G => if holds G V then (1 : ℝ) else 0)
  simpa [hc, hr] using this
theorem spread_eq {H M : ℕ} (H0 : 0 < H) (hv : 0 < v) (hw : 0 < w) (count : (H : ℝ) * c = M * r) :
    spread H M c v w = H / (v⁻¹ + w⁻¹ * (r * c)) := by
  have H0 : (0 : ℝ) < H := Nat.cast_pos.2 H0
  rw [spread]
  rcases Nat.eq_zero_or_pos M with z | z
  · have : (c : ℝ) = 0 := by simpa [z, H0.ne'] using count
    simp [this, mul_comm, div_eq_mul_inv]
  · have z : (0 : ℝ) < M := Nat.cast_pos.2 z
    have : (r : ℝ) = H * c / M := by rw [count]; field_simp
    rw [this]; field_simp
/-- The joint mass of pieces and estimates is a weight of the precision. -/
theorem weight (hv : 0 < v) (hw : 0 < w) (y : κ → ℤ) {μ : ι → ℝ}
    (hμ : precision holds v w *ᵥ μ = w⁻¹ • ((incidence holds)ᵀ *ᵥ fun G => y G)) : ∃ g : ℝ≥0∞, ∀ p : ι → ℤ,
    (∏ V, gauss √v 0 (p V)) * ∏ G, gauss √w 0 (-∑ V with holds G V, p V + y G) = g * wt (precision holds v w) μ p := by
  let yr : κ → ℝ := fun G => y G
  refine ⟨.ofReal (Real.exp (-(w⁻¹ * (yr ⬝ᵥ yr) - form (precision holds v w) μ) / 2)) *
    (.ofReal ((theta √v 0)⁻¹ ^ Fintype.card ι) * .ofReal ((theta √w 0)⁻¹ ^ Fintype.card κ)), fun p => ?_⟩
  rw [gauss_prod hv, gauss_prod hw, mul_mul_mul_comm, mul_right_comm _ _ (wt _ _ _), wt,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 3
  let pr : ι → ℝ := fun i => p i
  have e1 : ∑ i, (p i : ℝ) ^ 2 / v = v⁻¹ * (pr ⬝ᵥ pr) := by
    simp only [dotProduct, mul_sum, pr]; exact sum_congr rfl fun _ _ => by ring
  have e2 : ∑ G, ((-∑ V with holds G V, p V + y G : ℤ) : ℝ) ^ 2 / w =
      w⁻¹ * ((yr - incidence holds *ᵥ pr) ⬝ᵥ (yr - incidence holds *ᵥ pr)) := by
    rw [dotProduct, mul_sum]
    refine sum_congr rfl fun G _ => ?_
    simp only [Pi.sub_apply, mulVec, dotProduct, incidence, of_apply, ite_mul, one_mul, zero_mul, ← sum_filter, pr, yr]
    push_cast; ring
  have pd := precision_pd (holds := holds) hv hw
  have e3 : form (precision holds v w) (pr - μ) =
      form (precision holds v w) pr - 2 * (w⁻¹ * (yr ⬝ᵥ incidence holds *ᵥ pr)) + form (precision holds v w) μ := by
    simp only [form, mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [dot_symm pd.symm μ pr, hμ, dotProduct_smul, dotProduct_mulVec pr (incidence holds)ᵀ, vecMul_transpose, dotProduct_comm _ yr,
      smul_eq_mul]
    ring
  change _ = _ + -form (precision holds v w) (pr - μ) / 2
  rw [e1, e2, e3, form_precision pr]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (incidence holds *ᵥ pr) yr]
  ring
theorem centre_eq [Nonempty ι] (hc : ∀ V, #{G | holds G V} = c) (hr : ∀ G, #{V | holds G V} = r) (hv : 0 < v) (hw : 0 < w)
    {y : κ → ℝ} {μ : ι → ℝ} (hμ : precision holds v w *ᵥ μ = w⁻¹ • ((incidence holds)ᵀ *ᵥ y)) :
    ∑ i, μ i = gain (Fintype.card ι) (Fintype.card κ) c v w * ∑ G, y G := by
  have l0 : 0 < v⁻¹ + w⁻¹ * (r * c) := by positivity
  have e := dot_symm (precision_pd (holds := holds) hv hw).symm 1 μ
  rw [hμ, precision_one hc hr, dotProduct_smul, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, incidence_one hr] at e
  simp only [dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← mul_sum] at e
  rw [gain, spread_eq Fintype.card_pos hv hw (count hc hr)]
  generalize v⁻¹ + w⁻¹ * (r * c) = l at *
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with z | z
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 z
    simpa [l0.ne'] using e
  · have z : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 z
    rw [show (Fintype.card ι : ℝ) / l * c / (Fintype.card κ * w) = w⁻¹ * r / l by
      rw [div_mul_eq_mul_div, count hc hr]; field_simp, div_mul_eq_mul_div, eq_div_iff l0.ne']
    linarith
end Family

theorem hiddenSum : HiddenSum := by
  intro ι κ _ _ _ holds c r v w hc hr hv hw H M ϑ joint model small
  have pd := precision_pd (holds := holds) hv hw
  have b0 : 0 < 1 / v + c / w := by positivity
  obtain ⟨K, hK⟩ := fibre (d := √((1 / v + c / w)⁻¹ / 2)) pd (precision_one hc hr) (precision_nonneg hv hw) (by positivity)
    (small.trans (by norm_num)) fun i => le_of_eq <| by rw [precision_diag hc, Real.sq_sqrt (by positivity)]; field_simp
  have H0 : (0 : ℝ) < H := Nat.cast_pos.2 Fintype.card_pos
  have sp : spread H M c v w = _ := spread_eq Fintype.card_pos hv hw (count hc hr)
  have s0 : √(spread H M c v w) ≠ 0 := by rw [sp]; positivity
  refine ratio_of_band (J := joint) (g := fun y : κ → ℤ => gauss √(spread H M c v w) (gain H M c v w * ∑ G, y G)) fun y => ?_
  obtain ⟨μ, hμ⟩ : ∃ μ, precision holds v w *ᵥ μ = w⁻¹ • ((incidence holds)ᵀ *ᵥ fun G => y G) :=
    ⟨(precision holds v w)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ pd.isUnit_det, one_mulVec]⟩
  have centre : ∑ i, μ i = gain H M c v w * ∑ G, y G := by rw [Int.cast_sum]; exact centre_eq hc hr hv hw hμ
  obtain ⟨g, hg⟩ := weight hv hw y hμ
  have mass (S) : joint (y, S) = g * ∑' p : ι → ℤ, wt (precision holds v w) μ p * ind (∑ i, p i = S) := by
    rw [← ENNReal.tsum_mul_left]
    refine (PMF.bind_apply ..).trans (tsum_congr fun p => ?_)
    refine (congrArg _ (pair_apply ..)).trans ?_
    simp only [indep_apply, map_add_apply]
    rw [← mul_assoc, hg, mul_assoc]
  generalize gain H M c v w * ∑ G, y G = m at *
  have th := theta_pos' s0 m
  have d0 : 0 ≤ ϑ := delta_nonneg _
  refine ⟨.ofReal (theta √(spread H M c v w) m) * g * (K * .ofReal (1 - ϑ) ^ (H - 1)),
    .ofReal (theta √(spread H M c v w) m) * g * (K * .ofReal (1 + ϑ) ^ (H - 1)), ?_, fun S => ?_⟩
  · rw [mul_left_comm (ENNReal.ofReal (Real.exp _)), mul_left_comm (ENNReal.ofReal (Real.exp _))]
    gcongr _ * (_ * ?_)
    calc _ ≤ (ENNReal.ofReal (Real.exp (3 * ϑ)) * .ofReal (1 - ϑ)) ^ (H - 1) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; gcongr; exact band_le d0 small
      _ ≤ _ := by
          rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          have : ((H - 1 : ℕ) : ℝ) ≤ H := Nat.cast_le.2 (Nat.sub_le _ _)
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))) _
  · obtain ⟨L, lo, hi, e⟩ := hK μ S
    have : joint (y, S) = gauss √(spread H M c v w) m S * (.ofReal (theta √(spread H M c v w) m) * g * L) := by
      rw [mass, e, gauss_apply s0, mul_assoc _ g, ← mul_assoc _ _ (g * L), ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le th.le),
        div_mul_cancel₀ _ th.ne', mul_left_comm g, rho, centre, Real.sq_sqrt (by rw [sp]; positivity), sp]
      refine congrArg (· * (g * L)) (congrArg _ (congrArg _ ?_))
      have : 0 < v⁻¹ + w⁻¹ * (r * c) := by positivity
      change -(_ / (H : ℝ) * _) / 2 = _
      field_simp
    rw [this]
    constructor <;> gcongr
end Pingo.Game.Ramp
