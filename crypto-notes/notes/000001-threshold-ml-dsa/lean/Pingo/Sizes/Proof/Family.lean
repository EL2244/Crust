import Pingo.Sizes.Statement
import Pingo.Game.Ramp.Vector
/-! The hidden sum for any family of groups, each with a variance of its own. -/
noncomputable section
namespace Pingo.Sizes.Proof
open Classical Finset Matrix Common Common.Lattice Common.Gauss Pingo.Game.Ramp
open scoped ENNReal
variable {ι κ α β : Type} [Fintype ι] [Fintype κ]

theorem gauss_prods {a : κ → ℝ} (ha : ∀ k, 0 < a k) (x : κ → ℤ) :
    ∏ k, gauss √(a k) 0 (x k) =
      .ofReal (Real.exp (-(∑ k, (x k : ℝ) ^ 2 / a k) / 2)) * .ofReal (∏ k, (Gauss.theta √(a k) 0)⁻¹) := by
  have h := fun k => (Real.sqrt_pos.2 (ha k)).ne'
  simp only [fun k => gauss_apply (h k)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => div_nonneg (rho_pos _ _).le (theta_pos' (h k) _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [prod_div_distrib, div_eq_mul_inv, ← prod_inv_distrib]
  simp only [rho, ← Real.exp_sum, fun k => Real.sq_sqrt (ha k).le]
  congr 3
  rw [← sum_neg_distrib, sum_div]
  exact sum_congr rfl fun k _ => by rw [sub_zero]; ring

variable (holds : κ → ι → Prop) (v : ℝ) (w : κ → ℝ)
/-- The precision of the pieces given the estimates. -/
def prec : Matrix ι ι ℝ := v⁻¹ • 1 + (incidence holds)ᵀ * diagonal (fun G => (w G)⁻¹) * incidence holds
variable {holds v w}
theorem prec_mulVec (x : ι → ℝ) :
    prec holds v w *ᵥ x = v⁻¹ • x + (incidence holds)ᵀ *ᵥ fun G => (w G)⁻¹ * (incidence holds *ᵥ x) G := by
  simp only [prec, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
  congr 2; funext G; rw [mulVec_diagonal]
theorem form_prec (x : ι → ℝ) :
    form (prec holds v w) x = v⁻¹ * (x ⬝ᵥ x) + ∑ G, (w G)⁻¹ * (incidence holds *ᵥ x) G ^ 2 := by
  rw [form, prec_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_mulVec x, vecMul_transpose]
  exact congrArg _ (sum_congr rfl fun G _ => by ring)
theorem prec_pd (hv : 0 < v) (hw : ∀ G, 0 < w G) : PD (prec holds v w) :=
  ⟨(isSymm_one.smul _).add (by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]), fun x hx => by
    rw [form_prec]
    refine add_pos_of_pos_of_nonneg (mul_pos (by positivity) ?_)
      (sum_nonneg fun G _ => mul_nonneg (inv_pos.2 (hw G)).le (sq_nonneg _))
    exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) fun e => hx (dotProduct_self_eq_zero.1 e.symm)⟩
omit [Fintype ι] in
theorem prec_apply (i k : ι) :
    prec holds v w i k = v⁻¹ * (1 : Matrix ι ι ℝ) i k + ∑ G, if holds G i ∧ holds G k then (w G)⁻¹ else 0 := by
  simp only [prec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_apply]
  refine congrArg _ (sum_congr rfl fun G _ => ?_)
  rw [mul_diagonal]
  simp only [transpose_apply, incidence, of_apply]
  by_cases holds G i <;> by_cases holds G k <;> simp [*]
omit [Fintype ι] in
theorem tr_apply (x : κ → ℝ) (V : ι) : ((incidence holds)ᵀ *ᵥ x) V = ∑ G with holds G V, x G := by
  simp [incidence, mulVec, dotProduct, sum_filter]
omit [Fintype κ] in
theorem inc_apply (x : ι → ℝ) (G : κ) : (incidence holds *ᵥ x) G = ∑ V with holds G V, x V := by
  simp [incidence, mulVec, dotProduct, sum_filter]

/-- The joint mass of pieces and estimates is a weight of the precision. -/
theorem weights (hv : 0 < v) (hw : ∀ G, 0 < w G) (y : κ → ℤ) {μ : ι → ℝ}
    (hμ : prec holds v w *ᵥ μ = (incidence holds)ᵀ *ᵥ fun G => (w G)⁻¹ * y G) : ∃ g : ℝ≥0∞, ∀ p : ι → ℤ,
    (∏ V, gauss √v 0 (p V)) * ∏ G, gauss √(w G) 0 (-∑ V with holds G V, p V + y G) = g * wt (prec holds v w) μ p := by
  refine ⟨.ofReal (Real.exp (-(∑ G, (w G)⁻¹ * (y G : ℝ) ^ 2 - form (prec holds v w) μ) / 2)) *
    (.ofReal ((Gauss.theta √v 0)⁻¹ ^ Fintype.card ι) * .ofReal (∏ G, (Gauss.theta √(w G) 0)⁻¹)), fun p => ?_⟩
  rw [gauss_prod hv, gauss_prods hw, mul_mul_mul_comm, mul_right_comm _ _ (wt _ _ _), wt,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 3
  let pr : ι → ℝ := fun i => p i
  have e1 : ∑ i, (p i : ℝ) ^ 2 / v = v⁻¹ * (pr ⬝ᵥ pr) := by
    simp only [dotProduct, mul_sum, pr]; exact sum_congr rfl fun _ _ => by ring
  have e2 : ∑ G, ((-∑ V with holds G V, p V + y G : ℤ) : ℝ) ^ 2 / w G = ∑ G, (w G)⁻¹ * (y G : ℝ) ^ 2 -
      2 * ∑ G, (incidence holds *ᵥ pr) G * ((w G)⁻¹ * y G) + ∑ G, (w G)⁻¹ * (incidence holds *ᵥ pr) G ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    rw [inc_apply]
    simp only [pr]
    push_cast; ring
  have pd := prec_pd (holds := holds) hv hw
  have e3 : form (prec holds v w) (pr - μ) =
      form (prec holds v w) pr - 2 * ∑ G, (incidence holds *ᵥ pr) G * ((w G)⁻¹ * y G) + form (prec holds v w) μ := by
    simp only [form, mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [dot_symm pd.symm μ pr, hμ, dotProduct_mulVec pr (incidence holds)ᵀ, vecMul_transpose]
    simp only [dotProduct]
    ring
  change _ = _ + -form (prec holds v w) (pr - μ) / 2
  rw [e1, e2, e3, form_prec pr]
  ring

variable (holds v) in
/-- The estimates for the noises `ν`, and the sum of the pieces. -/
def jointOf (ν : κ → PMF ℤ) : PMF ((κ → ℤ) × ℤ) := do
  let p ← indep fun _ : ι => gauss √v
  pure (← indep fun G => (∑ V with holds G V, p V + ·) <$> ν G, ∑ V, p V)

/-- The estimates beside a fresh value. -/
def afresh (J : PMF (α × β)) (g : α → PMF β) : PMF (α × β) := J.bind fun x => (g x.1).bind fun z => PMF.pure (x.1, z)

/-- Let the groups hold `r G` pieces, and let two weighted sums over the groups of a piece be the same for all pieces. -/
theorem family [Nonempty ι] (hv : 0 < v) (hw : ∀ G, 0 < w G) {r : κ → ℝ} (hr : ∀ G, (#{V | holds G V} : ℝ) = r G) {e d : ℝ}
    (he : ∀ V, ∑ G with holds G V, (w G)⁻¹ * r G = e) (hd : ∀ V, ∑ G with holds G V, (w G)⁻¹ = d)
    (small : theta ((1 / v + d)⁻¹ / 2) ≤ 1 / 10) :
    Within (3 * Fintype.card ι * theta ((1 / v + d)⁻¹ / 2)) (jointOf holds v fun G => gauss √(w G))
      (afresh (jointOf holds v fun G => gauss √(w G))
        fun y => gauss √(Fintype.card ι / (v⁻¹ + e)) ((∑ G, (w G)⁻¹ * r G * y G) / (v⁻¹ + e))) := by
  set joint := jointOf holds v fun G => gauss √(w G)
  have j : ι := Classical.arbitrary ι
  have pd := prec_pd (holds := holds) hv hw
  have d0 : 0 ≤ d := hd j ▸ sum_nonneg fun G _ => (inv_pos.2 (hw G)).le
  have e0 : 0 ≤ e := he j ▸ sum_nonneg fun G _ => mul_nonneg (inv_pos.2 (hw G)).le (hr G ▸ Nat.cast_nonneg _)
  have b0 : 0 < 1 / v + d := by positivity
  have l0 : 0 < v⁻¹ + e := by positivity
  have rows : incidence holds *ᵥ 1 = r := funext fun G => by rw [inc_apply, ← hr]; simp
  have one : prec holds v w *ᵥ 1 = (v⁻¹ + e) • 1 := funext fun V => by
    rw [prec_mulVec, rows, Pi.add_apply, tr_apply, he]; simp
  have pos : ∀ i k, 0 ≤ prec holds v w i k := fun i k => by
    rw [prec_apply]
    exact add_nonneg (mul_nonneg (by positivity) (by rw [one_apply]; split_ifs <;> norm_num))
      (sum_nonneg fun G _ => by split_ifs; exacts [(inv_pos.2 (hw G)).le, le_rfl])
  obtain ⟨K, hK⟩ := fibre (d := √((1 / v + d)⁻¹ / 2)) pd one pos (by positivity) (small.trans (by norm_num)) fun i =>
    le_of_eq <| by
      rw [prec_apply, one_apply_eq, Real.sq_sqrt (by positivity)]
      simp only [and_self, ← sum_filter, hd]; field_simp
  set H := Fintype.card ι
  have H0 : (0 : ℝ) < H := Nat.cast_pos.2 Fintype.card_pos
  have s0 : √(H / (v⁻¹ + e)) ≠ 0 := by positivity
  refine ratio_of_band (J := joint) (k := .ofReal (Real.exp (3 * H * theta ((1 / v + d)⁻¹ / 2))))
    (g := fun y : κ → ℤ => gauss √(H / (v⁻¹ + e)) ((∑ G, (w G)⁻¹ * r G * y G) / (v⁻¹ + e))) fun y => ?_
  obtain ⟨μ, hμ⟩ : ∃ μ, prec holds v w *ᵥ μ = (incidence holds)ᵀ *ᵥ fun G => (w G)⁻¹ * y G :=
    ⟨(prec holds v w)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ pd.isUnit_det, one_mulVec]⟩
  have centre : ∑ i, μ i = (∑ G, (w G)⁻¹ * r G * y G) / (v⁻¹ + e) := by
    have k := dot_symm pd.symm 1 μ
    rw [hμ, one, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, rows] at k
    simp only [dotProduct, Pi.one_apply, smul_eq_mul, mul_one] at k
    rw [eq_div_iff l0.ne', mul_comm, ← k]
    exact sum_congr rfl fun G _ => by ring
  obtain ⟨g, hg⟩ := weights hv hw y hμ
  have mass (S) : joint (y, S) = g * ∑' p : ι → ℤ, wt (prec holds v w) μ p * ind (∑ i, p i = S) := by
    rw [← ENNReal.tsum_mul_left]
    refine (PMF.bind_apply ..).trans (tsum_congr fun p => ?_)
    refine (congrArg _ (pair_apply ..)).trans ?_
    simp only [indep_apply, map_add_apply]
    rw [← mul_assoc, hg, mul_assoc]
  generalize (∑ G, (w G)⁻¹ * r G * y G) / (v⁻¹ + e) = m at *
  have th := theta_pos' s0 m
  unfold theta at small ⊢
  generalize hϑ : delta √((1 / v + d)⁻¹ / 2) = ϑ at *
  have d0 : 0 ≤ ϑ := hϑ ▸ delta_nonneg _
  refine ⟨.ofReal (Gauss.theta √(H / (v⁻¹ + e)) m) * g * (K * .ofReal (1 - ϑ) ^ (H - 1)),
    .ofReal (Gauss.theta √(H / (v⁻¹ + e)) m) * g * (K * .ofReal (1 + ϑ) ^ (H - 1)), ?_, fun S => ?_⟩
  · rw [mul_left_comm (ENNReal.ofReal (Real.exp _)), mul_left_comm (ENNReal.ofReal (Real.exp _))]
    gcongr _ * (_ * ?_)
    calc _ ≤ (ENNReal.ofReal (Real.exp (3 * ϑ)) * .ofReal (1 - ϑ)) ^ (H - 1) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; gcongr; exact band_le d0 small
      _ ≤ _ := by
          rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          have : ((H - 1 : ℕ) : ℝ) ≤ H := Nat.cast_le.2 (Nat.sub_le _ _)
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))) _
  · obtain ⟨L, lo, hi, k⟩ := hK μ S
    have : joint (y, S) = gauss √(H / (v⁻¹ + e)) m S * (.ofReal (Gauss.theta √(H / (v⁻¹ + e)) m) * g * L) := by
      rw [mass, k, gauss_apply s0, mul_assoc _ g, ← mul_assoc _ _ (g * L), ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le th.le),
        div_mul_cancel₀ _ th.ne', mul_left_comm g, rho, centre, Real.sq_sqrt (by positivity)]
      refine congrArg (· * (g * L)) (congrArg _ (congrArg _ ?_))
      field_simp
    rw [this]
    constructor <;> gcongr

theorem _root_.Pingo.Sizes.Within.symm {x : ℝ} {p p' : PMF β} (h : Within x p p') : Within x p' p := ⟨h.2, h.1⟩
theorem _root_.Pingo.Sizes.Within.trans {x x' : ℝ} {p p' p'' : PMF β} (h : Within x p p') (h' : Within x' p' p'') : Within (x + x') p p'' := by
  unfold Within
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ⟨h.1.trans h'.1, mul_comm (ENNReal.ofReal _) _ ▸ h'.2.trans h.2⟩
theorem _root_.Pingo.Sizes.Within.mono {x x' : ℝ} {p p' : PMF β} (h : Within x p p') (l : x ≤ x') : Within x' p p' :=
  have := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 l)
  ⟨h.1.mono this, h.2.mono this⟩
theorem _root_.Pingo.Sizes.Within.bind {x : ℝ} {p p' : PMF β} (h : Within x p p') (f : β → PMF α) : Within x (p.bind f) (p'.bind f) :=
  ⟨h.1.bind_left f, h.2.bind_left f⟩
theorem _root_.Pingo.Sizes.Within.bind_right {x : ℝ} (p : PMF β) {f f' : β → PMF α} (h : ∀ b, Within x (f b) (f' b)) :
    Within x (p.bind f) (p.bind f') := ⟨.bind_right p fun b _ => (h b).1, .bind_right p fun b _ => (h b).2⟩
theorem within_refl (p : PMF β) : Within 0 p p := by
  unfold Within; rw [Real.exp_zero, ENNReal.ofReal_one]; exact ⟨.refl p, .refl p⟩
theorem within_indep {p p' : κ → PMF α} {x : κ → ℝ} (h : ∀ i, Within (x i) (p i) (p' i)) : Within (∑ i, x i) (indep p) (indep p') := by
  unfold Within
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  constructor <;> intro z <;> rw [indep_apply, indep_apply, ← prod_mul_distrib]
  · exact prod_le_prod' fun i _ => (h i).1 _
  · exact prod_le_prod' fun i _ => (h i).2 _

theorem draws : Draws := fun n v hn hv small => by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := family (ι := Fin n) (κ := Empty) (holds := fun G _ => G.elim) (w := fun G => G.elim) (r := fun G => G.elim) (e := 0)
    (d := 0) hv (·.elim) (·.elim) (fun _ => by simp) (fun _ => by simp) (by simpa using small)
  have k := h.bind fun x => PMF.pure x.2
  simp only [add_zero, one_div, inv_inv, Fintype.card_fin, div_inv_eq_mul, univ_eq_empty, sum_empty, zero_mul] at k
  convert k using 1
  · refine ext_mean fun g => ?_
    simp only [jointOf, mean_map', mean_bind, mean_bind', mean_pure, mean_pure', mean_const]
  · refine ext_mean fun g => ?_
    simp only [afresh, mean_bind, mean_pure, mean_const]

end Pingo.Sizes.Proof
