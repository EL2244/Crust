import AllLive.Proof.Plan.Facts
import AllLive.Proof.Facts.Short
import AllLive.Proof.Facts.Rule
import MomentMatching.Proof.Discrete
import Common.Tools.GaussVec
import Common.Tools.GaussMass
import Common.Tools.Given
import Common.Tools.Product
/-! # From pairs of vectors to the stacked index of the masked sum -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Gauss Real MeasureTheory
open Finset hiding image
open scoped ENNReal Matrix
open MomentMatching (wP DG nsq ipS cR NearS acc score γ1)
open Rime (B Challenge)
variable {α β : Type}

/-- A pair as one vector. -/
def ix : Pair ≃+ (Ix → ℤ) where
  toFun x := Sum.elim x.1 x.2
  invFun z := (fun j => z (.inl j), fun j => z (.inr j))
  left_inv _ := rfl
  right_inv z := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl
theorem stacked_ix (A : Mat) (x : Pair) : stacked A (ix x) = image A x := rfl
theorem stacked_surjective (A : Mat) : Function.Surjective (stacked A) := fun w =>
  let ⟨x, h⟩ := image_surjective A w; ⟨ix x, h⟩
theorem shift_add (c : Challenge) (x y : Pair) : shift c (x + y) = shift c x + shift c y :=
  Prod.ext (scale_add ..) (scale_add ..)
theorem shift_sum {ι : Type} (c : Challenge) (s : Finset ι) (x : ι → Pair) : shift c (∑ j ∈ s, x j) = ∑ j ∈ s, shift c (x j) :=
  map_sum (AddMonoidHom.mk' (shift c) (shift_add c)) x s
/-- The matrix of the product with `c`. -/
def times (c : Challenge) : Matrix Ix Ix ℤ :=
  LinearMap.toMatrix' ((ix.toAddMonoidHom.comp (AddMonoidHom.mk' (shift c) (shift_add c))).comp ix.symm.toAddMonoidHom).toIntLinearMap
theorem times_ix (c : Challenge) (x : Pair) : times c *ᵥ ix x = ix (shift c x) := by
  rw [times, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
theorem cR_ix (c : Challenge) (x : Pair) : cR (times c) (fun k => (ix x k : ℝ)) = fun k => (ix (shift c x) k : ℝ) := by
  funext k; rw [← times_ix]; exact (RingHom.map_mulVec (Int.castRingHom ℝ) (times c) (ix x) k).symm

/-- A distribution in proportion to `f` is `wP f`. -/
theorem eq_wP [Inhabited α] {p : PMF α} {f : α → ℝ≥0∞} {k : ℝ≥0∞} (h : ∀ x, p x = k * f x) : p = wP f := by
  have t : k * ∑' x, f x = 1 := by rw [← ENNReal.tsum_mul_left, ← tsum_congr h, p.tsum_coe]
  have h0 : ∑' x, f x ≠ 0 := fun e => by simp [e] at t
  have k0 : k ≠ 0 := fun e => by simp [e] at t
  have h1 : ∑' x, f x ≠ ∞ := fun e => by simp [e, ENNReal.mul_top k0] at t
  ext x
  rw [MomentMatching.Proof.Discrete.wP_apply h0 h1, h, mul_comm, ENNReal.eq_inv_of_mul_eq_one_left t]
theorem map_ix (p : PMF Pair) (z : Ix → ℤ) : p.map ix z = p (ix.symm z) := Subgaussian.map_equiv_apply p ix.toEquiv z

theorem gauss_ix {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (u₁ : Vec 5 ℝ) (u₂ : Vec 6 ℝ) :
    (indep₂ (fun j => gauss s₁ (u₁ j)) fun j => gauss s₂ (u₂ j)).map ix =
      DG (Sum.elim (fun _ => s₁) fun _ => s₂) (Sum.elim u₁ u₂) := by
  refine eq_wP (k := .ofReal ((∏ j, (theta s₁ (u₁ j))⁻¹) * ∏ j, (theta s₂ (u₂ j))⁻¹)) fun z => ?_
  have p {s : ℝ} (h : 0 < s) (u x : ℝ) : 0 ≤ rho s x / theta s u := (div_pos (rho_pos _ _) (theta_pos h _)).le
  have q {s : ℝ} (h : 0 < s) (u : ℝ) : 0 ≤ (theta s u)⁻¹ := (inv_pos.2 (theta_pos h _)).le
  rw [map_ix, indep₂_apply]
  simp only [gauss_apply h₁.ne', gauss_apply h₂.ne']
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => p h₁ _ _, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => p h₂ _ _,
    ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => p h₁ _ _),
    ← ENNReal.ofReal_mul (mul_nonneg (prod_nonneg fun _ _ => q h₁ _) (prod_nonneg fun _ _ => q h₂ _))]
  refine congrArg _ ?_
  simp only [div_eq_mul_inv _ (theta _ _), prod_mul_distrib]
  simp only [rho, ← exp_sum, MomentMatching.rho, nsq, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  rw [mul_mul_mul_comm, mul_comm, ← exp_add]
  refine congrArg₂ (· * ·) rfl (congrArg exp ?_)
  rw [neg_add, add_div, ← sum_neg_distrib, ← sum_neg_distrib, sum_div, sum_div]
  have e {s : ℝ} (h : 0 < s) (x : ℝ) : -x ^ 2 / (2 * s ^ 2) = -(x / s) ^ 2 / 2 := by field_simp
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => e h₁ _) (sum_congr rfl fun _ _ => e h₂ _)

/-- A Gaussian on a coset, on the stacked index. -/
theorem coset_ix {p : PMF Pair} (hp : ∀ x, p x ≠ 0) (A : Mat) (w : Vec 6 Fq) :
    (onCoset A p w).map ix = MomentMatching.cond (p.map ix) fun z => stacked A z = w := by
  obtain ⟨x, hx⟩ := image_surjective A w
  refine eq_wP (k := (p.toOuterMeasure {x | image A x = w})⁻¹) fun z => ?_
  rw [map_ix, map_ix, onCoset, given_apply (test := fun x => image A x = w) (event_ne_zero_iff.2 ⟨x, hx, hp x⟩), mul_comm]; rfl

/-! ## The metric of a nonce, and the score on the rounded pad -/
variable (r : Row)
def widths : Ix → ℝ := Sum.elim (fun _ => √(32 * r.V)) fun _ => √r.V
def reserve : ℝ := √(V₀ / r.V)
variable {r}
theorem V_pos (h : V₀ < r.V) : (0 : ℝ) < r.V := by exact_mod_cast (Nat.zero_le _).trans_lt h
theorem widths_pos (h : V₀ < r.V) (k : Ix) : 0 < widths r k := by
  have := V_pos h; cases k <;> simp only [widths, Sum.elim_inl, Sum.elim_inr] <;> positivity
theorem nonce_eq : nonceLaw r = indep₂ (fun _ => gauss √(32 * r.V) 0) fun _ => gauss √r.V 0 := rfl
theorem nonce_ne_zero (h : V₀ < r.V) (x : Pair) : nonceLaw r x ≠ 0 := by
  rw [nonce_eq, indep₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (gauss_pos (widths_pos h (.inl 0)).ne' _ _).ne')
    (prod_ne_zero_iff.2 fun _ _ => (gauss_pos (widths_pos h (.inr 0)).ne' _ _).ne')
theorem nonce_ix (h : V₀ < r.V) : (nonceLaw r).map ix = DG (widths r) 0 :=
  (gauss_ix (widths_pos h (.inl 0)) (widths_pos h (.inr 0)) 0 0).trans (by congr 1; funext i; cases i <;> rfl)
theorem reserve_sq (h : V₀ < r.V) : reserve r ^ 2 = V₀ / r.V := Real.sq_sqrt (by have := V_pos h; positivity)
theorem reserve_pos (h : V₀ < r.V) : 0 < reserve r := Real.sqrt_pos.2 (div_pos (by norm_num [V₀]) (V_pos h))
theorem reserve_lt (h : V₀ < r.V) : reserve r < 1 :=
  (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact (div_lt_one (V_pos h)).2 (by exact_mod_cast h))
theorem good_widths (h : V₀ < r.V) {A : Mat} (g : Good A) :
    MomentMatching.Good (stacked A) (fun k => reserve r / √2 * widths r k) εs := by
  have v := V_pos h
  have e : reserve r / √2 * √r.V = 1183 := by
    rw [reserve, ← Real.sqrt_div (by positivity), ← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    simp only [V₀]; push_cast; field_simp; norm_num
  have : (fun k => reserve r / √2 * widths r k) = Sum.elim (fun _ => √32 * 1183) fun _ => 1183 := by
    funext k; cases k
    · simp only [widths, Sum.elim_inl]; rw [Real.sqrt_mul (by norm_num), mul_left_comm, e]
    · exact e
  rw [this]; exact g
theorem ipS_ix (h : V₀ < r.V) (y v : Pair) :
    ipS (widths r) (fun k => (ix y k : ℝ)) (fun k => (ix v k : ℝ)) = wt y v / (32 * r.V) := by
  have := V_pos h
  simp only [ipS, widths, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sum_div,
    Real.sq_sqrt (show (0 : ℝ) ≤ 32 * r.V by positivity), Real.sq_sqrt this.le, wt]
  push_cast; field_simp; rfl
theorem nsq_ix (h : V₀ < r.V) (v : Pair) : nsq (widths r) (fun k => (ix v k : ℝ)) = wt v v / (32 * r.V) := by
  rw [← ipS_ix h]; exact sum_congr rfl fun _ _ => by rw [div_pow, sq]
theorem B_pos (h : r.Ok) : 0 < r.B := div_pos (by exact_mod_cast h.cells.2) (by norm_num)
/-- Lemma 1 of proofs/all-live.md in the metric of a nonce. -/
theorem short_ix (h : r.Ok) {x : Pair} {c : Challenge} (hx : r.Passes x) (hc : Picked c) :
    (wt (shift c x) (shift c x) : ℝ) / (32 * r.V) ≤ (1 - reserve r ^ 2) * r.B ^ 2 := by
  obtain ⟨⟨o, rfl⟩, f⟩ := hc
  have v := V_pos h.width.1
  have := (Int.cast_le (R := ℝ)).2 (shortShift r x o hx f)
  push_cast at this
  rw [reserve_sq h.width.1, div_le_iff₀ (by positivity), Row.B]
  have e : (1 - V₀ / r.V : ℝ) * (r.bnd / 10 ^ 4) ^ 2 * (32 * r.V) = 32 * r.bnd ^ 2 * (r.V - V₀) / 10 ^ 8 := by field_simp
  rw [e, le_div_iff₀ (by norm_num)]; linarith

/-- The score of the nonce `y` for the shift `v` and the pad. -/
def scoreAt (r : Row) (v y : Pair) (pad : ℤ) : ℝ := (wt y v / (32 * r.V) + √(r.B ^ 2 - wt v v / (32 * r.V)) * pad / ς) / r.B
def rough (r : Row) (v : Pair) (z : Ix → ℤ) (ξ : ℝ) : ℝ := scoreAt r v (ix.symm z) (round (ς * ξ))
theorem measurable_round : Measurable fun ξ : ℝ => round (ς * ξ) := by
  simp only [round_eq]; exact (by fun_prop : Measurable fun ξ : ℝ => ς * ξ + 1 / 2).floor
theorem near_rough (h : r.Ok) (v : Pair) : NearS (widths r) (fun k => (ix v k : ℝ)) r.B εθ (rough r v) := by
  refine ⟨fun z => (measurable_from_top (f := scoreAt r v (ix.symm z))).comp measurable_round, fun z ξ => ?_⟩
  obtain ⟨y, rfl⟩ := ix.surjective z
  have B0 := B_pos h
  have s0 := ς_pos
  rw [score, ipS_ix h.width.1, nsq_ix h.width.1, rough, scoreAt, AddEquiv.symm_apply_apply]
  set t := √(r.B ^ 2 - wt v v / (32 * r.V))
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have tB : t ≤ r.B := Real.sqrt_le_iff.2 ⟨B0.le, by
    have : 0 ≤ (wt v v : ℝ) / (32 * r.V) := nsq_ix h.width.1 v ▸ sum_nonneg fun _ _ => sq_nonneg _
    linarith⟩
  have e : (wt y v / (32 * r.V) + t * (round (ς * ξ) : ℤ) / ς) / r.B - (wt y v / (32 * r.V) + t * ξ) / r.B =
      -(t / r.B / ς) * (ς * ξ - round (ς * ξ)) := by field_simp; ring
  have big : 2 ^ 43 ≤ ς := abs_le_of_sq_le_sq' (by rw [ς_sq]; norm_num) s0.le |>.2
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc t / r.B / ς * |ς * ξ - round (ς * ξ)| ≤ 1 / 2 ^ 43 * (1 / 2) := by
        gcongr
        · exact (div_le_one B0).2 tB
        · exact abs_sub_round _
    _ = εθ := by rw [εθ]; norm_num
theorem mean_rounded (φ : ℤ → ℝ≥0∞) : ∑' x, rounded x * φ x = ∫⁻ ξ, φ (round (ς * ξ)) ∂γ1 := by
  rw [← lintegral_map measurable_from_top measurable_round, lintegral_countable']
  exact tsum_congr fun x => by rw [rounded, Measure.toPMF_apply, mul_comm]
/-- The chance of an accept bit is that of the rule at the score on the rounded pad. -/
theorem flag_true (h : r.Ok) {ψ : MomentMatching.Rule} (hψ : ψ.ψ = r.W) {x : Pair} {c : Challenge} (hx : r.Passes x)
    (hc : Picked c) (y : Pair) : flagLaw r x c y true = .ofReal (acc ψ (rough r (shift c x)) (ix y)) := by
  have s := short_ix h hx hc
  have e (pad : ℤ) : (unif (B 8)).map (fun coin => acceptAt r x y c (pad, coin)) true = .ofReal (ψ.ψ (scoreAt r (shift c x) y pad)) := by
    have := ruleOnIntegers r x y c ![pad, 0, 0] h.cells.1 h.cells.2 ((Nat.zero_le _).trans_lt h.width.1)
      (s.trans (by nlinarith [sq_nonneg (reserve r), sq_nonneg r.B]))
    rw [hψ]; refine this.trans ?_
    simp [scoreAt]
  have m : Measurable fun ξ => ψ.ψ (rough r (shift c x) (ix y) ξ) := ψ.meas.comp ((near_rough h _).1 _)
  rw [flagLaw, PMF.bind_apply]
  simp only [e]
  rw [mean_rounded, acc, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound m.aestronglyMeasurable 1 (.of_forall fun ξ => by rw [Real.norm_of_nonneg (ψ.mem _).1]; exact (ψ.mem _).2))
    (.of_forall fun ξ => (ψ.mem _).1)]
  rfl
end AllLive.Proof
