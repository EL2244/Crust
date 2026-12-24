import Graupel.Keygen.Whole.Proof.Laws.Plan
import Common.Tools.Product
import Common.Tools.GaussConv
/-! # Key generation: independent draws regrouped, and bounds on smoothing losses -/
noncomputable section
namespace Graupel.Keygen.Whole.PerGroup
open Classical Finset Function Common Common.Lattice Common.Gauss Common.Subgaussian Matrix
open scoped ENNReal
variable {ι κ ρ β γ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

/-! ## Independent draws -/
theorem indep_eq_pi (p : ι → PMF β) : indep p = pi p := PMF.ext fun x => indep_apply p x

theorem mean_indep_bind (p : ι → PMF β) (f : ι → β → PMF γ) (G : (ι → γ) → ℝ≥0∞) :
    mean (indep fun i => (p i).bind (f i)) G = mean (indep p) fun y => mean (indep fun i => f i (y i)) G := by
  simp only [indep_eq_pi]
  rw [pi_bind, mean_bind]

theorem mean_indep_map (p : ι → PMF β) (f : ι → β → γ) (G : (ι → γ) → ℝ≥0∞) :
    mean (indep fun i => (p i).map (f i)) G = mean (indep p) fun y => G fun i => f i (y i) := by
  simp only [indep_eq_pi]
  rw [pi_map, mean_map]

theorem mean_indep_equiv (e : κ ≃ ι) (p : ι → PMF β) (G : (κ → β) → ℝ≥0∞) :
    mean (indep p) (fun z => G fun k => z (e k)) = mean (indep fun k => p (e k)) G := by
  refine (mean_map (indep p) (· ∘ e) G).symm.trans (congrArg (mean · G) (PMF.ext fun x => ?_))
  rw [map_comp_equiv, indep_apply, indep_apply, ← e.prod_comp]
  exact prod_congr rfl fun k _ => by rw [Function.comp_apply, e.symm_apply_apply]

theorem mean_indep_sum (p : κ ⊕ ι → PMF β) (G : (κ → β) → (ι → β) → ℝ≥0∞) :
    mean (indep p) (fun z => G (fun k => z (.inl k)) fun i => z (.inr i)) =
      mean (indep fun k => p (.inl k)) fun y => mean (indep fun i => p (.inr i)) (G y) := by
  simp only [indep_eq_pi]
  rw [pi_sum, mean_bind]
  simp only [mean_map, Sum.elim_inl, Sum.elim_inr]

theorem indep_curry (p : κ × ι → PMF β) :
    (indep p).map (fun z k i => z (k, i)) = indep fun k => indep fun i => p (k, i) := by
  ext z
  refine (map_equiv_apply _ (Equiv.curry κ ι β) z).trans ?_
  simp only [indep_apply, Fintype.prod_prod_type]
  rfl

theorem mean_indep_curry (p : κ × ι → PMF β) (G : (κ → ι → β) → ℝ≥0∞) :
    mean (indep p) (fun z => G fun k i => z (k, i)) = mean (indep fun k => indep fun i => p (k, i)) G := by
  rw [← indep_curry, mean_map]

/-- Draws on an index that splits into a family of blocks and two more blocks. -/
theorem mean_indep_blocks (e : (κ × ρ) ⊕ ρ ⊕ ρ ≃ ι) (p : ι → PMF β) (G : (κ → ρ → β) → (ρ → β) → (ρ → β) → ℝ≥0∞) :
    mean (indep p) (fun z => G (fun k r => z (e (.inl (k, r)))) (fun r => z (e (.inr (.inl r)))) fun r => z (e (.inr (.inr r)))) =
      mean (indep fun k => indep fun r => p (e (.inl (k, r)))) fun a => mean (indep fun r => p (e (.inr (.inl r)))) fun lo =>
        mean (indep fun r => p (e (.inr (.inr r)))) (G a lo) := by
  rw [mean_indep_equiv e p fun z => G (fun k r => z (.inl (k, r))) (fun r => z (.inr (.inl r))) fun r => z (.inr (.inr r)),
    ← mean_indep_curry fun x => p (e (.inl x))]
  refine (mean_indep_sum (fun x => p (e x)) fun a b => G (fun k r => a (k, r)) (fun r => b (.inl r)) fun r => b (.inr r)).trans ?_
  exact congrArg _ (funext fun a => mean_indep_sum (fun x => p (e (.inr x))) _)

theorem mean_indep_centre {s : ℝ} (hs : s ≠ 0) (t : ι → ℤ) (G : (ι → ℤ) → ℝ≥0∞) :
    mean (indep fun i => gauss s (t i)) G = mean (indep fun _ => gauss s) fun z => G fun i => z i + t i := by
  rw [← mean_indep_map (fun _ => gauss s) fun i z => z + t i]
  simp only [gauss_map_add hs, zero_add]

theorem ratioLe_indep {p p' : ι → PMF β} {k : ℝ≥0∞} (h : ∀ i, RatioLe k (p i) (p' i)) :
    RatioLe (k ^ Fintype.card ι) (indep p) (indep p') := (ratioLe_each_pow _ fun _ => h _).map _

theorem partsOf_eq (p : PMF ℤ) : partsOf p = (indep fun _ : Fin 4 × Fin 15360 => p).map fun z a k => z (a, k) := by
  rw [indep_curry]
  simp only [indep_eq_pi, pi_eq_each]
  rfl

/-- A sum with one weight at i₀ and another at i₁. -/
theorem sum_two {i₀ i₁ : ι} (h : i₀ ≠ i₁) (c : Prop) [Decidable c] (k : ℤ) (m : ι → ℤ) (w : ι → ℤ)
    (h₀ : w i₀ = 1) (h₁ : w i₁ = if c then k else 0) (hw : ∀ i, i ≠ i₀ → i ≠ i₁ → w i = 0) :
    ∑ i, w i * m i = m i₀ + if c then k * m i₁ else 0 := by
  rw [← sum_subset (subset_univ {i₀, i₁}) fun i _ hi => by
    rw [mem_insert, mem_singleton, not_or] at hi
    rw [hw i hi.1 hi.2, zero_mul]]
  rw [sum_pair h, h₀, h₁, one_mul, ite_mul, zero_mul]

/-! ## The precision given a projection -/
theorem below_precision {σ τ b d : ℝ} {B : Matrix κ ι ℝ} (stretch : ∀ x, ∑ r, (B *ᵥ x) r ^ 2 ≤ b ^ 2 * ∑ i, x i ^ 2)
    (h : 1 / σ ^ 2 + b ^ 2 / τ ^ 2 ≤ 1 / d ^ 2) : Lattice.Below (precision (fun _ => σ) (fun _ => τ) B) fun _ => d := fun x => by
  have e : form (precision (fun _ => σ) (fun _ => τ) B) x =
      form (diagP fun _ => σ) x + form (Bᵀ * diagP (fun _ : κ => τ) * B) x := by
    simp only [form, precision, add_mulVec, dotProduct_add]
  have s : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [e, ← form_mulVec, form_diagP, form_diagP, ← sum_div, ← sum_div, ← sum_div]
  calc _ ≤ (∑ i, x i ^ 2) / σ ^ 2 + (b ^ 2 * ∑ i, x i ^ 2) / τ ^ 2 :=
        add_le_add_right (div_le_div_of_nonneg_right (stretch x) (sq_nonneg τ)) _
    _ = (1 / σ ^ 2 + b ^ 2 / τ ^ 2) * ∑ i, x i ^ 2 := by ring
    _ ≤ 1 / d ^ 2 * ∑ i, x i ^ 2 := mul_le_mul_of_nonneg_right h s
    _ = _ := by ring

/-! ## Losses -/
theorem band_le {w ε : ℝ} (h : delta w ≤ ε) (hε : ε ≤ 1 / 1000) : (1 + delta w) / (1 - delta w) ≤ Real.exp (2.01 * ε) := by
  have h0 := delta_nonneg w
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem loss_le {w ε : ℝ} (h : delta w ≤ ε) (hε : ε ≤ 1 / 1000) :
    loss (fun _ : ι => w) ≤ Real.exp (Fintype.card ι * (2.01 * ε)) := by
  have h0 := delta_nonneg w
  rw [loss, prod_const, card_univ, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) (band_le h hε) _

/-- The unit in which the losses are counted. -/
def unit : ℝ := 2 ^ (-13.5 : ℝ)
theorem unit_pos : 0 < unit := Real.rpow_pos_of_pos two_pos _
theorem unit_le : unit ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
theorem unit_div (n : ℕ) : (2 : ℝ) ^ (-(13.5 + n : ℝ)) = unit / 2 ^ n := by
  rw [unit, neg_add, ← sub_eq_add_neg, Real.rpow_sub two_pos, Real.rpow_natCast]

theorem delta_le_unit {w : ℝ} (n : ℕ) (hw : 1 ≤ w) (h : (14.5 + n) * 0.6931471808 + 1 / 1000 ≤ 2 * 9.8696 * w ^ 2) :
    delta w ≤ unit / 2 ^ n := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h4 : 1 ≤ w ^ 2 := one_le_pow₀ hw
  rw [← unit_div]
  apply delta_le_rpow (by linarith) <;> nlinarith

theorem delta_wide {w : ℝ} (hw : 2 ≤ w) : delta w ≤ unit / 2 ^ 50 :=
  (delta_antitone two_pos hw).trans (delta_le_unit 50 one_le_two (by norm_num))

theorem loss_le_unit {w : ℝ} {n : ℕ} (hn : 10 ≤ n) (h : delta w ≤ unit / 2 ^ n) :
    loss (fun _ : ι => w) ≤ Real.exp (Fintype.card ι * 2.01 / 2 ^ n * unit) := by
  have l : (2 : ℝ) ^ 10 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  refine (loss_le h ?_).trans_eq (congrArg _ (by ring))
  rw [div_le_iff₀ (by positivity)]
  linarith [unit_le]

/-! ## Two limbs -/
/-- A low limb plus 2 ^ 16 times a high limb is nearly one Gaussian. -/
theorem limbs : RatioLe (.ofReal (Real.exp (unit / 10)))
    ((indep fun _ : Fin 512 => gauss 180000).bind fun lo => (indep fun _ : Fin 512 => gauss 90600).map fun hi r => lo r + 2 ^ 16 * hi r)
    (indep fun _ => gauss tieWidth) := by
  have square : tieWidth ^ 2 = 180000 ^ 2 + ((2 ^ 16 : ℤ) : ℝ) ^ 2 * 90600 ^ 2 := by
    rw [tieWidth, Real.sq_sqrt (by norm_num)]; norm_num
  have pos : 0 < tieWidth := Real.sqrt_pos.2 (by norm_num)
  have room : 2 * tieWidth ≤ 180000 * 90600 := (abs_le_of_sq_le_sq' (by rw [mul_pow, square]; norm_num) (by norm_num)).2
  have one := (conv_gauss_scaled (by norm_num) (by norm_num) pos (2 ^ 16) square one_le_two room 0 0).1
  rw [mul_zero, add_zero] at one
  have all := ratioLe_indep (ι := Fin 512) fun _ => one
  have same : (indep fun _ : Fin 512 => conv (gauss 180000) ((gauss 90600).map (2 ^ 16 * ·))) =
      (indep fun _ : Fin 512 => gauss 180000).bind fun lo =>
        (indep fun _ : Fin 512 => gauss 90600).map fun hi r => lo r + 2 ^ 16 * hi r := ext_mean fun G => by
    have e : conv (gauss 180000) ((gauss 90600).map (2 ^ 16 * ·)) =
        (gauss 180000).bind fun lo => (gauss 90600).map fun hi => lo + 2 ^ 16 * hi :=
      ext_mean fun G => by simp only [conv, mean_bind', mean_pure', mean_bind, mean_map]
    simp only [e, mean_indep_bind, mean_indep_map, mean_bind, mean_map]
  rw [← same]
  refine all.mono ?_
  have l := loss_le_unit (ι := Fin 512) (by norm_num) (delta_wide le_rfl)
  rw [loss, prod_const, card_univ] at l
  rw [← ENNReal.ofReal_pow (div_pos (one_add_delta_pos _) (one_sub_delta_pos one_le_two)).le]
  refine ENNReal.ofReal_le_ofReal (l.trans (Real.exp_le_exp.2 ?_))
  rw [Fintype.card_fin]
  have := unit_pos
  push_cast
  linarith
end Graupel.Keygen.Whole.PerGroup
